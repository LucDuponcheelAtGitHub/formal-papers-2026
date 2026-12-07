# Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling (`arXiv:2602.16961v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing example_paper.tex (`arXiv:2602.16961v2`, Rahul Thomas, David Hidary, Arka Pal). For each item, the formalization provides both a compiling counterexample on genuine finite-vocabulary full-support autoregressive distributions and the repaired formal statement proved under standard Lean axioms.

### 1. Unweighted Residual Mass in Section 2 (Eq. (5))

- **Compiled location**: `example_paper.tex`, Section 2, Eq. (5)–(7) (lines 181–187).
- **Note**: Line 182 defines the unnormalized prefix residual mass without the on-path block-verification weight $w(a_{1:i} \mid \mathbf{c})$:
  $$r(a_{1:i} \mid \mathbf{c}) = \sum_{x \in \mathcal{V}} \max\{p(x \mid \mathbf{c}, a_{1:i}) - q(x \mid \mathbf{c}, a_{1:i}), 0\},$$
  and defines the prefix acceptance probability $h^{\mathrm{block}}(a_{1:i} \mid \mathbf{c}) = \frac{r(a_{1:i} \mid \mathbf{c})}{1 - w(a_{1:i} \mid \mathbf{c}) + r(a_{1:i} \mid \mathbf{c})}$, while Eq. (7) (line 187) weights $p$ by $w(a_{1:i} \mid \mathbf{c})$ in the correction distribution $\max\{w(a_{1:i} \mid \mathbf{c}) p(\cdot \mid \mathbf{c}, a_{1:i}) - q(\cdot \mid \mathbf{c}, a_{1:i}), 0\}$. When $w(a_{1:i} \mid \mathbf{c}) < 1$, using the unweighted sum in $h^{\mathrm{block}}$ violates the prefix tail-acceptance identity $\mathbb{P}(\tau \geq i \mid X_{1:i} = a_{1:i}) = w(a_{1:i} \mid \mathbf{c})$ and breaks target-matching.
- **Formal counterexample**: `Papers.arxiv_2602_16961.exists_unweighted_bvResidualMass_failure` in [BlockVerificationOpt.lean](Papers/arxiv_2602_16961/BlockVerificationOpt.lean) constructs full-support constant autoregressive distributions $p, q$ on $\mathcal{V} = \mathrm{Bool}$ with $L = 2$, $p(\mathrm{false}) = 1/4$, $q(\mathrm{false}) = 1/2$, showing that the unweighted formula yields conditional tail mass $2/3 \neq 1/2 = w(\mathrm{false})$ and fails `ValidSinglePath`.
- **Formal repair**: `bvResidualMass` in [BlockVerification.lean](Papers/arxiv_2602_16961/BlockVerification.lean) uses the weighted residual mass $\sum_{x \in \mathcal{V}} \max\{w(a_{1:i} \mid \mathbf{c}) p(x \mid \mathbf{c}, a_{1:i}) - q(x \mid \mathbf{c}, a_{1:i}), 0\}$, matching Eq. (7) and yielding `cond_bvStopProb_ge_eq_bvWeightAux` and `validSinglePath_blockVerificationRule`.

### 2. Unquantified Fixed-Rule Converse in Theorems 3.3 and 4.3

- **Compiled location**: `example_paper.tex`, Section 3 (Theorem 3.3, lines 240–248) and Section 4 (Theorem 4.3, lines 283–293).
- **Note**: Both theorems state literally that a fixed verification algorithm $\Phi$ is valid if and only if its node budgets $D_\Phi$ are feasible in the respective linear program. Because $D_\Phi$ depends only on the marginal output distribution $R_\Phi$ over $\mathcal{V}^{\leq L+1} \setminus \mathcal{V}^0$, an arbitrary rule $\Phi$ can violate `PrefixMatching` pointwise on inputs $(X^{(1)}, \dots, X^{(K)})$ while still inducing the exact marginal distribution $R_\Phi$ of a valid rule and therefore having LP-feasible node budgets $D_\Phi$.
- **Formal counterexamples**: `exists_not_validSinglePath_of_singlePathLPFeasible` and `exists_not_validMultiPath_of_multiPathLPFeasible` in [VerificationLP.lean](Papers/arxiv_2602_16961/VerificationLP.lean) construct full-support uniform models on $\mathcal{V} = \mathrm{Bool}$ with $L = 1, K = 1$ and an explicit single-path rule $\psi$ (mapping draft token $x$ to $(!x, Y)$) whose node budgets satisfy `SinglePathLPFeasible` / `MultiPathLPFeasible` even though $\psi$ violates `SinglePrefixMatching` / `PrefixMatching` and is invalid.
- **Formal repair**: In [VerificationLP.lean](Papers/arxiv_2602_16961/VerificationLP.lean), LP feasibility characterizes **realizability** of a node-budget vector $D$ by *some* valid rule (`singlePathLPFeasible_iff_exists_validSinglePath`, `multiPathLPFeasible_iff_exists_validMultiPath`), and for a fixed rule $\Phi$ already satisfying `PrefixMatching`, LP feasibility of $D_\Phi$ is equivalent to validity (`validSinglePath_iff_singlePathLPFeasible_of_singlePrefixMatching`, `validMultiPath_iff_multiPathLPFeasible_of_prefixMatching`).

### 3. Wording of the Target-Matching Lemma (Lemma A.3)

- **Compiled location**: `example_paper.tex`, Appendix A (Lemma A.3, lines 678–684).
- **Note**: Line 679 literally reads *"The values $R_\Phi(a_{1:i})$ for $a_{1:i} \in \mathcal{V}^{\leq L+1} \setminus \mathcal{V}^0$ are feasible for a $K$-path verification algorithm $\Phi$ that satisfies prefix-matching if and only if they are nonnegative, sum to one, and $\sum_{i=0}^L R_\Phi(a_{1:i+1}) / p(a_{1:i+1}) = 1$."* Here *"prefix-matching"* is a slip for *"target-matching"*, as the pathwise target-ratio condition imposes no draft-support restriction.
- **Formal counterexample**: `exists_not_prefixMatching_of_targetMatching_sum_eq_one` in [VerificationLP.lean](Papers/arxiv_2602_16961/VerificationLP.lean) constructs full-support models $p \neq q$ on $\mathcal{V} = \mathrm{Bool}$ with $L = 1, K = 1$ and a distribution $R$ satisfying nonnegativity, total mass $1$, and the target-matching ratio sum $1$ for all $a \in \mathrm{Bool}^2$, yet violating the `PrefixMatching` antichain bound on $\{[\mathrm{true}]\}$ ($9/16 > 1/4$).
- **Formal repair**: `targetMatching_iff_sum_div_eq_one` and `exists_targetMatching_iff_sum_div_eq_one` in [VerificationLP.lean](Papers/arxiv_2602_16961/VerificationLP.lean) prove the exact equivalence for `TargetMatching`.

### 4. Non-Injective Likelihood-Ratio Scoring and Ties in Section 5 (Eq. (29)–(30) and Algorithm 1)

- **Compiled location**: `example_paper.tex`, Section 5 (Eq. (28)–(30), lines 388–406, and Algorithm 1, lines 431–449).
- **Note**: A tree-based ranking requires each local scoring map $\pi_{a_{1:i}} : \mathcal{V} \to \mathbb{R}$ to be injective (line 388). Line 397 defines $\pi_{a_{1:i}}(x) = p(x \mid a_{1:i}) / q(x \mid a_{1:i})$ without a tie-breaking rule, and Eq. (29)–(30) (lines 400–406) sums over strict inequalities $\pi_{a_{1:j}}(t) < \pi_{a_{1:j}}(a_{j+1})$. Whenever two distinct tokens share the same likelihood ratio (in particular whenever $p = q$), $\pi_{a_{1:i}}$ is not injective, equal-ratio paths are not totally ordered, and the strict-inequality prefix formula omits tied siblings and sums to less than $1$.
- **Formal counterexamples**: In [TreeRanking.lean](Papers/arxiv_2602_16961/TreeRanking.lean), `exists_uniform_likelihoodRatio_tie_failure` ($\mathcal{V} = \mathrm{Bool}$, $L = 1, K = 2$, $p = q$ uniform) shows that the untied prefix formula evaluates to $1/4$ on each token and sums to $1/2 \neq 1$; `exists_noninjective_likelihoodRatio_tie_failure` ($\mathcal{V} = \mathrm{Fin}\,3$, $L = 1, K = 2$, $p = (1/6, 1/6, 2/3) \neq q = (1/3, 1/3, 1/3)$) shows that even when $p \neq q$, tied ratios yield a total mass of $7/9 \neq 1$.
- **Formal repair**: `gbvLocalKey` in [TreeRanking.lean](Papers/arxiv_2602_16961/TreeRanking.lean) breaks likelihood-ratio ties lexicographically via `Lex (ℝ × V)`, guaranteeing injectivity (`gbvLocalKey_injective`) for all full-support or arbitrary models, unconditional validity (`validMultiPath_gbvRule`, `isValidMultiPathAlg_gbvAlg`), and on-path information restriction (`informationRestrictedMulti_gbvAlg`) in [GreedyBlockVerification.lean](Papers/arxiv_2602_16961/GreedyBlockVerification.lean), while coinciding identically with the untied ratio rule whenever `likelihoodRatio` is injective (`treeGreedyPrefixFormula_gbvLocalKey_eq_of_injective`, `gbvRule_eq_treeGreedyRule_of_injective`).

### Minor Typographical Notes (Notation Only)

- **Appendix A (line 738)**: Displays $D_\Phi(a_{1:i}) = 1 - \sum_{j=1}^i \frac{R_\Phi(a_{1:i})}{p(a_{1:i})}$ (the summand index inside the sum should be $a_{1:j}$, matching Definition 3.2 on line 232).
- **Appendix A (lines 764–765)** and **Section 5 (Algorithm 1, lines 440–442)**: Lines 764–765 write $\mathcal{V}^{j-i}$ for $\mathcal{V}^{i-j}$ in the inner sum index; Algorithm 1 line 442 writes $\arg\max_k O_k$ while line 388 ranks in increasing lexicographic order (the last path $P_M$ receives the largest weight ratio in Eq. (27) and the largest greedy marginal in the reversed-order polymatroid correspondence in Appendix H).

## Source & Attribution

- **Title**: *Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling*
- **Author(s)**: Rahul Thomas, David Hidary, Arka Pal
- **Copyright**: Copyright © 2026 Rahul Thomas, David Hidary, Arka Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16961 (`arXiv:2602.16961v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies **all mathematical definitions, constructions, lemmas, theorems, and Algorithm 1** of Sections 2–5 and Appendices A–H of `arXiv:2602.16961v2` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`. Sections 6 and Appendices I–L of the paper report empirical LLM throughput and block-efficiency benchmarks (no formal mathematical claims).

Where the compiled text omits technical hypotheses (such as prefix-matching in the fixed-rule LP converse, tie-breaking for equal local likelihood ratios in tree scoring, or the on-path weight factor in the background residual-mass display), the formalization proves the exact amended theorems alongside compiling full-support counterexamples to the literal compiled statements; see `## Formalization Notes`.

## Module Map

All modules reside strictly inside `namespace Papers.arxiv_2602_16961` and are re-exported by [Papers/arxiv_2602_16961.lean](Papers/arxiv_2602_16961/):

1. [Autoregressive.lean](Papers/arxiv_2602_16961/Autoregressive.lean) — finite-horizon token sequence spaces (`BoundedSeq`, `NonemptySeq`), prefix partial order, prefix antichains (`IsPrefixAntichain`), `parentSet`, `minimalSet`, `properExtensions`, autoregressive $k$-token distributions (`arDist`), full-support predicates (`FullSupport`, `FullSupportOn`), and i.i.d. multi-path distributions (`iidPaths`).
2. [SubmodularGreedy.lean](Papers/arxiv_2602_16961/SubmodularGreedy.lean) — submodular power-complement rank functions (`powerComplementFn`), `greedySkewedMass`, likelihood-ratio monotonicity along rankings, Edmonds polymatroid greedy characterization (`greedySkewedMass_eq_greedyVec`, `greedySkewedMass_edmonds_optimal`), and canonical max-rank selection (`greedySelectRule`).
3. [SkewedDraft.lean](Papers/arxiv_2602_16961/SkewedDraft.lean) — randomized path selection rules (`PathSelectionRule`), skewed draft distributions (`skewedDraft`), prefix marginals (`skewedPrefixMass`), induced autoregressive conditional models (`skewedConditionalModel`), and bipartite-coupling Hall characterizations of `IsRealizableSkewedDraft` (Lemma 4.5, Appendix E).
4. [VerificationDefs.lean](Papers/arxiv_2602_16961/VerificationDefs.lean) — single-path and $K$-path speculative verification rules (`SinglePathRule`, `MultiPathRule`), `PrefixMatching`, `TargetMatching`, `ValidMultiPath`, `ValidSinglePath`, global algorithms, on-path information restriction (`InformationRestrictedMulti`, `InformationRestrictedSingle`), `blockEfficiency`, and `nodeBudget`.
5. [VerificationLP.lean](Papers/arxiv_2602_16961/VerificationLP.lean) — bipartite transport feasibility (Lemma A.1), prefix-matching and target-matching characterizations (Lemmas A.2 and A.3), unsimplified output-distribution LP, node-budget information-agnostic LPs (Theorems 3.3 and 4.3, Appendices A–B), and counterexamples to unquantified converse wordings.
6. [BlockVerification.lean](Papers/arxiv_2602_16961/BlockVerification.lean) — single-path block verification weights (`bvWeight`), weighted residual mass (`bvResidualMass`), prefix acceptance probabilities (`bvPrefixAcceptProb`), stopping-length distribution (`bvStopProb`), residual correction PMF (`bvResidualPMF`), `blockVerificationRule`, `blockVerificationAlg`, tail acceptance identity, unconditional validity, and on-path information restriction.
7. [BlockVerificationOpt.lean](Papers/arxiv_2602_16961/BlockVerificationOpt.lean) — closed-form single-path block verification efficiency, full $L + 1$ specialization at $p = q$, unconditional optimality over all valid single-path verification rules and algorithms (Theorem 3.4, Appendix C), pointwise node-budget dominance, and a genuine full-support counterexample to the unweighted background residual-mass display.
8. [PathDecomposition.lean](Papers/arxiv_2602_16961/PathDecomposition.lean) — context-shifted autoregressive skewed models (`skewedConditionalModelAt`), canonical path-selection decomposition (Lemma 4.4, Appendix D), linearized multi-path LP equivalence, and an explicit counterexample showing that decomposition holds for marginal output distributions rather than pointwise kernels.
9. [TreeRanking.lean](Papers/arxiv_2602_16961/TreeRanking.lean) — greedy path selection (`greedyPathSelection`, Definition 5.1), closed-form skewed mass (Eq. (26)–(27)) and Appendix H polymatroid connection, tree-based lexicographic path rankings (`treeLinearOrder`, `treeScoreLinearOrder`), cumulative sibling prefix mass formula (Eq. (29)–(30)), lexicographically tie-broken likelihood-ratio keys (`gbvLocalKey`), and ratio-tie failure counterexamples.
10. [MultiPathOpt.lean](Papers/arxiv_2602_16961/MultiPathOpt.lean) — canonical multi-path block verification (`bvMultiPathRule`), nonlinear split-minimum objective (`multiPathOptObjective`), unconditional optimality (Theorem 4.6, Appendix F), compact-polytope existence of global maximizers (`exists_optimal_realizableSkewedDraft`, `exists_optimal_validMultiPath`), and the ratio-minimum lower bound `(L + 1) * ε` (Lemma 4.7, Appendix G).
11. [GreedyBlockVerification.lean](Papers/arxiv_2602_16961/GreedyBlockVerification.lean) — greedy multi-path verification rules (`greedyMultiPathRule`, `IsGreedyMultiPathRule`), tree-based on-path greedy rules (`treeGreedyRule`, `treeGreedyAlg`), the Greedy Multi-Path Block Verification algorithm (Algorithm 1: `gbvRule`, `gbvAlg`), unconditional validity, on-path information restriction, `K = 1` equivalence with single-path block verification, and concrete full-support `Bool` witnesses showing both strict gain (`7 / 4` to `2`) and non-monotonicity (`39 / 20` to `9 / 5`) at `K = 2`.

## Verification

All modules compile under `lake build`, pass `lake exe runLinter`, `lake exe module-system`, `lake exe axioms --module`, and all repository static hygiene checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
