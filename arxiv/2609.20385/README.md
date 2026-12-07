# A Problem of Yang and Chen on Weighted Representation Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan**, *"A problem of Yang and Chen on weighted representation functions"* (`arXiv:2609.20385v1`).

## Formalization Notes

**Paper:** *A problem of Yang and Chen on weighted representation functions*
**Authors:** Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan
**Source:** [arXiv:2609.20385v1](https://arxiv.org/abs/2609.20385) (`BAMS_preview.tex`)

None.

## Source & Attribution

- **Title:** *A problem of Yang and Chen on weighted representation functions*
- **Authors:** Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan
- **Copyright:** Copyright © 2026 Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan (retained under the Creative Commons Attribution 4.0 International license)
- **Source:** https://arxiv.org/abs/2609.20385 (`arXiv:2609.20385v1`, submitted 2026-09-17; compiled TeX source `BAMS_preview.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original paper is provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2609_20385.lean` and `Papers/arxiv_2609_20385/`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2609.20385v1`, translating and formalizing its mathematical definitions, lemmas, theorems, corollaries, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and remarks in `arXiv:2609.20385v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorem axioms, and zero conditional conjecture hypotheses.

For integers $k_1, k_2 \ge 1$, a subset $A \subseteq \mathbb{N}$, and $n \in \mathbb{N}$, let $R_{k_1, k_2}(A, n)$ be the number of ordered pairs $(a_1, a_2) \in A \times A$ with $k_1 a_1 + k_2 a_2 = n$. Yang and Chen defined $f_k(t)$ (for $k > 1$ and $t \ge 1$) to be the number of subsets $A \subseteq \mathbb{N}$ satisfying $R_{1, k}(A, n) = R_{1, k}(\mathbb{N} \setminus A, n)$ for all $n \ge t$, and asked whether $f_k(t)$ and $f_l(t)$ are eventually equal for any $k, l > 1$ (Problem 1.1). Li, Xu, and Yan prove the general asymptotic estimate

$$
\#\left\{A \subseteq \mathbb{N} : R_{1, k}(A, n) - R_{1, k}(\mathbb{N} \setminus A, n) = c \text{ for all } n \ge T\right\} \asymp_{k, c} \frac{2^T}{T^{k / 2}}
$$

as $T \to \infty$ (Theorem 1.2), deduce $f_k(t) \asymp_k 2^t / t^{k / 2}$ (Corollary 1.3) and $f_k(t) > f_l(t)$ for all sufficiently large $t$ whenever $1 < k < l$ (Corollary 1.4), answering Problem 1.1 in the negative, and establish the corresponding asymptotic order and logarithmic limit for the Yan–Shan counting function $g_{k, m}(t)$ (Remark 1.5).

## Section-to-Module Mapping

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions, Problem 1.1, Remark 1.5) & Section 2 (Lemma 2.1, Lemma 2.2) | `Papers/arxiv_2609_20385/Defs.lean` | `NumberTheory.weightedAddRep`, `NumberTheory.memSign`, `NumberTheory.weightedRepDiff`, `NumberTheory.repDiffTailSet`, `NumberTheory.repDiffTailCount`, `NumberTheory.yangChenCount`, `NumberTheory.yangChenProblem`, `NumberTheory.yanShanCount`, `NumberTheory.two_mul_weightedRepDiff_eq_sum`, `NumberTheory.two_mul_weightedRepDiff_sub_eq`, `NumberTheory.forall_weightedRepDiff_eq_iff`, `NumberTheory.finite_repDiffTailSet`, `NumberTheory.repDiffTailCount_eq_ncard_boundarySignSet`, `NumberTheory.yangChenCount_two_one` |
| Section 2 (Lemma 2.3, Lemma 2.4) | `Papers/arxiv_2609_20385/BinomialBounds.lean` | `NumberTheory.signSumSet`, `NumberTheory.finsetSignSumSet`, `NumberTheory.middleChoose_le_two_pow_div_sqrt`, `NumberTheory.exists_two_pow_div_sqrt_le_middleChoose`, `NumberTheory.isTheta_middleChoose`, `NumberTheory.ncard_signSumSet`, `NumberTheory.ncard_signSumSet_le_two_pow_div_sqrt`, `NumberTheory.exists_ncard_signSumSet_le`, `NumberTheory.nearCentralChoose_asymp`, `NumberTheory.isTheta_nearCentralChoose` |
| Section 2 (Lemma 2.5, Core/Block Partition, Lemma 2.6) & Section 3 Parity | `Papers/arxiv_2609_20385/CoreAndBlocks.lean` | `NumberTheory.boundaryRep`, `NumberTheory.boundaryQuot`, `NumberTheory.maxBoundaryQuot`, `NumberTheory.residueBlock`, `NumberTheory.residueBlockCard`, `NumberTheory.abs_residueBlockCard_sub_le`, `NumberTheory.isBigO_residueBlockCard_sub`, `NumberTheory.coreSet`, `NumberTheory.coreCoeff`, `NumberTheory.sum_boundaryQuot_eq_coreSet_add_residueBlock`, `NumberTheory.two_mul_sub_sum_coreCoeff_modEq`, `NumberTheory.goodCoreSignSet`, `NumberTheory.two_pow_pred_le_ncard_goodCoreSignSet` |
| Section 1 (Theorem 1.2, Corollary 1.3, Corollary 1.4, Problem 1.1 Resolution, Remark 1.5) & Section 3 Proof | `Papers/arxiv_2609_20385/MainTheorem.lean` | `NumberTheory.weightedRepDiff_boundaryRep_eq_iff`, `NumberTheory.repDiffTailCount_eq_sum_prod_ncard_signSumSet`, `NumberTheory.isTheta_repDiffTailCount`, `NumberTheory.isTheta_ncard_weightedRepDiff_eq`, `NumberTheory.eventually_repDiffTailSet_nonempty`, `NumberTheory.isTheta_yangChenCount`, `NumberTheory.tendsto_log_yangChenCount_div`, `NumberTheory.eventually_yangChenCount_gt`, `NumberTheory.not_eventually_yangChenCount_eq`, `NumberTheory.not_yangChenProblem`, `NumberTheory.isTheta_yanShanCount_shifted`, `NumberTheory.isTheta_yanShanCount`, `NumberTheory.tendsto_log_yanShanCount_div` |
| Paper Umbrella | `Papers/arxiv_2609_20385.lean` | Re-exports all modules above |
