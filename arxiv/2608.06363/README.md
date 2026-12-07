# An Optimal Agnostic PAC Algorithm (`arXiv:2608.06363v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **An Optimal Agnostic PAC Algorithm** by Markus Engelund Mathiasen, Jian Qian, and Nikita Zhivotovskiy ([arXiv:2608.06363](https://arxiv.org/abs/2608.06363), version `v1`).

## Overview

For any binary hypothesis class $\mathcal{H} \subseteq \{-1, +1\}^{\mathcal{X}}$ of finite VC dimension $d \ge 1$ and any distribution $P$ on $\mathcal{X} \times \{-1, +1\}$ with optimal risk $L^* = \inf_{h \in \mathcal{H}} L(h)$, the paper constructs a deterministic, generally improper learner $\widehat{h} : \mathcal{X} \to \{-1, +1\}$ that depends on neither $L^*$ nor the confidence parameter $\delta$ and achieves the statistically optimal agnostic PAC risk bound: for every $n \ge 1$ and $0 < \delta < 1$, with probability at least $1 - \delta$,

$$
L(\widehat{h}) \le L^* + 2 \cdot 10^8 \left( \sqrt{\frac{L^*(d + \log(48/\delta))}{n}} + \frac{d + \log(48/\delta)}{n} \right),
$$

and in particular, for $0 < \delta \le 1/2$,

$$
L(\widehat{h}) \le L^* + 7 \cdot 10^8 \left( \sqrt{\frac{L^*(d + \log(1/\delta))}{n}} + \frac{d + \log(1/\delta)}{n} \right).
$$

## Module Map

All declarations live inside `namespace Papers.arxiv_2608_06363` and are exported via [`Papers/arxiv_2608_06363.lean`](Papers/arxiv_2608_06363/):

| Module | Paper Correspondence | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_06363/Defs.lean) | Section 1–3 setup: binary risk, score risk, empirical risk, threshold class, VC dimension, countable trace | `binaryRisk`, `scoreRisk`, `empBinaryRisk`, `optBinaryRisk`, `threshRule`, `thresholdClass`, `HasBinaryVCDimLe`, `traceClass`, `HasCountableTrace` |
| [`CubeIsoperimetry.lean`](Papers/arxiv_2608_06363/CubeIsoperimetry.lean) | Section 2, Lemma 2.1 (`lem:edge-rad`) | `cubeDist_abs_sub_le_one_of_adj`, `cubeRadWidth_le_sixty_sqrt`, `fracOrientationWeight`, `card_inducedCubeEdges_le` |
| [`CubeOrientation.lean`](Papers/arxiv_2608_06363/CubeOrientation.lean) | Section 2, Theorem 2.2 (`thm:loo`) & Algorithm 1 (`alg:loo`) | `exists_cubeOrientation_outDegree_le`, `cubeOrientation`, `looPredict`, `cubeLooPred`, `looEmpRisk_traceClass_le` |
| [`Symmetrization.lean`](Papers/arxiv_2608_06363/Symmetrization.lean) | Section 3.1–3.2 (`eq:symmetric-loo`, `eq:suffix-average`, `eq:risk-target`) | `symmLooScore`, `symmLooScore_sum_half_abs_le`, `suffixAvgPred`, `scoreRisk_suffixAvgPred_sub`, `seqExcessLoss` |
| [`ReverseMartingale.lean`](Papers/arxiv_2608_06363/ReverseMartingale.lean) | Section 3.2, Lemma 3.1 (`lem:reverse`) | `measureReal_empErrCount_two_mul_le`, `measureReal_max_sum_seqExcessLoss_le` |
| [`ForwardMartingale.lean`](Papers/arxiv_2608_06363/ForwardMartingale.lean) | Section 3.2, Lemma 3.2 (`lem:forward`) | `measureReal_sum_scoreRisk_sub_le` |
| [`ThresholdERM.lean`](Papers/arxiv_2608_06363/ThresholdERM.lean) | Section 3.3: deterministic finite-candidate validation ERM & nested-branch chaining | `valThresholdERM`, `empBinaryRisk_valThresholdERM_le`, `populationRademacherComplexity_excessDiff_le` |
| [`ThresholdValidation.lean`](Papers/arxiv_2608_06363/ThresholdValidation.lean) | Section 3.3, Lemma 3.4 (`lem:threshold-validation`) | `measureReal_binaryRisk_thresholdValidation_le`, `measureReal_binaryRisk_valThresholdERM_le` |
| [`MainTheorem.lean`](Papers/arxiv_2608_06363/MainTheorem.lean) | Section 1 & Section 3.2–3.3: Theorem 3.3 (`thm:suffix-averaging`) & Theorem 1 (`thm:pac`) | `measureReal_scoreRisk_suffixAvgPred_le`, `sInf_binaryRisk_thresholdClass_le_scoreRisk`, `pacLearner`, `pac_optimal_risk_bound`, `pac_optimal_risk_bound_abstract`, `exists_nontrivial_pac_witness` |

## Scope

- **Measurability & VC Hypotheses**: In accordance with Section 1 of the paper ($d = \operatorname{VC}(\mathcal{H}) \ge 1$ and measurability of data-dependent quantities, Footnote 1), the main theorems take `1 ≤ d`, hypothesis measurability `∀ h ∈ ℋ, Measurable h`, and the separable/countable-trace condition `HasCountableTrace ℋ` (automatically satisfied whenever `Countable ℋ` via `HasCountableTrace.of_countable`), which guarantees joint measurability of the symmetrized one-inclusion-graph predictor and of the validation empirical risk minimizer without assumptions on the cardinality of $\mathcal{X}$. Moreover, the risk bounds are proved directly for the infimum risk `optBinaryRisk P ℋ := sInf (binaryRisk P '' ℋ)`, with an explicit corollary when the infimum is attained at some $h^* \in \mathcal{H}$.

## Formalization Notes

None.

All compiled mathematical definitions, lemmas, propositions, theorems, and proof arguments in *An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`, Markus Engelund Mathiasen, Jian Qian, Nikita Zhivotovskiy) hold as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: *An Optimal Agnostic PAC Algorithm*
- **Authors**: Markus Engelund Mathiasen, Jian Qian, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2026 Markus Engelund Mathiasen, Jian Qian, Nikita Zhivotovskiy
- **Preprint Identifier & URL**: `arXiv:2608.06363v1` — <https://arxiv.org/abs/2608.06363>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work created by translating and formalizing the mathematical definitions, algorithms, lemmas, theorems, and proofs of `arXiv:2608.06363v1` into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or the licensor is implied.
