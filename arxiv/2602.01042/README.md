# Formalization of arXiv:2602.01042

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"On Condensation of Block Sensitivity, Certificate Complexity and the $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity"* by Sai Soumya Nalli, Karthikeya Polisetty, and Jayalal Sarma (`arXiv:2602.01042v2`).

## Source & Attribution

- **Title**: *On Condensation of Block Sensitivity, Certificate Complexity and the $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity*
- **Author(s)**: Sai Soumya Nalli, Karthikeya Polisetty, Jayalal Sarma
- **Copyright**: Copyright © 2026 Sai Soumya Nalli, Karthikeya Polisetty, Jayalal Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01042 (`arXiv:2602.01042v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies **condensation** of Boolean function complexity measures: whether a Boolean function $f$ with complexity $\mu(f) = k$ admits a restriction $\rho$ keeping $O(k)$ variables alive while preserving $\mu(f_\rho) = \Omega(k)$ (or at least $\mu(f_\rho) = \mu(f)^{\Omega(1)}$).

This formalization covers all definitions, observations, lemmas, theorems, corollaries, and prose complexity-measure condensation facts in `arXiv:2602.01042v2`, including a completely self-contained proof of the Göös–Newman–Riazanov–Sokolov restriction upper bound for the cheat-sheet function $(\mathsf{TRIBES}_n)_{CS}$:

- **Section 1 (General condensation properties & Theorem 1.1 / Theorem 1.2)**:
  - Exact condensation of sensitivity, and exact condensation of block sensitivity and certificate complexity on monotone Boolean functions.
  - Preservation of condensability under $\Theta$-equivalence and the super-quadratic $\mathsf{bs}/\mathsf{s}$ gap criterion.
  - Polynomial condensation lower bound $\Omega(\mathsf{bs}(f)^{1/4})$ via Huang's sensitivity theorem (reusing `CslibFrontier.Computability.QueryComplexity.SensitivityBounds`).
  - Hart's set-system lemma and weak ($O(k^2)$) condensation of Fourier sparsity.
  - **Theorem 1.1**: Incondensability of block sensitivity and certificate complexity via Modified Rubinstein's function ($k^3$ collapsing to $O(k^2)$ under every $O(k^3)$-variable restriction).
  - **Theorem 1.2**: Incondensability of $\mathsf{AND}$- and $\mathsf{OR}$-decision tree complexity ($\mathsf{D}_\wedge$ and $\mathsf{D}_\vee$) at every target complexity $k \ge 2$ ($k$ collapsing to $\widetilde{O}(k^{3/4})$ under every $O(k)$-variable restriction).
- **Section 2 (Definitions 2.1–2.3 & Loff–Mukhopadhyay simulation)**:
  - `0`-depth ($\mathsf{D}_0$), `1`-depth ($\mathsf{D}_1$), $\mathsf{AND}$-decision trees ($\mathsf{D}_\wedge$), $\mathsf{OR}$-decision trees ($\mathsf{D}_\vee$), duality, pruning, restriction, equivariance, Loff–Mukhopadhyay simulation bounds $\mathsf{D}_0(f) \le \mathsf{D}_\wedge(f) \le \mathsf{D}_0(f) \lceil \log_2(|\iota| + 1) \rceil$ (and duals), and discrete intermediate value property under restrictions.
- **Section 3 & Appendices A–B (Modified Rubinstein's function)**:
  - Definition 3.1, Observations 3.2–3.3, Theorem 3.4, Corollary 3.5, Lemma A.1, Theorem A.2, generalized family $f_{b,n,r}$ (`rubinsteinOr`), Observation B.1, Theorem B.2, and the Appendix B exponent optimality bound ($\le 3/2$, attained at $(\alpha, \beta) = (1, 2)$).
- **Section 4 ($\mathsf{TRIBES}_n$ and its cheat sheet)**:
  - Lemma 4.1 ($\mathsf{D}_0(\mathsf{TRIBES}_n) = \mathsf{D}_\wedge(\mathsf{TRIBES}_n) = n^2 - n + 1$) and its dual for $f' = \bigvee_i \bigwedge_j x[i,j]$.
  - Theorem 4.2 ($\mathsf{D}_0((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$, hence $\mathsf{D}_\wedge((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$).
  - Self-contained proof of the Göös–Newman–Riazanov–Sokolov restriction upper bound for $(\mathsf{TRIBES}_n)_{CS}$ (`decisionTree_complexity_tribesCheatSheet_restrict_le`) and repaired Corollary 4.3 for $(f')_{CS}$ (`tribesOrAndCheatSheet`).

## Module Structure

Root export module: `Papers/arxiv_2602_01042.lean` (namespace `Papers.arxiv_2602_01042`).

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2602_01042/ZeroDepth.lean` | Definition 2.1 (`zeroDepth`, `oneDepth`, `zeroComplexity`, `oneComplexity`), duality, pruning, restriction, and equivariance. |
| `Papers/arxiv_2602_01042/AndOrTrees.lean` | Definitions 2.2–2.3 (`AndDecisionTree`, `OrDecisionTree`), duality, Loff–Mukhopadhyay bounds, `mergePartial`, and discrete IVT (`exists_restrict_andComplexity_eq`, `exists_restrict_orComplexity_eq`). |
| `Papers/arxiv_2602_01042/CondensationGeneral.lean` | Exact condensation of sensitivity and monotone $\mathsf{bs}/\mathsf{C}$, $\Theta$-equivalence transfer, super-quadratic $\mathsf{bs}/\mathsf{s}$ gap criterion, Huang $\mathsf{bs}^{1/4}$ condensation lower bound, Hart's set-system lemma, and weak condensation of Fourier sparsity. |
| `Papers/arxiv_2602_01042/ModifiedRubinstein.lean` | Definition 3.1 (`modRubinsteinBase`, `modRubinstein`), general `rubinsteinBase`/`rubinsteinOr`, Observations 3.2–3.3, Theorem 3.4, Corollary 3.5, Lemma A.1, Theorem A.2, Theorem 1.1, Observation B.1, Theorem B.2, and Appendix B `3 / 2` optimality bound. |
| `Papers/arxiv_2602_01042/TribesZeroDepth.lean` | `tribesAndOr`, Lemma 4.1 (`zeroComplexity_tribesAndOr`, `andComplexity_tribesAndOr`), dual (`oneComplexity_tribesOrAnd`, `orComplexity_tribesOrAnd`), and counterexample `tribesOrAnd_condenses_orComplexity`. |
| `Papers/arxiv_2602_01042/CheatSheetDef.lean` | Binary encoding (`decodeNat`, `encodeNat`), `CheatSheetIdx`, `ValidCopyCert`, `ValidCell`, `tribesCheatSheet`, unrestricted upper bound, and Theorem 4.2 (`zeroComplexity_tribesCheatSheet_ge`, `andComplexity_tribesCheatSheet_ge`). |
| `Papers/arxiv_2602_01042/CheatSheetRestriction.lean` | Self-contained proof of the Göös–Newman–Riazanov–Sokolov restriction upper bound (`decisionTree_complexity_tribesCheatSheet_restrict_le`). |
| `Papers/arxiv_2602_01042/CheatSheetCondensation.lean` | Repaired Corollary 4.3 (`tribesOrAndCheatSheet`, `orComplexity_tribesOrAndCheatSheet_ge`, `decisionTree_complexity_tribesOrAndCheatSheet_restrict_le`), Theorem 1.2 (`exists_incondensable_andComplexity`, `exists_incondensable_orComplexity`), and non-vacuity witnesses. |

## Paper-to-Lean Mapping

| Paper Reference (`arXiv:2602.01042`) | Lean Declaration (`Papers.arxiv_2602_01042.*`) |
| --- | --- |
| Theorem 1.1 | `exists_incondensable_blockSensitivity_certificateComplexity` |
| Theorem 1.2 ($\mathsf{D}_\wedge$, $\mathsf{D}_\vee$) | `exists_incondensable_andComplexity`, `exists_incondensable_orComplexity` |
| Section 1: Sensitivity exact condensation | `exists_restrict_sensitivity_eq` |
| Section 1: Monotone $\mathsf{bs}$ / $\mathsf{C}$ condensation | `exists_restrict_blockSensitivity_eq_of_monotone`, `exists_restrict_certificateComplexity_eq_of_monotone` |
| Section 1: $\Theta$-equivalence transfer | `lossless_condensation_of_theta_equiv` |
| Section 1: Super-quadratic $\mathsf{bs}/\mathsf{s}$ gap | `superquadratic_gap_of_no_sqrt_condensation` |
| Section 1: Huang $\mathsf{bs}^{1/4}$ condensation lower bound | `exists_restrict_blockSensitivity_pow_four_ge` |
| Section 1: Hart's lemma & weak Fourier sparsity condensation | `exists_subset_injOn_inter`, `exists_set_system_isomorphism_subset`, `exists_restrict_fourierSparsity_eq` |
| Definition 2.1 ($\mathsf{D}_0$, $\mathsf{D}_1$) | `zeroDepth`, `oneDepth`, `zeroComplexity`, `oneComplexity` |
| Definitions 2.2–2.3 ($\mathsf{D}_\wedge$, $\mathsf{D}_\vee$) | `AndDecisionTree`, `AndDecisionTree.complexity`, `OrDecisionTree`, `OrDecisionTree.complexity` |
| Section 4: Loff–Mukhopadhyay simulation | `zeroComplexity_le_andComplexity`, `andComplexity_le_zeroComplexity_mul_clog`, `oneComplexity_le_orComplexity`, `orComplexity_le_oneComplexity_mul_clog` |
| Definition 3.1 (Modified Rubinstein) | `modRubinsteinBase`, `modRubinstein`, `rubinsteinBase`, `rubinsteinOr` |
| Observation 3.2 | `modRubinsteinBase_eq_false_iff` |
| Observation 3.3 | `certificateComplexityFor_modRubinsteinBase_restrict_false_le` |
| Theorem 3.4 | `certificateComplexity_modRubinstein`, `certificateComplexity_modRubinstein_restrict_le` |
| Corollary 3.5 | `blockSensitivity_modRubinstein`, `blockSensitivity_modRubinstein_restrict_le_of_cc` |
| Lemma 4.1 | `zeroComplexity_tribesAndOr`, `andComplexity_tribesAndOr` |
| Theorem 4.2 | `zeroComplexity_tribesCheatSheet_ge`, `andComplexity_tribesCheatSheet_ge` |
| Section 4: GNRS restriction upper bound | `decisionTree_complexity_tribesCheatSheet_restrict_le` |
| Corollary 4.3 (repaired via $(f')_{CS}$) | `tribesOrAndCheatSheet`, `oneComplexity_tribesOrAndCheatSheet_ge`, `orComplexity_tribesOrAndCheatSheet_ge`, `decisionTree_complexity_tribesOrAndCheatSheet_restrict_le` |
| Lemma A.1 | `blockSensitivityFor_modRubinsteinBase_restrict_false_le` |
| Theorem A.2 | `blockSensitivity_modRubinstein_restrict_le` |
| Observation B.1 | `blockSensitivityFor_rubinsteinBase_restrict_false_le` |
| Theorem B.2 | `blockSensitivity_rubinsteinOr_restrict_le` |
| Appendix B optimality bound (`3 / 2`) | `rubinstein_incondensability_exponent_le`, `rubinstein_incondensability_exponent_eq_at_one_two` |

## Formalization Notes

1. **Corollary 4.3 (`mainv2.tex:405-407`, `arXiv:2602.01042v2`)**: The statement in the preprint writes that taking $f' = \bigvee_{i=1}^n \bigwedge_{j=i}^n x[i,j]$ shows incondensability of $\mathsf{D}_\vee$ (with `j = i` being a minor indexing typo for `j = 1`, analogous to `i = i` on `mainv2.tex:361`). For the bare function $f' = \bigvee_{i=1}^n \bigwedge_{j=1}^n x[i,j]$ (`Cslib.BitString.tribes n n`), however, $\mathsf{D}_\vee$ actually condenses with only a constant-factor loss: `Papers.arxiv_2602_01042.tribesOrAnd_condenses_orComplexity` proves for every $n \ge 2$ that there exists a restriction $\rho$ leaving exactly $\mathsf{D}_\vee(f') = n^2 - n + 1$ free variables such that $\mathsf{D}_\vee(f'_\rho) \ge (n - 1)^2 - (n - 1) + 1 \ge \frac{1}{3} \mathsf{D}_\vee(f')$. As intended by the surrounding Section 4 construction, passing to the cheat-sheet version $(f')_{CS}$ (`Papers.arxiv_2602_01042.tribesOrAndCheatSheet`) establishes both the lower bound $\mathsf{D}_\vee((f')_{CS}) \ge n^2 - n$ (`orComplexity_tribesOrAndCheatSheet_ge`) and the $\widetilde{O}(\sqrt{K n} + n)$ restriction upper bound (`decisionTree_complexity_tribesOrAndCheatSheet_restrict_le`), yielding the $\mathsf{D}_\vee$ half of Theorem 1.2 (`exists_incondensable_orComplexity`).
2. **Small-parameter edge case for $\mathsf{C}_0(g)$ (`mainv2.tex:286`, `arXiv:2602.01042v2`)**: In the Section 3 discussion of the base function $g$ (`modRubinsteinBase k`), the prose states $\mathsf{C}_0(g) = \max(k, 2)$. By `certificateComplexityFor_rubinsteinBase_false`, the exact value for $g = \mathrm{modRubinsteinBase}\ k$ is $\mathsf{C}_0(g) = k$ for every $k \ge 1$, which agrees with $\max(k, 2)$ for all $k \ge 2$; at $k = 1$, `modRubinsteinBase 1` is the $1$-variable function $x_1$, whose $0$-certificate complexity is $1$ rather than $2$.
3. **Small-parameter edge case in Appendix B prose (`mainv2.tex:572`, `arXiv:2602.01042v2`)**: For the generalized base function $g_{b,n}$ (`rubinsteinBase b n`), the prose remarks that $s(g_{b,n}, x) \le 1$ on $0$-inputs $x$. This holds whenever $b \ge 2$ or $n \le 1$ (`sensitivityFor_rubinsteinBase_false_le_one`, which covers all Section 3 and Appendix A parameters $b = k, n = k$ for $k \ge 1$), while at $b = 1, n \ge 2$ the sensitivity at $0^{nb}$ is $n$. Observation B.1 (`blockSensitivityFor_rubinsteinBase_restrict_false_le`) and Theorem B.2 (`blockSensitivity_rubinsteinOr_restrict_le`) hold unconditionally for all $b, n, r \ge 1$.
