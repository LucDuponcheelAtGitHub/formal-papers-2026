# Two-Place Laplacian Matching Root Integral Variations Are Impossible

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian M. Cioabă, LeLe Liu, and Yi Wang, *"Two-place Laplacian matching root integral variations are impossible"*, `arXiv:2605.01760v1` (`arXiv:2605.01760v1`, 2026-05-03).

## Source & Attribution

- **Title**: *Two-place Laplacian matching root integral variations are impossible*
- **Author(s)**: Sebastian M. Cioabă, LeLe Liu, Yi Wang
- **Copyright**: Copyright © 2026 Sebastian M. Cioabă, LeLe Liu, Yi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01760 (`arXiv:2605.01760v1` / `arXiv:2605.01760v1`); arXiv math.CO (2026-05-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, cited background theorem used in the paper, intermediate power-sum and changed-root identity, and main result in `arXiv:2605.01760v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_01760`. No external axiomatized megatheorems or open-conjecture hypotheses are used anywhere in the formalization. The open multi-edge variation problem posed at the end of Section 3 is recorded as the standalone `Prop` definition `MultiEdgeLMRIVConjecture` together with its unconditionally proved single-edge case `not_isMultiEdgeLMRIV_of_card_eq_one`.

## Mathematical Overview

For a finite simple graph $G = (V, E)$ of order $n$, the **Laplacian matching polynomial** introduced by Mohammadian is

$$\mathscr{LM}_G(x) = \sum_{M \in \mathcal{M}(G)} (-1)^{|M|} \prod_{v \in V \setminus V(M)} (x - d_G(v)),$$

whose roots $\lambda_1(G) \ge \lambda_2(G) \ge \cdots \ge \lambda_n(G) \ge 0$ are real, nonnegative, interlace upon adding a non-edge $e$, and sum to $2|E|$. Adding a single non-edge $e$ increases the sum of the roots by $2$. Following Wang, Cui, and Cioabă, **Laplacian matching root integral variation** (LMRIV) occurs in one place if one root increases by $2$ and the remaining $n - 1$ roots are unchanged, and in two places if two roots increase by $1$ and the remaining $n - 2$ roots are unchanged.

This formalization establishes:

1. **Foundations (Section 1)**: real-rootedness and nonnegativity of the roots of $\mathscr{LM}_G(x)$ via vertex-weighted Heilmann–Lieb theory, the Wan–Wang–Mohammadian edge-addition interlacing inequalities $\lambda_1(G + e) \ge \lambda_1(G) \ge \cdots \ge \lambda_n(G + e) \ge \lambda_n(G)$, Vieta's root-sum identity $\sum_{i=1}^n \lambda_i(G) = \sum_{v \in V} d_G(v) = 2|E|$, and the impossibility of one-place LMRIV for connected graphs (`not_isOnePlaceLMRIV`).
2. **Power-sum and changed-root identities (Section 2)**: closed-form expressions for the fourth and fifth root power sums $p_4(G)$ and $p_5(G)$ in terms of the degree invariants $A_r(G) = \sum_{v \in V} d_G(v)^r$, $B(G) = \sum_{xy \in E} d_G(x)d_G(y)$, $C(G) = \sum_{xy \in E} (d_G(x)^2 d_G(y) + d_G(x) d_G(y)^2)$, and $|E|$ (`laplacianMatchingPowerSum_four_and_five`), together with the Wang–Cui–Cioabă sum and product relations $\lambda_1(G) + \lambda_k(G) = d_G(u) + d_G(v) + 1$ and $\lambda_1(G)\lambda_k(G) = d_G(u)d_G(v)$ under two-place LMRIV (`changed_roots_sum_and_mul_of_twoPlaceLMRIV`), plus disconnected sharpness witnesses on `Fin 2` and `Fin 3`.
3. **Settling the Wang–Cui–Cioabă conjecture (Section 3)**: for a non-edge $uv$ of a connected graph $G$ with $a = d_G(u) \ge 1$ and $b = d_G(v) \ge 1$, comparing combinatorial and root-shift expansions of $p_4(G + uv) - p_4(G)$ and $p_5(G + uv) - p_5(G)$ forces exact formulas for $S_u + S_v$ and $(2a + 3)S_u + (2b + 3)S_v + T_u + T_v$, where $S_w = \sum_{x \in N_G(w)} d_G(x)$ and $T_w = \sum_{x \in N_G(w)} d_G(x)^2$. Combining these identities with the Cauchy–Schwarz bounds $T_u \ge S_u^2 / a$ and $T_v \ge S_v^2 / b$ and completing the square yields a strict inequality, proving that two-place LMRIV never occurs on a connected graph (`not_isTwoPlaceLMRIV`, `not_isTwoPlaceLMRIVEdge`, `not_isTwoPlaceLMRIVOrdered`, `not_exists_roots_twoPlace_shift`).

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2605_01760.lean` | Re-exports `LaplacianMatching`, `PowerSums`, and `MainTheorem` |
| Section 1 (Introduction: matching & Laplacian matching polynomials, root nonnegativity, interlacing, Vieta sum) | `Papers/arxiv_2605_01760/LaplacianMatching.lean` | `matchingPoly_eq_sum_allMatchings`, `weightedMatchingPoly`, `laplacianMatchingPoly`, `nonneg_of_mem_roots_laplacianMatchingPoly`, `laplacianMatchingRoot`, `brandenInterlaces_laplacianMatchingPoly_sup_edge`, `laplacianMatchingRoot_le_sup_edge`, `laplacianMatchingRoot_sup_edge_succ_le`, `sum_laplacianMatchingRoot_eq_two_mul_card_edgeFinset`, `sum_laplacianMatchingRoot_sup_edge` |
| Section 2 (Two power-sum identities & changed-root sum/product lemma) | `Papers/arxiv_2605_01760/PowerSums.lean` | `laplacianMatchingPowerSum`, `degPowerSum`, `edgeDegProdSum`, `edgeDegCubicSum`, `esymm_roots_laplacianMatchingPoly`, `laplacianMatchingPowerSum_four`, `laplacianMatchingPowerSum_five`, `laplacianMatchingPowerSum_four_and_five`, `IsOnePlaceLMRIV`, `IsTwoPlaceLMRIV`, `IsTwoPlaceLMRIVEdge`, `IsTwoPlaceLMRIVOrdered`, `degPowerSum_sup_edge_sub`, `changed_roots_sum_and_mul_of_twoPlaceLMRIV`, `isOnePlaceLMRIV_bot_fin_two`, `isTwoPlaceLMRIV_edge_fin_three` |
| Section 3 (Proof of the main theorem, one-place LMRIV, & multi-edge LMRIV conjecture) | `Papers/arxiv_2605_01760/MainTheorem.lean` | `neighborDegSum`, `neighborDegSqSum`, `edgeDegProdSum_sup_edge_sub`, `edgeDegCubicSum_sup_edge_sub`, `neighborDegSum_add_of_isTwoPlaceLMRIV`, `weighted_neighborDegSum_add_neighborDegSqSum_of_isTwoPlaceLMRIV`, `div_degree_sq_neighborDegSum_le_neighborDegSqSum`, `quadratic_completion_twoPlaceLMRIV`, `not_isTwoPlaceLMRIV`, `not_isTwoPlaceLMRIVEdge`, `not_isTwoPlaceLMRIVOrdered`, `not_exists_roots_twoPlace_shift`, `not_isOnePlaceLMRIV`, `IsMultiEdgeLMRIV`, `isMultiEdgeLMRIV_singleton_iff`, `not_isMultiEdgeLMRIV_of_card_eq_one`, `MultiEdgeLMRIVConjecture`, `pathGraphFinThree_connected_and_nonEdge` |
