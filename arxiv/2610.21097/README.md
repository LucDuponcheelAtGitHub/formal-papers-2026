# Decomposing Multigraphs into Two Class I Subgraphs with Prescribed Maximum Degrees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the paper [*Decomposing multigraphs into two Class I subgraphs with prescribed maximum degrees*](https://arxiv.org/abs/2610.21097) (`arXiv:2610.21097`, October 15, 2026) by Yonglei Chen and Yan Cao.

## Source & Attribution

- **Title**: *Decomposing multigraphs into two Class I subgraphs with prescribed maximum degrees*
- **Author(s)**: Yonglei Chen, Yan Cao
- **Copyright**: Copyright © 2026 Yonglei Chen, Yan Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21097 (`arXiv:2610.21097v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Result & Scope

All results in `arXiv:2610.21097` are formalized directly on finite loopless multigraphs (`Graph α β` with `[Finite V(G)]`, `[Finite E(G)]`, and `[G.Loopless]`) under standard Lean axioms and no extra axioms or placeholders:

> **Theorem** ([`mainTheorem`](Papers/arxiv_2610_21097/BlockerElimination.lean)): Let $G$ be a finite loopless multigraph with maximum degree $\Delta = \Delta(G)$ and chromatic index $\chi'(G) = \Delta + k$ ($k \ge 0$). For every pair of positive integers $p, q$ with $p + q = \Delta + k$ and $p, q \le \Delta$, $G$ admits an edge decomposition
> $$
>   E(G) = E(H_p) \mathbin{\dot\cup} E(H_q)
> $$
> into two edge-disjoint spanning Class I subgraphs $H_p$ and $H_q$ satisfying $\Delta(H_p) = p$ and $\Delta(H_q) = q$.

As an immediate consequence ([`cao_conjecture`](Papers/arxiv_2610_21097/BlockerElimination.lean)), this settles Conjecture 4.1 of Cao, Jing, Luo, Mkrtchyan, Zhang, and Zhao (2023).

## Module Overview

| Source Section / Item | Lean Declaration | Module |
|:--- |:--- |:--- |
| Conjecture `\ref{conj:cao}` | [`cao_conjecture`](Papers/arxiv_2610_21097/BlockerElimination.lean) | [`BlockerElimination.lean`](Papers/arxiv_2610_21097/BlockerElimination.lean) |
| Theorem `\ref{thm:conjecture4.1}` | [`mainTheorem`](Papers/arxiv_2610_21097/BlockerElimination.lean), [`mainTheorem_le`](Papers/arxiv_2610_21097/BlockerElimination.lean) | [`BlockerElimination.lean`](Papers/arxiv_2610_21097/BlockerElimination.lean) |
| Lemma `\ref{lem:minclass-rigidity}` | [`colorClassFinset_nonempty_of_chromaticNumber`](Papers/arxiv_2610_21097/MinimumColorClass.lean), [`minClass_rigidity`](Papers/arxiv_2610_21097/MinimumColorClass.lean) | [`MinimumColorClass.lean`](Papers/arxiv_2610_21097/MinimumColorClass.lean) |
| Lemma `\ref{lem:threshold}` | [`exists_classOne_decomp_of_disjoint_missingColors`](Papers/arxiv_2610_21097/MinimumColorClass.lean) | [`MinimumColorClass.lean`](Papers/arxiv_2610_21097/MinimumColorClass.lean) |
| Lemma `\ref{lem:middle}` | [`incidenceCount_bounds_of_mem_minClass`](Papers/arxiv_2610_21097/MinimumColorClass.lean), [`incidenceCount_le_sub_one_of_mem_minClass`](Papers/arxiv_2610_21097/MinimumColorClass.lean) | [`MinimumColorClass.lean`](Papers/arxiv_2610_21097/MinimumColorClass.lean) |
| Lemma `\ref{lem:blocker-setup}` | [`lastColor_mem_missingColors_of_maxIncidenceCount`](Papers/arxiv_2610_21097/BlockerElimination.lean), [`blocker_sdiff_card_le`](Papers/arxiv_2610_21097/BlockerElimination.lean), [`exists_mem_missingColors_sdiff_of_inter_nonempty`](Papers/arxiv_2610_21097/BlockerElimination.lean) | [`BlockerElimination.lean`](Papers/arxiv_2610_21097/BlockerElimination.lean) |
| Lemma `\ref{lem:blocker-elimination}` | [`exists_blockerFree_coloring`](Papers/arxiv_2610_21097/BlockerElimination.lean) | [`BlockerElimination.lean`](Papers/arxiv_2610_21097/BlockerElimination.lean) |
| Section 3 (`k = 0` case) | [`exists_classOne_decomp_of_chi_eq_maxIncidenceCount`](Papers/arxiv_2610_21097/MinimumColorClass.lean) | [`MinimumColorClass.lean`](Papers/arxiv_2610_21097/MinimumColorClass.lean) |
| Intended-domain witnesses | [`witness_mainTheorem_fatTriangle_three_three`](Papers/arxiv_2610_21097/BlockerElimination.lean), [`witness_mainTheorem_fatTriangle_two_four`](Papers/arxiv_2610_21097/BlockerElimination.lean), [`witness_mainTheorem_banana_k_zero`](Papers/arxiv_2610_21097/BlockerElimination.lean) | [`BlockerElimination.lean`](Papers/arxiv_2610_21097/BlockerElimination.lean) |
