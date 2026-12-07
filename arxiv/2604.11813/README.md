# Ratio of the Number of 1-Nearly Independent Vertex Subsets and the Merrifield–Simmons Index

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, and Zekhaya B. Shozi**, *"Ratio of the number of $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index"* (`arXiv:2604.11813v1`).

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing **Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, and Zekhaya B. Shozi**, *"Ratio of the number of $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index"* (`arXiv:2604.11813v1`, `Ratio.tex`).

### 1. Equality Condition at $\Delta = 2$ in the Maximum-Degree Lower Bound (Section 3, `Ratio.tex`, lines 388–394)

- **Compiled source statement (`arXiv:2604.11813v1`, Section 3, unlabeled theorem at lines 388–394)**:
  If $G$ is a graph with maximum degree $\Delta$, then

  $$\frac{\sigma_1(G)}{\sigma_0(G)} \ge \min\left\{\frac{1}{3}, \frac{\sigma_1(S_{\Delta+1})}{\sigma_0(S_{\Delta+1})}\right\},$$

  with equality if and only if $G \cong S_{\Delta+1} \cup \overline{K_{|V(G)| - \Delta - 1}}$.

- **Discussion**:
  The stated inequality holds unconditionally for every finite simple graph (`min_one_third_nearlyIndepRatio_finStarGraph_le`). For $\Delta \in \{0, 1\}$ and for all $\Delta \ge 3$, one has $Q(S_{\Delta+1}) \le 1/3$ (with $Q(S_1) = 0$, $Q(S_2) = 1/3$, $Q(S_4) = 3/9 = 1/3$, and $Q(S_{\Delta+1}) < 1/3$ for $\Delta \ge 4$), so $\min\{1/3, Q(S_{\Delta+1})\} = Q(S_{\Delta+1})$ and the equality characterization holds as stated.

  At $\Delta = 2$, however, $Q(S_3) = \frac{2}{2^2 + 1} = \frac{2}{5} > \frac{1}{3}$, so $\min\{1/3, Q(S_3)\} = 1/3$. Consequently:
  1. The candidate extremal graph $G = S_3$ (connected of order $3$ and maximum degree $\Delta(S_3) = 2$, satisfying $S_3 \cong S_3 \cup \overline{K_0}$) has $Q(S_3) = 2/5 \ne 1/3 = \min\{1/3, Q(S_3)\}$.
  2. More generally, every finite graph $G$ with maximum degree $\Delta(G) = 2$ satisfies $Q(G) \ge 2/5 > 1/3$, so equality with $\min\{1/3, Q(S_3)\} = 1/3$ is not attained by any graph of maximum degree $2$.

- **Counterexample and amended statements in `Papers/arxiv_2604_11813/LowerBounds.lean`**:
  - `counterexample_maxDegree_two_equality`: verifies on `G = finStarGraph 3` ($S_3$, a connected simple graph on `Fin 3` with $\Delta(G) = 2$ and $G \cong S_3 \oplus_g \overline{K_0}$) that $Q(G) = 2/5$ while $\min\{1/3, Q(S_{\Delta+1})\} = 1/3$, hence $Q(G) \ne \min\{1/3, Q(S_{\Delta+1})\}$.
  - `one_third_lt_nearlyIndepRatio_of_maxDegree_eq_two` and `two_fifths_le_nearlyIndepRatio_of_maxDegree_eq_two`: prove that every finite graph $G$ with $\Delta(G) = 2$ satisfies $1/3 < 2/5 \le Q(G)$, with $Q(G) = 2/5$ if and only if $G \cong S_3 \cup \overline{K_{|V(G)| - 3}}$ (`nearlyIndepRatio_eq_two_fifths_iff_of_maxDegree_eq_two`).
  - `nearlyIndepRatio_eq_min_iff` (and `nearlyIndepRatio_eq_min_iff_of_maxDegree_ne_two`): proves that for any nonempty finite graph $G$ of maximum degree $\Delta$, equality $Q(G) = \min\{1/3, Q(S_{\Delta+1})\}$ holds if and only if $\Delta \ne 2$ and $G \cong S_{\Delta+1} \cup \overline{K_{|V(G)| - \Delta - 1}}$.
  - `nearlyIndepRatio_finStarGraph_maxDegree_succ_le` and `nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff`: prove that the un-truncated star bound $Q(G) \ge Q(S_{\Delta+1})$ holds for **all** nonempty finite graphs of maximum degree $\Delta \ge 0$ (including $\Delta = 2$), with equality if and only if $G \cong S_{\Delta+1} \cup \overline{K_{|V(G)| - \Delta - 1}}$.

## Source & Attribution

- **Title**: *Ratio of the number of $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index*
- **Author(s)**: Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi
- **Copyright**: Copyright © 2026 Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11813 (`arXiv:2604.11813v1`, submitted 2026-04-10); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and inline example in Sections 1–4 of `arXiv:2604.11813v1` (`Ratio.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on Mathlib's `SimpleGraph` carrier inside `namespace Papers.arxiv_2604_11813`, with no external `megatheorem` axioms or conditional conjecture hypotheses.

Given a finite simple graph $G$, let $\sigma_k(G)$ denote the number of vertex subsets inducing exactly $k$ edges (with $\sigma_0(G)$ the Merrifield–Simmons index), and let

$$Q(G) = \frac{\sigma_1(G)}{\sigma_0(G)}.$$

One minor discrepancy in the equality condition of the unlabeled maximum-degree lower-bound theorem in Section 3 (`Ratio.tex`, lines 388–394) at $\Delta = 2$ is documented in `## Formalization Notes` alongside both a counterexample on $S_3$ and sharp repaired characterizations.

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Sections 1–2 (Introduction & graph setup) | `Papers/arxiv_2604_11813/Defs.lean` | `IsNearlyIndepSet`, `nearlyIndepCount` ($\sigma_k(G)$), `nearlyIndepRatio` ($Q(G)$), `deleteVerts` ($G - S$), `finStarGraph` ($S_n$) and closed forms $\sigma_1(S_n) = n - 1$, $\sigma_0(S_n) = 2^{n-1} + 1$, $Q(S_n) = \frac{n-1}{2^{n-1}+1}$ |
| Section 2 (`\label{Sec:PRE}`, Preliminary Results) | `Papers/arxiv_2604_11813/Preliminaries.lean` | Vertex-deletion recurrences for $\sigma_0$ and $\sigma_1$, extremal star bounds on connected graphs, indexed disjoint unions and connected components via `SimpleGraph.sigmaGraph` and `SimpleGraph.connectedComponentSigmaIso`, and additivity / isolated-vertex invariance of $Q$ |
| Section 3 (`\label{Sec:LOW}`, Lower bounds) | `Papers/arxiv_2604_11813/LowerBounds.lean` | General lower bound $Q(G) \ge 0$, edge-deletion example $Q(P_4) = 5/8 < 6/9 = Q(2K_2)$, star lower bound on connected graphs and trees, $\Delta = 1$ bound $Q(G) \ge 1/3$, second-smallest ratio for $n \ge 4$, and maximum-degree lower bounds $Q(G) \ge \min\{1/3, Q(S_{\Delta+1})\}$ and $Q(G) \ge Q(S_{\Delta+1})$ |
| Section 4 (`\label{Sec:UPP}`, Upper bounds) | `Papers/arxiv_2604_11813/UpperBounds.lean` | Tree leaf-deletion bounds and weighted-average identity, sharp forest bound $Q(F) \le \frac{1}{3}(n - 1)$ attained at $P_1, P_2$, and improved sharp forest bound $Q(F) \le \frac{1}{4} n - \frac{1}{6}$ attained uniquely at $P_2$ |
| Umbrella | `Papers/arxiv_2604_11813.lean` | Re-exports all four modules |
