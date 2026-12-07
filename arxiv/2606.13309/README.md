# Biased Alon–Krivelevich–Spencer–Szabó Criterion for the Discrepancy Game

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Theorem 1.2 (`biased.tex:196-232` vs. `biased.tex:1059` and `biased.tex:1154-1158`)**:
   - **Note**: The introduction statement of Beck's uniform biased theorem writes
     $$\alpha = \left(1 + O\!\left(pq\sqrt{\frac{\log m}{(p+q)n}}\right)\right) 2pq\sqrt{\frac{\log m}{(p+q)n}}$$
     with a strict inequality $\bigl||B \cap e| - \frac{p}{p+q}n\bigr| < \frac{\alpha}{p+q}n$, without specifying $m \ge 2$ or $n \ge 1$ and without subscripting $O$ by $(p, q)$. When $m = 1$, $\log m = \log 1 = 0$ gives $\alpha = 0$, making the strict inequality $\bigl||B \cap e| - \frac{p}{p+q}n\bigr| < 0$ unsatisfiable (for example, on a $2$-uniform hypergraph on two vertices with one edge and $p = q = 1$, every play yields $|B \cap e| = 1 = \frac{1}{2}\cdot 2$, so the deviation is $0 \not< 0$); similarly, when $n = 0$ and $m \ge 1$, the strict bound $< 0$ is unsatisfiable. Moreover, in the paper's Section 2 derivation of Theorem 1.2 (`biased.tex:1059, 1154-1158`), the proof itself sets $\Lambda = \log(2m)$ and obtains $O_{p,q}(\cdot)$ rather than $\log m$.
   - **Lean counterexample**: `Papers.arxiv_2606_13309.beck_uniform_one_edge_counterexample` (`Papers/arxiv_2606_13309/Specializations.lean`) constructs the $2$-uniform single-edge hypergraph on `Fin 2` ($H.\mathrm{size} = 1$, $(1 + 1) \mid H.\mathrm{order}$) and proves that for every constant $C \in \mathbb{R}$, Balancer has no winning strategy in either the full $(1:1)$-game or the complete-round $(1:1)$-game satisfying the literal $\log m$ strict bound.
   - **Amended statements**:
     - `Papers.arxiv_2606_13309.beck_uniform_discrepancy_log_two_m` (and `beck_uniform_discrepancy_log_two_m_interval`) formalizes the Section 2 proof with $\Lambda = \log(2m)$ and $C = C(p, q)$ for all $p, q \ge 1$, $n \ge 1$, and $m = H.\mathrm{size} \ge 0$, without requiring dummy vertices or $(p+q) \mid |V|$.
     - `Papers.arxiv_2606_13309.beck_uniform_discrepancy_of_two_le_p_eight_le_size` proves the literal $\log m$ bound under $p \ge 2$, $q \ge 1$, $n \ge 1$, and $m \ge 8$ using the sharp quadratic coefficient $p(p+1)q^2 / (2(p+q))$.
2. **Theorem 1.1 (`biased.tex:169-188`) and Theorem 1.4 (`biased.tex:281-305`)**:
   - `Papers.arxiv_2606_13309.akss_fair_discrepancy_criterion` and `akss_fair_discrepancy_sqrt_log` match Theorem 1.1 literally without requiring `H.HasNonemptyEdges` or `0 < H.size` (empty edges are ruled out by the exponential sum condition in the former and have zero discrepancy in the latter). Similarly, `biased_discrepancy_criterion` omits the redundant `H.HasNonemptyEdges` and target-nonnegativity hypotheses from Theorem 1.4.

## Source & Attribution

- **Title**: *A complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the discrepancy game*
- **Author(s)**: Yaping Mao, Meiqin Wei, Gang Yang
- **Copyright**: Copyright © 2026 Yaping Mao, Meiqin Wei, Gang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13309 (`arXiv:2606.13309v2`; submitted 2026-06-15, arXiv `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical content of `biased.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Biased $(p : q)$ Discrepancy Game & Strategy Equivalence**: Complete-round and full-game (including any final incomplete round) inductive winning predicates on finite boards and finite hypergraphs (`Hypergraph V`), equivalence with explicit deterministic `BalancerStrategy` functions, divisibility and incomplete-round bridges, and the signed biased edge discrepancy $D_e = q|B \cap e| - p|U \cap e| = (p+q)|B \cap e| - p|e|$.
- **Normalizing Factors & Local Estimates**: Existence, uniqueness, monotonicity, and special values of $R^+_{p,q}(t)$ and $R^-_{p,q}(s)$, Lemma 2.3 ($e^{-pt} < R^+_{p,q}(t) < e^{qt}$, $e^{-qs} < R^-_{p,q}(s) < e^{ps}$, and $R^\pm_{p,q} > 1$), sharp local cubic Taylor estimates, and Lemma 3.1 ($\log R^\pm_{p,q}(x) \le A x^2$ on $[0, \tau]$).
- **Main Biased Discrepancy Criterion (Theorem 1.4)**: Lemma 2.1 (one-edge exchange bound), Lemma 2.2 (simultaneous $p$-subset selection), potential induction over complete rounds, general-board incomplete-round bounds, and Theorem 1.4 in both signed-discrepancy and density-deviation forms.
- **Specializations (Theorems 1.1 and 1.2)**: Recovery of the fair alternating `(1 : 1)` AKSS criterion (`akss_fair_discrepancy_criterion`, `akss_fair_discrepancy_criterion_indexed`, `akss_fair_discrepancy_sqrt_log`) and Beck's uniform biased theorem (`beck_uniform_discrepancy_log_two_m`, plus the literal $\log m$ form for $p \ge 2, m \ge 8$; see `## Formalization Notes` for the $m = 1$ / $\log m$ vs $\log(2m)$ note).
- **Pseudorandom Graph Application (Theorem 1.5)**: Complete-graph edge game on $K_n$, auxiliary star and bipartite $k$-set hyperedges, double-counting averaging over $k$-subsets, and the degree and bipartite edge-density discrepancy guarantees (`pseudorandom_graph_game`, `pseudorandom_graph_game_absorbed`).

## Module Map

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Game setup & `D_e` (Eq. (1.1), `biased.tex:245-249`) | `Papers/arxiv_2606_13309/Game.lean` | `BalancerWinsComplete`, `BalancerWins`, `BalancerStrategy`, `edgeDiscrepancy`, `HypergraphBalancerComplete`, `HypergraphBalancerWins` |
| Factors `R^+_{p,q}`, `R^-_{p,q}`, Lemmas 2.3 & 3.1 | `Papers/arxiv_2606_13309/Factors.lean` | `factorRoot`, `rPlus`, `rMinus`, `rPlus_one_one`, `one_lt_rPlus`, `exists_log_rPlus_rMinus_le_cubic`, `exists_log_rPlus_rMinus_le_quadratic` |
| Lemmas 2.1–2.2 & Theorem 1.4 (`biased.tex:281-305`) | `Papers/arxiv_2606_13309/MainTheorem.lean` | `exchangeTerm`, `one_edge_potential_le_zero`, `simultaneous_potential_le_zero`, `balancerGameWins_potential_le_one`, `biased_discrepancy_criterion`, `biased_discrepancy_criterion_share` |
| Theorems 1.1 & 1.2 (`biased.tex:169-232`) | `Papers/arxiv_2606_13309/Specializations.lean` | `akss_fair_discrepancy_criterion`, `akss_fair_discrepancy_sqrt_log`, `beck_uniform_discrepancy_log_two_m`, `beck_uniform_discrepancy_of_two_le_p_eight_le_size`, `beck_uniform_one_edge_counterexample` |
| Theorem 1.5 (`biased.tex:344-370`) | `Papers/arxiv_2606_13309/Pseudorandom.lean` | `completeEdgeBoard`, `claimedGraph`, `bipartiteEdgeCount`, `choose_le_exp_div`, `pseudorandom_graph_game`, `pseudorandom_graph_game_absorbed` |

## Building & Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2606_13309.Specializations'
lake exe axioms --module 'Papers.arxiv_2606_13309.Pseudorandom'
```
