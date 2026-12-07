# Linear Clique-Width and Modular Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Linear clique-width and modular decomposition* by Robert Brignall, Michal Opler, and Vincent Vatter (`arXiv:2602.22089v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Linear clique-width and modular decomposition*
- **Author(s)**: Robert Brignall, Michal Opler, Vincent Vatter
- **Copyright**: Copyright © 2026 Robert Brignall, Michal Opler, Vincent Vatter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22089 (`arXiv:2602.22089`, version `v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, observation, proposition, and theorem in the compiled paper (`arXiv:2602.22089v1`, Sections 1–4; Section 5 consists of concluding remarks without numbered statements) is formalized on canonical `SimpleGraph` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or unproved hypotheses:

- **Theorem 1.1 (Brignall–Korpelainen–Vatter)**: `Papers.arxiv_2602_22089.thm_bkv` — a hereditary subclass of cographs has bounded linear clique-width if and only if it contains neither all quasi-threshold graphs nor all complements of quasi-threshold graphs.
- **Theorem 1.2**: `Papers.arxiv_2602_22089.thm_primes_bdd_lcw` — a hereditary graph class has bounded linear clique-width if and only if its prime members have bounded linear clique-width and it contains neither all quasi-threshold graphs nor all complements of quasi-threshold graphs.
- **Observation 2.1 & Unboundedness of $\operatorname{lcw}(Q_t)$, $\operatorname{lcw}(\overline{Q}_s)$**: `Papers.arxiv_2602_22089.obs_universal_qt`, `Papers.arxiv_2602_22089.obs_universal_coqt`, `Papers.arxiv_2602_22089.unbounded_lcw_univQT`, `Papers.arxiv_2602_22089.unbounded_lcw_univCoQT`, `Papers.arxiv_2602_22089.unbounded_lcw_quasiThreshold`, and `Papers.arxiv_2602_22089.unbounded_lcw_coQuasiThreshold` — explicit universal quasi-threshold graphs $Q_t$ (`univQTG t`) and universal co-quasi-threshold graphs $\overline{Q}_s$ (`univCoQTG s`), induced-subgraph universality, and unbounded linear clique-width via sink-augmented linear $k$-expression lower bounds on recursive ternary quasi-threshold trees.
- **Theorem 3.1**: `Papers.arxiv_2602_22089.thm_mod_decomp` — existence and uniqueness of the prime inflation skeleton $H$ on at least two vertices for every finite graph $G$ on at least two vertices, together with module uniqueness along a skeleton graph isomorphism when $|V(H)| \ge 4$.
- **Proposition 3.2**: `Papers.arxiv_2602_22089.prop_lcw_inflation` — $\operatorname{lcw}(H[G_v : v \in V(H)]) \le \operatorname{lcw}(H) + \max_{v \in V(H)} \operatorname{lcw}(G_v)$.
- **Proposition 3.3**: `Papers.arxiv_2602_22089.prop_lcw_inflation_comp` — $\operatorname{lcw}(H[G_v : v \in V(H)]) \le 1 + \max_{v \in V(H)} \operatorname{lcw}(G_v)$ when $H$ is complete or anti-complete.
- **Proposition 3.4**: `Papers.arxiv_2602_22089.prop_lcw_reorder` — reordering an lcw expression so a chosen vertex $v$ is inserted first at the cost of at most one extra label.
- **Proposition 3.5**: `Papers.arxiv_2602_22089.prop_lcw_two_modules` — in any inflation $G = H[G_v : v \in V(H)]$ with $|V(H)| \ge 2$, either $\operatorname{lcw}(G_x) = \operatorname{lcw}(G)$ for some $x$ or there exist distinct $x \neq y$ with $\operatorname{lcw}(G_x), \operatorname{lcw}(G_y) \ge \operatorname{lcw}(G) - \operatorname{lcw}(H) - 1$.
- **Proposition 4.1**: `Papers.arxiv_2602_22089.prop_main` — if every prime induced subgraph of $G$ has linear clique-width at most $m$ and $\operatorname{lcw}(G) \ge (m + 2)(t + s)$ for $t, s \ge 1$, then $Q_t \le G$ or $\overline{Q}_s \le G$.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Key Contents |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers/arxiv_2602_22089/MainTheorems.lean` | `thm_bkv` (Theorem 1.1), `thm_primes_bdd_lcw` (Theorem 1.2) |
| Section 2 (Linear Clique-Width and Universal Quasi-Threshold Graphs) | `Papers/arxiv_2602_22089/SinkCliqueWidth.lean`, `SinkSimulation.lean`, `SinkActiveSimulation.lean`, `SinkLowerBounds.lean`, `UniversalQuasiThreshold.lean` | Sink-augmented linear $k$-expressions, universal graphs `univQTG` ($Q_t$) and `univCoQTG` ($\overline{Q}_s$), `obs_universal_qt` / `obs_universal_coqt` (Observation 2.1), and unboundedness of $\operatorname{lcw}(Q_t)$ and $\operatorname{lcw}(\overline{Q}_s)$ |
| Section 3 (Modular Decomposition) | `Papers/arxiv_2602_22089/InflationBounds.lean`, `MainTheorems.lean` | `thm_mod_decomp` (Theorem 3.1), `prop_lcw_inflation` (Proposition 3.2), `prop_lcw_inflation_comp` (Proposition 3.3), `prop_lcw_reorder` (Proposition 3.4), `prop_lcw_two_modules` (Proposition 3.5) |
| Section 4 (Proof of Theorem 1.2) | `Papers/arxiv_2602_22089/MainTheorems.lean` | `prop_main` (Proposition 4.1), proof of `thm_primes_bdd_lcw` (Theorem 1.2), and non-vacuity witnesses |
| Shared Structural Graph Prerequisites | `PaperLib/Combinatorics/StructuralDecomposition/{CliqueWidth,Modular,ModularDecomposition,QuasiThreshold}.lean` | Reusable `SimpleGraph` clique-width and linear clique-width (`cliqueWidth`, `linearCliqueWidth`), Gallai prime modular decomposition, and quasi-threshold / co-quasi-threshold graphs |
