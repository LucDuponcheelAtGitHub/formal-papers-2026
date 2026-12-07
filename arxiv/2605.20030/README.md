# Take It or Leave It: Intent-Controlled Partial Optimal Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **arXiv:2605.20030v1**.

## Source & Attribution

- **Title:** Take It or Leave It: Intent-Controlled Partial Optimal Transport
- **Authors:** Salil Parth Tripathi (OceanDataLab), Bertrand Chapron (Ifremer), Fabrice Collard (OceanDataLab), Nicolas Courty (Université Bretagne Sud), and Ronan Fablet (IMT Atlantique)
- **Copyright:** Copyright © 2026 Salil Parth Tripathi, Bertrand Chapron, Fabrice Collard, Nicolas Courty, and Ronan Fablet (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2605.20030 (`arXiv:2605.20030v1`, submitted 2026-05-19, updated 2026-05-21)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties:** The original work is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_2605_20030/` (exported via `Papers/arxiv_2605_20030.lean`) and the accompanying `README.md` files are an AI-generated formalization adapted from `arXiv:2605.20030v1` by translating its mathematical definitions, propositions, proofs, and analytical counterexamples into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, propositions, proofs, and analytical counterexamples in `arXiv:2605.20030v1` (Sections 2–3 and Appendices A, C, D, E, F, G, H, and L) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or unproven conjecture hypotheses. All paper declarations reside in `namespace Papers.arxiv_2605_20030` and build on canonical upstream carriers (`Matrix.transportPolytope`, `Matrix.HasMarginals`, `Matrix.relEntropy`, `LinearProgramming`, and `Optimization.klDivergenceScalar`):

- **Slack formulation and reduced Lagrangian sub-coupling form (Section 2, Section 3.1, Appendix C.1–C.2):**
  The discrete balanced Kantorovich problem (Eq. (1)) over `Matrix.transportPolytope`, the intent-controlled partial optimal transport (IC-POT) slack problem (Eq. (2)), equivalence up to the constant $\langle c_s, \mu \rangle + \langle c_t, \nu \rangle$ with the generalized Caffarelli–McCann Lagrangian sub-coupling problem over $\Gamma_{\le}(\mu, \nu)$ with separable pointwise rebate $c_s(i) + c_t(j)$ (**Proposition 1**), and reduction to constant-rebate partial optimal transport with uniform rebate $\lambda = \alpha + \beta$ when $c_s(i) = \alpha$ and $c_t(j) = \beta$ (**Proposition 2**).
- **Augmented-support balanced Kantorovich equivalence (Section 3.3, Appendix C.3):**
  Exact feasibility bijection onto `Matrix.transportPolytope`, bottom-right transported-mass identity $\bar{P}_{n+1,m+1} = \sum_{i,j} P_{ij}$, objective preservation, optimality equivalence, and optimal-value equality between the IC-POT slack problem (Eq. (2)) and balanced Kantorovich optimal transport on supports augmented by dummy source and target points with marginals $\bar{\mu} = (\mu, \|\nu\|_1)$, $\bar{\nu} = (\nu, \|\mu\|_1)$ and block cost matrix $\bar{C}$ (**Proposition 6**).
- **Dual caps, complementary slackness, and admissible support (Section 3.2, Appendix D):**
  Lagrangian rearrangement, finiteness characterization of the nonnegative Lagrangian infimum, weak and strong linear programming duality for the dual problem with local acceptance caps $f_i \le c_s(i)$ and $g_j \le c_t(j)$ (**Proposition 3**, Eq. (3)), primal-dual complementary slackness (**Proposition 4**), and exact edge-removal objective variation $\Delta = P_{ij}(c_s(i) + c_t(j) - C_{ij})$ yielding the admissible-support rules for strictly dominated ($C_{ij} > c_s(i) + c_t(j)$) and threshold ($C_{ij} = c_s(i) + c_t(j)$) edges (**Proposition 5**).
- **Strict separation from constant-cost partial OT and exact sparse LP solver (Section 3.2, Appendices D–E):**
  The two-source one-target proof of strict separation showing no constant-cost partial optimal transport model $(\alpha, \beta)$ can reproduce the unique IC-POT optimum (`not_exists_constant_cost_unique_optimum_sepInstance`), restriction of the IC-POT linear program to the admissible edge set $E = \{(i, j) : C_{ij} \le c_s(i) + c_t(j)\}$, equality of optimal values, mutual optimality transfer between the full and sparse LPs (**Proposition 7**), and the uniform-cap cardinality bound $|E| \le \#\{(i, j) : C_{ij} \le K_s + K_t\}$.
- **Obstructions to standard entropic Sinkhorn reduction and KL-UOT comparison (Appendix L):**
  Objective non-equivalence of the entropically regularized slack problem (Eq. (4)) and standard balanced entropic optimal transport on the augmented support due to the extra total-transported-mass term $\varepsilon \phi(e)$ together with concrete minimizer non-equivalence for every $\varepsilon > 0$ (**Proposition 8**), the $n$-fold and $m$-fold dummy-to-point mass ratio on uniform empirical marginals (**Proposition 9**), existence, uniqueness, strict positivity, and exponential Gibbs kernel scaling of the augmented entropic minimizer $\bar{P}^{(\varepsilon)}$, convergence $\bar{P}^{(\varepsilon)} \to \bar{P}^{(\infty)} = \frac{1}{M}\bar{\mu}\bar{\nu}^\top$ as $\varepsilon \to +\infty$ with closed-form dummy row and column limits (**Proposition 10**), and the weighted KL-UOT objective, rejected-mass reformulation, and strict convexity comparison over `Optimization.klDivergenceScalar`.
- **Unmatched-cost profile constructions and geophysical evaluation metrics (Appendices A, F, G, H):**
  Affine rejection-pressure modulation $c_s(i) = c_{\min} + (c_{\max} - c_{\min}) r_i$, normalized posterior entropy with its simplex $[0, 1]$ range bound and confidence-based unmatched costs, $k$-NN prototype-support unmatched costs, and geophysical comparable recovery, unmatch precision, reliable loss, and spurious transport metrics with mass conservation and $[0, 1]$ range bounds.

Section 4 and the empirical benchmark tables and plots in Appendices A–B, G, and I–K report empirical evaluations on synthetic and benchmark datasets; their mathematical unmatched-cost definitions and metrics are formalized in `Papers/arxiv_2605_20030/ProfilesAndMetrics.lean`.

## Section-to-Module Mapping

| Paper Section / Appendix | Formalized Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section 2, Section 3.1, Appendix C.1–C.2 | Balanced Kantorovich OT (Eq. (1)), IC-POT slack formulation (Eq. (2)), **Proposition 1**, **Proposition 2** | `Papers/arxiv_2605_20030/SlackAndSubcoupling.lean` |
| Section 3.3, Appendix C.3 | **Proposition 6** augmented-support balanced Kantorovich equivalence | `Papers/arxiv_2605_20030/AugmentedSupport.lean` |
| Section 3.2, Appendix D | **Proposition 3** (Eq. (3)), strong LP duality, **Proposition 4**, **Proposition 5** | `Papers/arxiv_2605_20030/DualAndDominated.lean` |
| Section 3.2, Appendices D–E | Two-source one-target strict separation from constant-cost partial OT; **Proposition 7** sparse LP equivalence on $E$ and uniform-cap sparsity bound | `Papers/arxiv_2605_20030/SeparationAndSparsity.lean` |
| Appendix L | Entropic slack objective (Eq. (4)), **Proposition 8**, **Proposition 9**, Gibbs scaling of $\bar{P}^{(\varepsilon)}$, **Proposition 10**, weighted KL-UOT comparison | `Papers/arxiv_2605_20030/EntropicLimitations.lean` |
| Appendices A, F, G, H | Affine rejection-pressure modulation, OPDA entropy-based and prototype-support unmatched profiles, geophysical recovery/precision/loss/spurious-transport metrics | `Papers/arxiv_2605_20030/ProfilesAndMetrics.lean` |
| Umbrella | Re-export of all paper modules | `Papers/arxiv_2605_20030.lean` |
