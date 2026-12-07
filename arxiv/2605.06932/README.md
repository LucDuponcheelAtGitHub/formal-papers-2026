# Formalization of *Aquaman: A Transparent Proxy Architecture for Quantum Resilient Key Establishment*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Aquaman: A Transparent Proxy Architecture for Quantum Resilient Key Establishment*
- **Author(s)**: Tushin Mallick, Ashish Kundu, Ramana Kompella
- **Copyright**: Copyright © 2026 Tushin Mallick, Ashish Kundu, Ramana Kompella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06932 (`arXiv:2605.06932v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This Lean 4 formalization proves all mathematical definitions, theorems, corollaries, claims, worked examples, and generalizations in `main.tex` (`arXiv:2605.06932`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Prototype engineering sections (Flask API endpoints, NFC kiosk workflow, and AWS EC2 latency benchmarks in Sections 4, 5.1, 5.5, and 6) contain no mathematical theorems and are outside the formal mathematical scope.

All declarations live in `namespace Papers.arxiv_2605_06932` and are re-exported by `Papers/arxiv_2605_06932.lean`:

- [`Papers/arxiv_2605_06932/CapacityModel.lean`](Papers/arxiv_2605_06932/CapacityModel.lean) — Section 5.4 (`\label{sec:heterogeneity}`, `main.tex:857-940`): capacity vectors, budget and convex-cost constraints, recovery probability, Theorem 1, Lagrangian & box-constrained minimax optimality of uniform fragment allocation, Corollary 1, the smartphone worked example, and the convex-cost generalization `φ(c) = c ^ k`.
- [`Papers/arxiv_2605_06932/ProxyPool.lean`](Papers/arxiv_2605_06932/ProxyPool.lean) — Section 5.2 (`\label{sec:pool-formal}`, `main.tex:736-824`): truncated geometric hop-count expectation bound, Claims 1–3 (QKMS Bayesian and statistical anonymity, path-tracing bound, and entry-exit correlation bound under both independent uniform hops and distinct-successor hops), and orthogonality of multi-path secrecy and proxy-pool metadata privacy.

## Mapping to the Paper

| Paper reference (`main.tex`) | Lean declaration (`Papers.arxiv_2605_06932`) | Summary |
| :--- | :--- | :--- |
| §5.2 Setup (`main.tex:754-756`) | `truncGeomHopPMF`, `truncGeomExpectation_eq_div`, `truncGeomExpectation_le_min` | Truncated geometric hop count on `{1, ..., hMax}` with `E[h] = (1 - q ^ hMax) / (1 - q) ≤ min(1 / (1 - q), hMax)`. |
| §5.2 Claim 1 (`main.tex:768-775`) | `poolExitPMF_eq_uniform`, `qkms_anonymity_posterior_eq_prior`, `qkms_anonymity_statisticallyClose`, `noSelfLoopPathPMF_exit_eq_uniform` | Exit proxy is uniformly distributed on `P` and independent of client identity (posterior equals prior; zero statistical distance). |
| §5.2 Claim 2 (`main.tex:777-786`) | `pathTracingProb_eq`, `tendsto_pathTracingProb_zero` | `Pr[path ⊆ S] = (a / P) ^ h`, decaying exponentially to `0` as `h → ∞` when `a < P`. |
| §5.2 Claim 3 (`main.tex:788-798`) | `entryExitPair_eq_uniform`, `entryExitCorrelation_eq`, `noSelfLoop_entryExitCorrelation_eq`, `noSelfLoop_entryExitCorrelation_error` | Exact `Pr[e ∈ S ∧ x ∈ S] = (a / P) ^ 2` for `h ≥ 2` under i.i.d. uniform hops, plus exact closed form and `1 / (4 (P - 1) ^ t)` error bound under distinct-successor hops. |
| §5.2 Orthogonality (`main.tex:800-810`) | `combinedExperiment_fst_eq`, `combinedExperiment_snd_eq`, `combinedExperiment_joint_event`, `combinedExperiment_capacityModel_marginal` | Proxy pool leaves multi-path recovery probability unchanged; joint compromise factors as secrecy `×` metadata privacy. |
| §5.4 Model (`main.tex:860-882`) | `feasibleCapacities`, `convexCostCapacities`, `recoveryProb`, `natRecoveryProb`, `uniformAlloc`, `maxRecoveryProb` | Capacity vectors `c ∈ [0, 1]^d`, budget constraint `∑ c_i ≤ B`, and recovery probability `∏ c_i ^ n_i`. |
| §5.4 Theorem 1 (`\label{thm:decay}`, `main.tex:884-900`) | `isGreatest_recoveryProb_uniform`, `maxRecoveryProbUniform_eq`, `isGreatest_natRecoveryProb_uniform`, `maxRecoveryProbUniform_strictAnti`, `tendsto_maxRecoveryProbUniform_zero` | Under uniform allocation `n_i = n / d`, `P_rec^*(d) = (B / d) ^ n`, strictly decreasing and converging to `0` as `d → ∞`. |
| §5.4 Defender-optimality (`main.tex:903-908`) | `isGreatest_recoveryProb_unconstrained`, `maxRecoveryProb_le_lagrangianFormula`, `maxRecoveryProb_eq_lagrangianFormula_iff`, `lagrangianFormula_uniform_le`, `lagrangianFormula_uniform_lt_of_ne`, `uniform_minimax_le`, `uniform_minimax_strict` | Exact analysis of the Lagrangian formula (see Formalization Notes) and unconditional strict minimax optimality of uniform allocation over `[0, 1]^d`. |
| §5.4 Corollary 1 (`\label{cor:diversity}`, `main.tex:910-914`) | `required_diversity_le`, `maxRecoveryProbUniform_le_iff_diversity` | `P_rec^*(d) ≤ ε ↔ d ≥ B * ε ^ (-1 / n)`. |
| §5.4 Example (`main.tex:917-923`) | `example_smartphone_d4`, `example_smartphone_d8` | For `n = 8, B = 2`: `P_rec^*(4) = 2 ^ (-8)` and `P_rec^*(8) = 2 ^ (-16)`. |
| §5.4 Convex cost (`main.tex:926-929`) | `isGreatest_recoveryProb_convexCost`, `maxRecoveryProbConvexCost_eq`, `maxRecoveryProbConvexCost_strictAnti`, `tendsto_maxRecoveryProbConvexCost_zero` | Under `∑ c_i ^ k ≤ B` (`k > 0`, generalizing `k ≥ 1`), `P_rec^*(d) = (B / d) ^ (n / k)` with persistent decay in `d`. |

## Formalization Notes

1. **Box-constraint boundary condition in the Lagrangian formula (`main.tex:903-908`, `arXiv:2605.06932`)**:
   In the paragraph *Defender-optimality of uniform $n_i$* (`main.tex:903-908`), the paper writes that for an arbitrary allocation $\{n_i\}$ summing to $n$, a Lagrangian computation gives $P_{\mathrm{rec}}^\star(\{n_i\}) = (B/n)^n \prod_i n_i^{n_i}$. This formula corresponds to the maximizer $c_i^\star = B n_i / n$ of the relaxed nonnegative budget simplex (`unconstrainedCapacities d B`, proved exact in `isGreatest_recoveryProb_unconstrained`), without enforcing the per-channel box upper bound $c_i \le 1$ from `c ∈ [0, 1]^d` (`eq:budget`, `main.tex:866-873`).

   When $B \in (1, d)$ and some coordinate satisfies $B n_i > n$, the unconstrained maximizer has $c_i^\star > 1$ and is infeasible in `[0, 1]^d`, causing $(B/n)^n \prod_i n_i^{n_i}$ to strictly overestimate the true box-constrained maximum `maxRecoveryProb d B alloc` (and even to exceed $1$). Two concrete compiling counterexamples satisfying all standing hypotheses of Section 5.4 are proved under standard Lean axioms:
   - `Papers.arxiv_2605_06932.lagrangianFormula_counterexample_boundary`: `d = 2`, `B = 3/2 ∈ (0, 2)`, `n = 2`, `alloc = ![2, 0]`, giving `maxRecoveryProb = 1 < 9/4 = lagrangianFormula`.
   - `Papers.arxiv_2605_06932.lagrangianFormula_counterexample_pos`: `d = 4`, `B = 2 ∈ (0, 4)`, `n = 8`, strictly positive `alloc = ![5, 1, 1, 1]` (within the paper's own `main.tex:917-920` parameter regime), giving `maxRecoveryProb = 1/27 < 3125/65536 = lagrangianFormula`.

   **Sharp characterization and preservation of the minimax conclusion**: We prove `maxRecoveryProb_le_lagrangianFormula` (the formula is always an upper bound) and `maxRecoveryProb_eq_lagrangianFormula_iff` (equality holds on `[0, 1]^d` if and only if `∀ i, B * alloc i ≤ n`, which holds automatically whenever `B ≤ 1` or for uniform allocations since `B < d`). Moreover, the headline conclusion that uniform allocation `n_i = n / d` is the unique defender minimax strategy **holds unconditionally** for all `B ∈ (0, d)` even with the box constraint `c ∈ [0, 1]^d`: we prove both the paper's `x log x` strict-convexity minimization of the Lagrangian expression (`lagrangianFormula_uniform_le`, `lagrangianFormula_uniform_lt_of_ne`) and the direct box-constrained minimax theorems (`uniform_minimax_le`, `uniform_minimax_strict`).

2. **Proxy-pool hop models (`main.tex:748-798`, `arXiv:2605.06932`)**:
   In Section 5.2, the setup specifies forwarding to a uniformly chosen successor in $\mathcal{P}$ (with replacement), under which Claims 1, 2, and 3 ($h \ge 2$) are exact identities for every pool size $P \ge 1$ (`poolExitPMF_eq_uniform`, `pathTracingProb_eq`, `entryExitCorrelation_eq`). To also capture the parenthetical remark in Claim 3 ("exact for $h \ge 2$ in the limit of large $P$", `main.tex:792-793`), we additionally formalize the distinct-successor (no-self-loop) random walk on $\mathcal{P}$ for $P \ge 2$ (`noSelfLoopPathPMF`), proving exact uniform exit anonymity (`noSelfLoopPathPMF_exit_eq_uniform`), the exact closed-form correlation probability (`noSelfLoop_entryExitCorrelation_eq`), and the explicit large-$P$ error bound `1 / (4 * (P - 1) ^ t)` (`noSelfLoop_entryExitCorrelation_error`).
