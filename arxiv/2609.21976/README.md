# Multiplicative Optimism for Constant Regret in Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multiplicative Optimism for Constant Regret in Games* by Ashkan Soleymani and Georgios Piliouras (`arXiv:2609.21976v1`).

## Formalization Notes

**Paper**: Ashkan Soleymani and Georgios Piliouras, *Multiplicative Optimism for Constant Regret in Games*, `arXiv:2609.21976v1` (https://arxiv.org/abs/2609.21976).

None.

## Source & Attribution

- **Title**: *Multiplicative Optimism for Constant Regret in Games*
- **Author(s)**: Ashkan Soleymani, Georgios Piliouras
- **Copyright**: Copyright © 2026 Ashkan Soleymani, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21976 (`arXiv:2609.21976v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, lemmas, propositions, theorems, and corollaries of `arXiv:2609.21976v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or conditional conjecture hypotheses:

- **Algorithm and potential construction (Section 2)**: the piecewise scalar potential $f$, asymmetric power weights $a_c$, aggregated $\ell_{c-1}$ potential $\Psi_i(\vec{U})$ with scale $c = 2 + \log d$, and uncoupled Multiplicatively Optimistic Regret Matching (`MORM`) update
  $$\vec{x}_i^{(t)}[a] \propto a_c\bigl(\eta \vec{U}_i^{(t)}[a]\bigr)\bigl(1 + 4 \eta \vec{u}_i^{(t-1)}[a]\bigr)$$
  on canonical probability simplices `Convexity.StdSimplex ℝ (A i)`, together with equivalence to the gradient-based rule, full-support and uniform-initialization properties, equality of pure-action and mixed-comparator external regret, and the log-sum-exp Multiplicative Weights Update specialization.
- **Potential geometry, multiplicative stability, and Taylor bounds (Section 4.1–4.2, Appendix B)**: convexity, $C^1$ regularity, local Lipschitz continuity of $\nabla \Psi_i$, total derivative mass $\sum_a \partial_a \Psi_i(\vec{U}) \le 3$, weighted Fréchet Hessian and almost-everywhere directional second-derivative bounds $0 \preceq \nabla^2 \Psi_i(\vec{U}) \preceq \mathrm{diag}(\partial_a \Psi_i(\vec{U}))$, multiplicative stability of gradient weights and consecutive strategies, the one-step weighted Taylor bound, single-round optimistic cancellation, and the cumulative potential telescope bound.
- **Response stability, strategy movement, and potential-level RVU inequality (Section 4.3–4.4, Appendix C)**: normalization compensation $(a_c'(z)/a_c(z))^2 / \sum_b \partial_b \Psi(\vec{U}) \le 3$, squared Hellinger speed as logarithmic-derivative variance and path-integral movement along positive Lipschitz simplex curves, optimistic-correction and cumulative-input path estimates, one-step squared Hellinger movement control, and the potential-level Regret-bounded-by-Variation-in-Utilities (RVU) inequality.
- **Hellinger product comparison, constant self-play regret, and CCE convergence (Section 2.3, Section 4.5–4.7, Appendix D)**: total-variation and $[0,1]$/$[-1,1]$ expectation bounds under square-root Euclidean distance, subadditivity of squared Hellinger distance across finite product distributions (`GameTheory.productStdSimplex`), fixed-game centered prediction-error control without extra player factors, uniform $16 n c$ squared Hellinger path length, horizon-independent individual regret $\mathrm{Reg}_i^{(T)} \le 96 \sqrt{n}\,(2 + \log d)$ for $\eta = 1 / (32 \sqrt{n})$, and $96 \sqrt{n}\,(2 + \log d) / T$-coarse correlated equilibrium convergence of the empirical joint distribution (`GameTheory.IsEpsCoarseCorrelatedEquilibrium`, `GameTheory.averageStdSimplex`).
- **Adaptive learning-rate safeguard and combined guarantees (Section 2.3, Appendix E)**: the potential-excess learning-rate safeguard keeping $\Psi_i(\eta_i^{(t)} \vec{U}_i^{(t)}) \le 4 c$, reciprocal squared learning-rate control $1 / (\eta_i^{(T+1)})^2 \le 1024 n + 49 T / c$, worst-case regret $\mathrm{Reg}_i^{(T)} \le 96 \sqrt{n}\,(2 + \log d) + 21 \sqrt{T (2 + \log d)}$ against arbitrary causal history-dependent adversaries, exact inactivity of the safeguard under fixed-game self-play, and the combined $O(\sqrt{n} \log d)$ / $O(\sqrt{n} \log d + \sqrt{T \log d})$ main theorem.

## Module Architecture

All paper-specific declarations reside inside `namespace Papers.arxiv_2609_21976`, exported through `Papers/arxiv_2609_21976.lean`:

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `PaperLib/Optimization/GameTheory/CoarseCorrelatedEquilibrium.lean` | Reusable game-theoretic foundation in `namespace GameTheory`: $\varepsilon$-coarse and exact coarse correlated equilibria, equilibrium hierarchy, convexity and compactness, empirical `averageStdSimplex`, no-external-regret to $\varepsilon$-CCE theorem, Moulin–Vial two-action CE/CCE equivalence, and three-action separation. |
| `Papers/arxiv_2609_21976/Defs.lean` | Parameters `mormScale` and `mormEta`, scalar potential `scalarPotential` and derivative `scalarPotentialDeriv`, power weights `weightFn` and `weightLogDeriv`, aggregated potential `potential`, and coordinate gradient `gradPotential` (Section 2.2, Lemma 4.1, Appendix B.1–B.2). |
| `Papers/arxiv_2609_21976/Update.lean` | Square-root embedding `sqrtSimplex`, game feedback `actionPayoff`, `centeredUtility`, `externalRegret` and mixed-strategy supremum equality, `normalizePositiveWeights`, `mormResponse`, Remarks 2.1–2.2, and log-sum-exp multiplicative optimism (Section 2.1–2.2). |
| `Papers/arxiv_2609_21976/Trajectories.lean` | Coupled fixed-rate self-play (`selfPlay*`), open-loop (`openLoop*`), causal adaptive safeguarded (`safeguard*`), and coupled safeguarded self-play (`coupledSafeguard*`) recurrences (Section 2, Appendix E.1). |
| `Papers/arxiv_2609_21976/Calculus.lean` | Convexity, $C^1$ regularity, local Lipschitz gradient, derivative mass $\le 3$, weighted Hessian and a.e. line second-derivative bounds (`lem:calculus`), and gradient/strategy multiplicative stability (`lem:multiplicative`, Section 4.1, Appendix B.1–B.2). |
| `Papers/arxiv_2609_21976/Taylor.lean` | Finite-step weighted Taylor bound (`lem:taylor`), single-round optimistic potential change (`lem:one-round`), and cumulative potential telescope bound (`lem:budget`, Section 4.1–4.2, Appendix B.3). |
| `Papers/arxiv_2609_21976/Movement.lean` | Remark 2.3 asymptotic properties, normalization compensation (`lem:compensation`), Lipschitz positive simplex path speed and integral (`lem:normalized-path`), correction and input path bounds (`lem:correction-change`, `lem:input-change`), strategy movement (`lem:movement`), and potential-level RVU inequality (`prop:rvu`, Section 4.3–4.4, Appendix C). |
| `Papers/arxiv_2609_21976/Adversarial.lean` | Safeguarded learning-rate positivity/monotonicity, Remark 2.2 safeguarded support bounds, threshold invariant $\Psi(\eta^{(t)} \vec{U}^{(t)}) \le 4 c$, reciprocal squared rate telescope, and adversarial regret theorem (`thm:adversarial`, Appendix E.1–E.2). |
| `Papers/arxiv_2609_21976/SelfPlay.lean` | Hellinger expectation and product-distribution comparisons (`lem:expectation-comparison`, `lem:product-comparison`), self-play prediction error (`lem:game`), uniform path length (`prop:closure`), individual self-play regret (`thm:self-play`), and empirical CCE convergence (`cor:cce`, Section 2.3, Section 4.5–4.7, Appendix D). |
| `Papers/arxiv_2609_21976/Safeguard.lean` | Safeguard inactivity and trajectory coincidence under self-play (`prop:safeguard-selfplay`), combined main regret guarantees (`thm:main`), and non-degenerate multi-action game benchmarks (Section 2.3, Appendix E.3–E.4). |

See `## Formalization Notes` for formalization notes notes (`None.`).
