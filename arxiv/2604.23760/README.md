# Regret-Optimal Control for Finite-State Systems (`arXiv:2604.23760v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yishay Polatov and Oron Sabag, *Regret-Optimal Control for Finite-State
Systems* (`arXiv:2604.23760v1`, arXiv math.OC, 2026), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yishay
Polatov and Oron Sabag, *Regret-Optimal Control for Finite-State Systems*
(`arXiv:2604.23760v1`), together with the
compiled counterexamples and adjusted formulations proved under standard Lean axioms.

---

### 1. Delayed Benchmark State Dependence in Theorems 1 and 2

#### Compiled Source Location
- Section II-B ((3)),
  Section III ((12)–(13), Definition 2, Theorem 1, (17)–(18); finite-horizon subsection:
  Definition 3, Theorem 2, (22)–(23)), and
  Section V ((26)–(27), (29)).

#### Discrepancy Description
In Section II-B ((3)) and Section II-C ((10), (11)), a causal policy
$\pi_{\mathrm{C}} \in \Pi_{\mathrm{C}} = \Pi_0$
selects action $a_t^{\mathrm{C}} = \mu_t(s_0, w_0^{t-1})$ as a function solely of the initial
state $s_0$ and realized past disturbances $w_0^{t-1}$. In particular, $\pi_{\mathrm{C}}$ does
not observe the benchmark policy's past actions $a_0^{\mathrm{L}}, \dots, a_{t-k-1}^{\mathrm{L}}$.

In Section III ((12) and Definition 3), the
dynamic-programming state at stage $t \ge k$ is defined as
$$x_t = (s_t^{\mathrm{C}}, s_{t-k}^{\mathrm{L}}, w_{t-k}^{t-1}) \in \mathcal{S} \times \mathcal{S} \times \mathcal{W}^k,$$
and the minimizing controllers $a^\star(x_t)$ in Theorem 1 ((18))
and $a_t^\star(x_t)$ in Theorem 2 ((22)) depend on
the delayed benchmark state $s_{t-k}^{\mathrm{L}}$. When the state transition $f(s, a, w)$ depends
on the action $a$, $s_{t-k}^{\mathrm{L}}$ for $t > k$ depends on the benchmark controller's past
actions $a_0^{\mathrm{L}}, \dots, a_{t-k-1}^{\mathrm{L}}$, which are not determined by
$(s_0, w_0^{t-1})$ alone because the benchmark $\pi_{\mathrm{L}} \in \Pi_k$ is quantified inside
the inner supremum of $\mathrm{Reg}_k^\star(s_0)$ and $\mathrm{Reg}_{T,k}^\star(s_0)$.

Consequently, when transitions depend on actions and $T > k + 1$, the dynamic-programming value
$G_0(s_0)$ can be strictly smaller than the minimax regret $\mathrm{Reg}_k^\star(s_0)$ and
$\mathrm{Reg}_{T,k}^\star(s_0)$ over unmodified causal policies $\Pi_{\mathrm{C}}$, and the
minimizing selector $a^\star(x_t)$ cannot in general be implemented within $\Pi_{\mathrm{C}}$
without also tracking the delayed benchmark state $s_{t-k}^{\mathrm{L}}$.

#### Compiled Counterexample (`Papers/arxiv_2604_23760/Counterexamples.lean`)
Consider the two-state, two-action, two-disturbance system
`Papers.arxiv_2604_23760.latchMatchingSystem : DistDrivenSystem Bool Bool Bool` with
- state space $\mathcal{S} = \mathrm{Bool}$, action space $\mathcal{A} = \mathrm{Bool}$,
  disturbance space $\mathcal{W} = \mathrm{Bool}$,
- latching transition $f(s, a, w) = s \wedge a$, and
- disturbance-matching stage reward $r(s, a, w) = \mathbf{1}_{s = w} \in \{0, 1\}$.

All standing assumptions of the paper hold (`Fintype` and `Nonempty` on $\mathcal{S}, \mathcal{A},
\mathcal{W}$, bounded rewards $|r(s,a,w)| \le 1$, and $\gamma = 9/10 \in (0, 1)$). For lookahead
$k = 1$ from initial state $s_0 = \mathrm{true}$:
1. **Infinite horizon ($\gamma = 9/10$, $k = 1$):**
   `latchMatchingSystem_prefixValueZero_lt_optimalRegret` proves
   $$G_0(\mathrm{true}) \le \frac{171}{100} < \frac{2439}{1000} \le \mathrm{Reg}_1^\star(\mathrm{true}),$$
   combining `latchMatchingSystem_prefixValueZero_le` ($G_0(\mathrm{true}) \le 171/100$, witnessed
   by the delayed-benchmark-tracking policy `latchDelayedTracker`) with
   `latchMatchingSystem_optimalRegret_ge` ($\mathrm{Reg}_1^\star(\mathrm{true}) \ge 2439/1000$
   over every policy in `causalPolicies`).
2. **Finite horizon ($T = 7$, $k = 1$):**
   `latchMatchingSystem_finitePrefixZero_lt_finiteOptimalRegret` proves
   $$G_0(\mathrm{true}) \le 2 < 3 \le \mathrm{Reg}_{7,1}^\star(\mathrm{true}),$$
   combining `latchMatchingSystem_finitePrefixZero_le` ($G_0(\mathrm{true}) \le 2$, witnessed by
   `latchFiniteDelayedTracker`) with `latchMatchingSystem_finiteOptimalRegret_ge`
   ($\mathrm{Reg}_{7,1}^\star(\mathrm{true}) \ge 3$ over every policy in `finiteCausalPolicies 7`).

#### Adjusted Formulations Formalized in Lean 4
Both theorems hold verbatim under either of the following exact formulations proved in
`InfiniteHorizon.lean` and `FiniteHorizon.lean`:
1. **Delayed-benchmark-tracking causal policies (`TrackingPolicy k` / `FiniteTrackingPolicy T k`):**
   - `DistDrivenSystem.optimalTrackingRegret_eq_prefixValueZero` and
     `DistDrivenSystem.trackingWorstLookaheadRegret_dpTrackingPolicy_eq` prove
     $\mathrm{Reg}_k^{\mathrm{track}}(s_0) = G_0(s_0)$ and prove that any DP minimizing selector
     `dpTrackingPolicy` achieves $G_0(s_0)$.
   - `DistDrivenSystem.finiteOptimalTrackingRegret_eq_finitePrefixZero` and
     `DistDrivenSystem.finiteTrackingWorstLookaheadRegret_dp_eq` prove
     $\mathrm{Reg}_{T,k}^{\mathrm{track}}(s_0) = G_0(s_0)$ and prove that `finiteDpTrackingPolicy`
     achieves $G_0(s_0)$.
2. **Universal lower bound and exact equality on unmodified causal policies $\Pi_{\mathrm{C}}$:**
   - `DistDrivenSystem.prefixValueZero_le_optimalRegret` and
     `DistDrivenSystem.finitePrefixZero_le_finiteOptimalRegret` prove the universal lower bounds
     $G_0(s_0) \le \mathrm{Reg}_k^\star(s_0)$ and $G_0(s_0) \le \mathrm{Reg}_{T,k}^\star(s_0)$ on
     unmodified causal policies.
   - `DistDrivenSystem.optimalRegret_eq_prefixValueZero_of_actionIndependentStep` and
     `DistDrivenSystem.finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep` prove exact
     equality $\mathrm{Reg}_k^\star(s_0) = G_0(s_0)$ and
     $\mathrm{Reg}_{T,k}^\star(s_0) = G_0(s_0)$ over unmodified causal policies whenever
     $f(s, a, w) = f(s, a', w)$ is independent of $a$ (e.g., disturbance-driven exogenous Markov
     processes where actions affect only rewards).
   - `DistDrivenSystem.finiteOptimalRegret_eq_finitePrefixZero_of_le_succ` proves exact equality
     $\mathrm{Reg}_{T,k}^\star(s_0) = G_0(s_0)$ over unmodified causal policies for every
     finite-state system whenever $T \le k + 1$ (since stage $t > k$ never occurs).

## Source & Attribution

- **Title**: *Regret-Optimal Control for Finite-State Systems*
- **Author(s)**: Yishay Polatov, Oron Sabag
- **Copyright**: Copyright © 2026 Yishay Polatov, Oron Sabag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23760 (`arXiv:2604.23760v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

- **Formalized scope**: Every mathematical definition, dynamic-programming operator, contraction
  and value-iteration theorem, continuation-value equivalence, infinite- and finite-horizon
  regret-optimality characterization, and analytical model specification from Sections II–V of
  `arXiv:2604.23760v1` is formalized and proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
  custom axioms.
- **Statement refinement (`## Formalization Notes`)**: In Theorems 1 and 2,
  the dynamic-programming value $G_0(s_0)$ equals the optimal regret over
  delayed-benchmark-tracking causal policies (`TrackingPolicy` / `FiniteTrackingPolicy`), provides a
  universal lower bound on unmodified causal regret $\mathrm{Reg}_k^\star(s_0)$ and
  $\mathrm{Reg}_{T,k}^\star(s_0)$, and equals unmodified causal regret whenever transitions are
  action-independent or $T \le k + 1$. When transitions depend on actions and $T > k + 1$,
  $G_0(s_0)$ can be strictly smaller than unmodified causal regret, as witnessed by the concrete
  two-state latching counterexample `latchMatchingSystem` in `Counterexamples.lean`.
- **Empirical simulation plots**: Figures 1–4 in Section IV display
  empirical simulation trajectories for Poisson demand rates $\lambda \in \{4, 7, 8, 11, 16, 19\}$;
  the underlying lost-sales inventory dynamics, Zipkin (2008) cost parameters, and two-state Hidden
  Markov Model regime transition matrix are formalized in `Inventory.lean`, whereas the empirical
  plot curves themselves are outside the mathematical theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_23760.lean` | Root umbrella exporting all five formalization modules. |
| `Papers/arxiv_2604_23760/Defs.lean` | Disturbance-driven systems (`DistDrivenSystem`), infinite- and finite-horizon policy classes (`Policy`, `lookaheadPolicies`, `causalPolicies`, `FinitePolicy`, `finiteLookaheadPolicies`, `finiteCausalPolicies`), worst-case pathwise regret (`pathRegret`, `worstLookaheadRegret`, `optimalRegret`, `finiteOptimalRegret`), delayed-benchmark-tracking policy classes (`TrackingPolicy`, `FiniteTrackingPolicy`), tracking state space $\mathcal{X} = \mathcal{S} \times \mathcal{S} \times \mathcal{W}^k$, aligned stage regret $\rho$, and pathwise return-difference decompositions. |
| `Papers/arxiv_2604_23760/InfiniteHorizon.lean` | Regret–Bellman operator $\mathcal{T}$ (`regretBellmanOp`), $\gamma$-contraction (`contractingWith_regretBellmanOp`), unique fixed point $J_k^\star$ (`regretBellmanFixedPoint`), geometric value-iteration convergence (`tendsto_iterate_regretBellmanOp`), prefix DP $G_t$ (`prefixValue`), continuation game equivalence $\mathcal{C}(x) = J_k^\star(x)$ (`continuationValue_eq_regretBellmanFixedPoint`), and Theorem 1 characterizations. |
| `Papers/arxiv_2604_23760/FiniteHorizon.lean` | Benchmark tail value $\Psi_k$ (`tailValue`), backward regret DP $J_t$ (`finiteRegretValue`), prefix DP $G_h$ (`finitePrefixDP`), and Theorem 2 characterizations. |
| `Papers/arxiv_2604_23760/Inventory.lean` | Lost-sales inventory management system (`inventorySystem`), Zipkin (2008) parameter instantiation ($h = 1$, $p = 9$, $\gamma = 0.995$), and two-state HMM demand-regime transition matrix (`hmmRegimeTransition`). |
| `Papers/arxiv_2604_23760/Counterexamples.lean` | Two-state latching counterexample (`latchMatchingSystem`) proving strict separation $G_0(\mathrm{true}) < \mathrm{Reg}_1^\star(\mathrm{true})$ and $G_0(\mathrm{true}) < \mathrm{Reg}_{7,1}^\star(\mathrm{true})$ over unmodified causal policies. |

## Source-to-Lean Correspondence

| Compiled Source Item | Lean Declaration (`namespace Papers.arxiv_2604_23760`) |
|:--- |:--- |
| Section II-B ((2)–(7)) | `DistDrivenSystem`, `DistDrivenSystem.rawStateTraj`, `DistDrivenSystem.rewardBound`, `DistDrivenSystem.rawDiscountedReturn`, `DistDrivenSystem.rawFiniteReturn`, `Policy`, `FinitePolicy` |
| Section II-C ((8)–(11)) | `IsLookaheadPolicy`, `lookaheadPolicies`, `causalPolicies`, `lookaheadPolicies_mono`, `DistDrivenSystem.pathRegret`, `DistDrivenSystem.worstLookaheadRegret`, `DistDrivenSystem.worstLookaheadRegret_nonneg`, `DistDrivenSystem.optimalRegret`, `DistDrivenSystem.finiteOptimalRegret` |
| Section III ((12)–(14)) | `TrackingState`, `headDisturbance`, `shiftBuffer`, `DistDrivenSystem.trackingStep`, `DistDrivenSystem.alignedRegret` |
| Section III, Definition 1 ((15)) | `DistDrivenSystem.bellmanStageCost`, `DistDrivenSystem.regretBellmanOp`, `DistDrivenSystem.contractingWith_regretBellmanOp`, `DistDrivenSystem.regretBellmanFixedPoint`, `DistDrivenSystem.tendsto_iterate_regretBellmanOp` |
| Section III, Definition 2 ((16)) | `DistDrivenSystem.prefixStageCost`, `DistDrivenSystem.prefixValue`, `DistDrivenSystem.prefixValueZero` |
| Section III, Theorem 1 ((17)–(18)) | `DistDrivenSystem.dpTrackingPolicy`, `DistDrivenSystem.continuationValue_eq_regretBellmanFixedPoint`, `DistDrivenSystem.optimalTrackingRegret_eq_prefixValueZero`, `DistDrivenSystem.trackingWorstLookaheadRegret_dpTrackingPolicy_eq`, `DistDrivenSystem.prefixValueZero_le_optimalRegret`, `DistDrivenSystem.optimalRegret_eq_prefixValueZero_of_actionIndependentStep`, `DistDrivenSystem.optimalRegret_indep_lookahead` |
| Section III, Definition 3 ((19)–(21)) | `DistDrivenSystem.tailValue`, `DistDrivenSystem.tailValue_succ`, `DistDrivenSystem.tailValue_eq_sSup_lookahead`, `DistDrivenSystem.finiteRegretDP`, `DistDrivenSystem.finiteRegretValue`, `DistDrivenSystem.finitePrefixDP`, `DistDrivenSystem.finitePrefixZero` |
| Section III, Theorem 2 ((22)–(23)) | `DistDrivenSystem.finiteDpTrackingPolicy`, `DistDrivenSystem.finiteOptimalTrackingRegret_eq_finitePrefixZero`, `DistDrivenSystem.finiteTrackingWorstLookaheadRegret_dp_eq`, `DistDrivenSystem.finitePrefixZero_le_finiteOptimalRegret`, `DistDrivenSystem.finiteOptimalRegret_eq_finitePrefixZero_of_le_succ`, `DistDrivenSystem.finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep`, `DistDrivenSystem.finiteOptimalRegret_indep_lookahead` |
| Section IV (Numerical Example) | `inventorySystem`, `zipkinInventorySystem`, `zipkinInventorySystem_contractingWith`, `zipkinInventorySystem_tendsto_valueIteration`, `zipkinInventorySystem_optimalTrackingRegret_eq`, `zipkinInventorySystem_finiteOptimalTrackingRegret_eq`, `hmmRegimeTransition`, `hmmRegimeTransition_stationary_uniform` |
| Section V ((25), (28)) | `DistDrivenSystem.rawDiscountedReturn_sub_eq_prefix_add_aligned`, `DistDrivenSystem.rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix` |
