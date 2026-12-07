# Rewrite System Showdown: Stochastic Search vs. EqSat (`arXiv:2605.19005`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, algorithms, soundness analyses, and
complexity separation results from *Rewrite System Showdown: Stochastic Search vs. EqSat*
(`arXiv:2605.19005`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Rewrite System Showdown: Stochastic Search vs. EqSat*
- **Author(s)**: Qiantan Hong, Rupanshu Soi, Yihong Zhang, Alex Aiken
- **Copyright**: Copyright © 2026 Qiantan Hong, Rupanshu Soi, Yihong Zhang, Alex Aiken (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2605.19005 (`arXiv:2605.19005`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This paper is an empirical and analytical comparison of equality saturation (EqSat) and MCMC-based
stochastic search across five rewriting benchmarks. Experimental benchmark measurements (wall-clock
timings, thread-scaling curves, and dataset pass rates in Figures 1–5 and Tables 1–2) are empirical
observations and are outside the scope of deductive proof. This formalization captures all
mathematical definitions, Algorithm 1 (`alg:stochastic-search`), partial-semantics soundness proofs,
dynamic programming and e-graph compression analyses, benchmark identities/cost functions, and the
Section 3.4 exponential separation between EqSat and stochastic search under standard Lean axioms.

## Modules

- `Papers.arxiv_2605_19005` (`Papers/arxiv_2605_19005.lean`): top-level re-export module.
- `Papers.arxiv_2605_19005.Defs`: directed rewrite refinement (`Refines`) vs. symmetric
  equivalence (`RewriteEquiv`), Boltzmann proposal kernel (`boltzmannPMF`, `boltzmannChain`), and
  Algorithm 1 state machine (`SearchConfig`, `ThreadState`, `ThreadStep`, `ThreadTrace`,
  `tempSchedule`, `parallelBest`).
- `Papers.arxiv_2605_19005.StochasticSearch`: properties of the Boltzmann transition kernel
  (cost-shift invariance, exploration uniformity at `β = 0`, flat-cost uniformity for all `β`,
  exploitation monotonicity for `β > 0`, exact detailed balance and stationarity on symmetric
  proposal graphs) and Algorithm 1 soundness, monotonicity, and `(C t₀ + 1) * nHard` hard-restart
  termination bound.
- `Papers.arxiv_2605_19005.MatrixChain`: matrix chain multiplication cost on `BinaryTree Unit`,
  the `2 × 3`, `3 × 4`, `4 × 5` concrete example, global optimality of the `O(N^3)` DP recurrence,
  associahedron connectivity under associativity rewrites, Catalan exponential search-space lower
  bound, and exact `O(n^3)` saturated e-graph compression (`Nat.choose (n + 1) 2` e-classes and
  `n + Nat.choose (n + 1) 3` total e-nodes).
- `Papers.arxiv_2605_19005.SoundnessAndBenchmarks`: Section 3.2 trigonometric identity and
  partial-semantics domain analysis of `recip`, `cancel`, and `x / x ⇒ 1` (proving forward
  refinement soundness for stochastic search vs. the `1 = 0` EqSat unsoundness derivation),
  Section 3.3 indefinite integration identities and quadratic cost theorem, and the Section 3.5
  Halide inequality.
- `Papers.arxiv_2605_19005.HypercubeHitting`: discrete maximum principle / harmonic uniqueness
  and exact closed-form `Θ(2^N)` antipodal expected hitting time on `SimpleGraph.hypercubeGraph N`.
- `Papers.arxiv_2605_19005.SzalinskiSeparation`: operational e-graph 2-iteration proof vs.
  exact Boltzmann Markov chain hitting time `H(N, 0) + 1 + N * exp(-(β / 2)) * 2 ^ N` for the
  Section 3.4 three-rule Szalinski abstract rewrite system.

## Main Results

| Source location (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2605_19005.*`) | Summary |
| :--- | :--- | :--- |
| §1, §4 (`main.tex:104-107, 606`) | `refines_imp_rewriteEquiv`, `refines_strict_subrelation_rewriteEquiv` | Directed rewrite refinement implies equivalence and is strictly contained in it |
| §2 (`main.tex:198-199`, Alg. 1 `L224-230`) | `boltzmannPMF_apply_eq_exp_div`, `boltzmannPMF_zero_eq_uniformOfFinset`, `boltzmannPMF_lt_of_cost_lt`, `boltzmannPMF_eq_uniformOfFinset_of_const_cost` | Shift cancellation, `β = 0` exploration uniformity, `β > 0` cost preference, flat-cost uniformity |
| §2 (`main.tex:196-200`) | `boltzmannChain_isReversible`, `boltzmannChain_isStationary`, `boltzmannStationaryPMF_zero` | Exact detailed balance and stationarity on symmetric proposal graphs (`Cslib.Probability.MarkovChain`) |
| Algorithm 1 (`main.tex:217-241`) | `tempSchedule_periodic`, `threadTrace_invariants`, `threadTrace_best_le_visited`, `parallelBest_sound_of_traces`, `threadTrace_length_le_of_natCost` | Cyclic schedule, reachability/monotonicity invariants, parallel aggregation, and `(C t₀ + 1) * nHard` termination |
| §3.1 (`main.tex:274-278`) | `matmul_example_left_cost`, `matmul_example_right_cost`, `matmul_example_left_lt_right` | `(AB)C` costs 64, `A(BC)` costs 90, so `(AB)C` is faster (see Formalization Notes) |
| §3.1 (`main.tex:283`) | `dpCost_le_chainCost`, `exists_chainCost_eq_dpCost`, `dpCost_is_global_optimum` | Exact global optimality of matrix-chain dynamic programming |
| §3.1 (`main.tex:279, 331-333`, §4 `L593`) | `assocStep_connected`, `card_parenthesizations_eq_catalan`, `catalan_exp_lower_bound`, `card_matmulEClasses`, `card_matmulSplitENodes`, `six_mul_card_matmulSplitENodes`, `matmul_egraph_represents_all_trees` | Associahedron connectivity, exponential Catalan space `C_{n-1}`, and exact `O(n^3)` saturated e-graph compression |
| §3.2 (`main.tex:345`) | `trig_identity_example` | `sin^4 x - cos^4 x + 1 = 2 sin^2 x` |
| §3.2 (`main.tex:355, 362-366`) | `dom_recipRHS_ssubset_dom_recipLHS`, `recip_syntactic_guard_unsound` | `dom(RHS recip) ⊂ dom(LHS recip)` and syntactic-guard unsoundness at `b = x - x` |
| §3.2, §4 (`main.tex:356, 367-375, 606-607`) | `mem_dom_cancelLHS_iff`, `dom_cancelLHS_ssubset_dom_cancelRHS`, `cancel_forward_sound`, `cancelRules_not_refines_one_zero`, `cancelRules_eqsat_derives_one_eq_zero`, `divSelfRules_not_refines_one_zero`, `divSelfRules_eqsat_derives_one_eq_zero` | `cancel` and `x / x ⇒ 1` are forward refinement-sound in stochastic search yet derive `1 = 0` in EqSat |
| §3.3 (`main.tex:409, 413-417, 447-449`) | `integ_example_x_cos`, `integ_example_usub`, `eqSatIntegCost_linearity`, `stochIntegCost_linearity_lt` | Integration identities, `+100` EqSat linearity penalty, and strict decrease under quadratic stochastic cost |
| §3.4 (`main.tex:532-539`) | `szEqsat_iter0`, `szEqsat_not_solved_in_one_iteration`, `szEqsat_solves_in_two_iterations`, `hittingTime_hypercube_exact`, `hypercubeHittingFormula_lower`, `hypercubeHittingFormula_upper`, `szalinski_survival_allB_eq_hypercube`, `szalinski_hittingTime_goal_eq`, `szalinski_exponential_lower_bounds`, `szalinski_eqsat_vs_stochastic_separation` | EqSat solves Szalinski ARS in 2 iterations vs. exact `Θ(2^N)` hypercube hitting time and `≥ 2^N + 1` Boltzmann chain hitting time for all `β : ℝ` |
| §3.5 (`main.tex:579`) | `halide_ineq_int`, `halide_ineq_real` | `max i 2 < max (i + 3) 3` |

## Upstream Libraries Reused

- `Mathlib.Combinatorics.Enumerative.Catalan.Tree` (`BinaryTree`, `BinaryTree.treesOfNumNodesEq`,
  `BinaryTree.treesOfNumNodesEq_card_eq_catalan`)
- `Cslib.Foundations.Relation.RelatesInSteps` (`Relation.RelatesInSteps`,
  `Relation.RelatesWithinSteps`)
- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFinset`)
- `CslibFrontier.Probability.MarkovChain.{Basic,HittingTime,RandomWalk}` (`MarkovChain`,
  `IsReversible`, `IsStationary`, `survival`, `hittingTime`, `randomWalk`, `hittingTime_le_add`,
  `hittingTime_ne_top`)
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`SimpleGraph.hypercubeGraph`,
  `connected_hypercubeGraph`, `degree_hypercubeGraph`, `hammingGraphCongr`)

## Formalization Notes

1. **Matrix chain 3-matrix association (`main.tex:274-278`, `arXiv:2605.19005`)**: For matrices
   `A (2 × 3)`, `B (3 × 4)`, and `C (4 × 5)`, the paper computes the scalar multiplication counts
   of `(AB)C` and `A(BC)` as `64` and `90` respectively, and then states "making `A(BC)` a much
   faster implementation". Since `2·3·4 + 2·4·5 = 64 < 90 = 3·4·5 + 2·3·5`, `(AB)C` is the faster
   association. Verified by `matmul_example_left_cost`, `matmul_example_right_cost`, and
   `matmul_example_left_lt_right`.
2. **Domain of `LHS(cancel)` (`main.tex:361`, `arXiv:2605.19005`)**: For `(a * b) / (c * b)`,
   `main.tex:361` writes `dom(LHS(cancel)) = {(a, b, c) | a, c ∈ T, b ∈ T \ {0}}`. Under partial
   division semantics, `c * b ≠ 0` requires both `b ≠ 0` and `c ≠ 0` (witnessed at `a = 1, b = 1,
   c = 0` by `cancelLHS_undef_when_c_zero` and characterized by `mem_dom_cancelLHS_iff`). The
   strict inclusion `dom(LHS(cancel)) ⊂ dom(RHS(cancel))` (`main.tex:368`) holds unchanged
   (`dom_cancelLHS_ssubset_dom_cancelRHS`).
3. **Arity bounds in the Szalinski separation (`main.tex:532-539`, `arXiv:2605.19005`)**: The
   source considers large arity `N`. Formally, `0 < N` is required for the 1-iteration EqSat
   non-solution lower bound (`szEqsat_not_solved_in_one_iteration`, since a nullary symbol `f()`
   matches at iteration 1), and `2 ≤ N` gives the clean lower bound `2 ^ N ≤ H(N, 0)` (at `N = 1`,
   `H(1, 0) = 1 = 2^1 - 1`).
