# Stability in Stochastic Hypergraph Matching I: Necessary and Sufficient Criteria

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Doan Dai Nguyen and Ana Bušić, *Stability in stochastic hypergraph matching I: necessary and sufficient criteria* (`arXiv:2607.23778`).

## Source & Attribution

- **Title**: *Stability in stochastic hypergraph matching I: necessary and sufficient criteria*
- **Author(s)**: Doan Dai Nguyen, Ana Bušić
- **Copyright**: Copyright © 2026 Doan Dai Nguyen, Ana Bušić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23778 (`arXiv:2607.23778`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper characterizes stabilizability of stochastic hypergraph matching models `(G, μ)` on a finite hypergraph `G = (V, E)` with strictly positive arrival probabilities `μ` (`∑ v, μ_v = 1`), both within the class of online assignment policies and across all admissible history-dependent matching policies. It establishes the pairwise equivalence of three stability criteria:

1. **Online assignment criterion (1)**: for every support `U` of incidence pairs `(v, e)` (missing at least one vertex of every hyperedge `e`), there exists an assignment rate `ν` with `ν_{v, e} < ν_e / |e|` for all `(v, e) ∈ U`.
2. **General-policy criterion (2)**: for every support `U`, there exist an assignment rate `ν`, a reassignment rate `γ` adapted to `U`, and `α ∈ [0, 1]` such that `α ν_{v, e} + (1 - α) Γ_{v, e} < (α ν_e + (1 - α) Γ_e) / |e|` for all `(v, e) ∈ U`.
3. **Incidence-matrix criterion (3)**: the vertex–hyperedge incidence matrix `A` is surjective and `A λ = μ` has a strictly positive solution `λ ∈ ℝ_{> 0}^E`.

In particular, online assignment policies achieve the maximum stability region, deterministic arrival-rate agnostic `L_+`-MaxWeight achieves the maximum stability region whenever every hyperedge has size at least `2` (see `## Formalization Notes` below), and in the graph case all three criteria coincide with the classical `NCOND` criterion `μ(I) < μ(N(I))` for nonempty independent sets `I`.

## Module Structure

- `Papers/arxiv_2607_23778/Defs.lean`: hypergraph matching models (`MatchingModel`, bridged to Mathlib's `Hypergraph` and TauCeti's `SimpleGraph.toUniformHypergraph`), buffer states, admissible matchings, clearing times, conditional-expectation stability (`E[τ_T | ℋ_T] < ∞` a.s.), general and online assignment policies, reduced states, `L_+`, assignment/reassignment rates, and conditions `OnlCond`, `GenCond`, `LiteralGenCond`, `IncCond`, and `NCond`.
- `Papers/arxiv_2607_23778/Foster.lean`: Foster–Lyapunov positive-recurrence criterion, finite expected hitting-time bounds, and cycle-occupation moment bounds for discrete-state Markov chains over `TauCeti.Probability`.
- `Papers/arxiv_2607_23778/OnlineNecessity.lean`: auxiliary process `Y`, separating Lyapunov functional `L_-`, Hahn–Banach separation of assignment-rate polytopes, and Lemma 3.1.
- `Papers/arxiv_2607_23778/OnlineAssignment.lean`: `L_+` drift analysis, stationary randomized online assignment kernel `onlineRandKernel`, greedy dedicated-buffer replay, and Lemma 3.2.
- `Papers/arxiv_2607_23778/MaxWeight.lean`: deterministic arrival-rate agnostic `L_+`-MaxWeight policy, lexicographic deficit-induction reachability under `∀ e, 2 ≤ |e|`, and Theorem 3.1.
- `Papers/arxiv_2607_23778/GeneralNecessity.lean`: online-to-general embedding, dual separating vectors for `¬IncCond`, `isStabilizable_implies_inccond`, Lemma 5.2 (`IncCond → OnlCond`), `OnlCond → GenCond`, and Lemma 4.1.
- `Papers/arxiv_2607_23778/Reassignment.lean`: reassignment transitions, exact one-step vertex-count conservation, reassignment `L_+` drift bounds, and openness of `GenCond` (`genCond_open`).
- `Papers/arxiv_2607_23778/GeneralPolicies.lean`: Foster positive-recurrence flow conservation (`exists_nonneg_conservation_of_gencond`), Lemma 5.1 (`GenCond → IncCond`), Theorem 5.1, Lemma 4.2, and Theorem 4.1.
- `Papers/arxiv_2607_23778/GraphCriteria.lean`: Lemma 6.1 (`OnlCond ↔ NCond`), Proposition 5.1, non-degenerate witnesses on `K_3` and `K_4^{(3)}`, and compiling counterexamples for the two repaired source discrepancies.

## Main Results

All declarations live in `namespace Papers.arxiv_2607_23778`.

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 2.1–2.2 (`main.tex:129-212`), Definitions 2.1–2.3 (`main.tex:154-203`) | `MatchingModel`, `BufferState`, `IsTypeMatching`, `IsAdmissibleMatching`, `AdmissibleStep`, `clearingTime`, `GeneralPolicyRun`, `GeneralPolicy`, `IsStabilizable`, `IsSizeBased`, `IsMarkovian`, `IsStationary` | Bridged to `Hypergraph`, `SimpleGraph.toUniformHypergraph`, and `Matrix.mulVecLin`; `IsStabilizing` uses `E[τ_T | ℋ_T] < ∞` a.s. |
| Section 3.1 (`main.tex:218-248`), Definitions 3.1–3.2 (`main.tex:222-236`) | `AssignedBuffer`, `AdmissibleAssignedStep`, `IsAssignmentRate`, `OnlineAssignmentRun`, `OnlineAssignmentPolicy`, `IsOnlineStabilizable` | Dedicated `(v, e)` multiset buffers and admissible transitions. |
| Definition 3.3 (`main.tex:265-268`), Condition (1) (`main.tex:279-286`) | `IsSupport`, `OnlCond`, `ReducedState` | Supports missing at least one vertex of every hyperedge. |
| Lemma 3.1 (`main.tex:292-375`) | `lemma_necessity_online_assignment` | `IsOnlineStabilizable M → OnlCond M` via `auxY`, `lyapunovMinus`, and separation. |
| Lemma 3.2 (`main.tex:402-470`) | `lemma_sufficiency_online_assignment` | `OnlCond M → (onlineRandKernel M hOnl).IsPositiveRecurrent 0 ∧ IsOnlineStabilizable M`. |
| Remark 3.2 & Theorem 3.1 (`main.tex:472-480`) | `lplusMaxWeightKernel`, `lplusMaxWeight_isPositiveRecurrent_and_stabilizes`, `theorem_necessity_and_sufficiency_of_onlcond` | `IsOnlineStabilizable M ↔ OnlCond M`; `L_+`-MaxWeight positive recurrence under `∀ e, 2 ≤ M.edgeCard e` (see Formalization Notes). |
| Definition 4.1 (`main.tex:494-503`), Remark 4.1 (`main.tex:512-514`), Condition (2) (`main.tex:541-548`) | `ReassignTriple`, `IsLiteralReassignmentRate`, `LiteralGenCond`, `IsReassignmentRate`, `netReassignment`, `edgeNetReassignment`, `GenCond` | Repaired global sub-probability normalization matching `main.tex:508` (see Formalization Notes). |
| Lemma 4.1 (`main.tex:552-586`) | `auxY_reassign_diff`, `lemma_necessity_general_policies` | `IsStabilizable M → GenCond M`. |
| Lemma 4.2 (`main.tex:592-595`) | `lemma_sufficiency_general_policies` | `GenCond M → IsStabilizable M`. |
| Theorem 4.1 (`main.tex:598-605`) | `theorem_necessity_and_sufficiency_of_gencond` | `IsStabilizable M ↔ GenCond M`, `IsStabilizable M ↔ IsOnlineStabilizable M`, and `L_+`-MaxWeight positive recurrence under `∀ e, 2 ≤ M.edgeCard e`. |
| Proposition 5.1 (`main.tex:628-630`) | `proposition_graph_stabilizable_iff_inccond` | For `ofSimpleGraph G μ`, `IsStabilizable ↔ IncCond` and `IsStabilizable ↔ NCond`. |
| Condition (3) (`main.tex:633-637`), Lemma 5.1 (`main.tex:641-691`) | `IncCond`, `genCond_open`, `exists_nonneg_conservation_of_gencond`, `lemma_gencond_implies_inccond` | `GenCond M → IncCond M` via openness and Foster cycle-occupation conservation. |
| Lemma 5.2 (`main.tex:695-735`) | `lemma_inccond_implies_onlcond` | `IncCond M → OnlCond M`. |
| Theorem 5.1 (`main.tex:738-741`) | `theorem_equivalence_onlcond_gencond_inccond` | Pairwise equivalence of `OnlCond M`, `GenCond M`, and `IncCond M`. |
| Lemma 6.1 (`main.tex:754-800`) | `NCond`, `onlcond_implies_ncond`, `ncond_implies_inccond`, `lemma_ncond_iff_onlcond` | `OnlCond (ofSimpleGraph G μ) ↔ NCond G μ`. |
| Non-degenerate intended-domain witnesses | `k3Model_witness`, `k4ThreeUniformModel_witness` | Jointly inhabit all hypotheses and conclusions on the triangle graph `K_3` and the complete `3`-uniform hypergraph `K_4^{(3)}`. |

## Upstream Libraries Reused

- **Mathlib**: `Hypergraph`, `SimpleGraph` (`SimpleGraph.IsIndepSet`), `Matrix.mulVec` / `Matrix.mulVecLin`, `geometric_hahn_banach_open_point`, `MeasureTheory` Lebesgue/Bochner integration, `condLExp`, and dominated convergence (`tendsto_integral_of_dominated_convergence`), `ProbabilityTheory.Kernel`, `PMF`, `Finset.orderIsoOfFin`, `Multiset`.
- **TauCeti**: `TauCeti.UniformHypergraph` (`SimpleGraph.toUniformHypergraph`), `TauCeti.Probability.MarkovChain.{Invariant,MarkovProperty,Recurrence}` (`Kernel.IsPositiveRecurrent`, `Kernel.IsRecurrent`, `Kernel.IsTransient`, `Kernel.cycleOccupation`, `Kernel.Reaches`, `Kernel.IsClosedSet`, `markovChainLaw`), `TauCeti.Probability.Process.PathLaw.ProcessShift`.
- **CslibFrontier**: `CslibFrontier.Probability.PMF.ToMeasure` (`PMF.lintegral_toMeasure`).

## Formalization Notes

1. **Reassignment-rate normalization in Definition 4.1 (`main.tex:494-503`), Condition (2) (`main.tex:541-548`), and Remark 4.1 (`main.tex:512-514`) (`arXiv:2607.23778`)**:
   - In Definition 4.1 (`main.tex:500`), a reassignment rate `γ` adapted to a support `U` is required to satisfy both `γ_{v, e, e'} = 0` for `(v, e) ∉ U` (`main.tex:499`) and the per-vertex normalization `∑_{e ∋ v} ∑_{e' ∋ v} γ_{v, e, e'} = 1` for every vertex `v ∈ V` (`main.tex:500`). Whenever some vertex `v` does not appear in `U` — in particular at the empty support `U = ∅` — every summand vanishes while `V` is nonempty, so no such `γ` exists and the literal formulation `LiteralGenCond M` fails for every `MatchingModel V`. This is witnessed under standard Lean axioms by `Papers.arxiv_2607_23778.counterexample_literal_reassignment_rate_empty`, `Papers.arxiv_2607_23778.counterexample_literal_gencond`, and the concrete stabilizable graph witness `Papers.arxiv_2607_23778.k3Model_stabilizable_not_literal_gencond`.
   - Matching the transition interpretation immediately following Definition 4.1 (`main.tex:508`: *"with probability `γ_{v, e, e'}`, we reassign one class-`v` item from `e` to `e'`"*), the formalization adopts global sub-probability normalization `∑_{v, e, e'} γ_{v, e, e'} ≤ 1` in `Papers.arxiv_2607_23778.IsReassignmentRate` and `Papers.arxiv_2607_23778.GenCond`. Under this formulation, Theorems 4.1 and 5.1 (`theorem_necessity_and_sufficiency_of_gencond` and `theorem_equivalence_onlcond_gencond_inccond`) hold unconditionally.
   - Similarly, Remark 4.1 (`main.tex:512-514`) refers to online assignment policies as the special case `α = 0`, whereas `main.tex:507-508` and Condition (2) at `main.tex:545` assign weight `α` to `ν` and `1 - α` to `Γ`; accordingly, online assignment corresponds to `α = 1` (used in `Papers.arxiv_2607_23778.onlcond_implies_gencond`).

2. **`L_+`-MaxWeight recurrence when singleton hyperedges (`|e| = 1`) are present (`main.tex:133, 472-480, 592-605`) (`arXiv:2607.23778`)**:
   - Section 2.1 (`main.tex:133`) permits arbitrary nonempty hyperedges (`|e| ≥ 1`). While the randomized stationary online assignment policy (`Papers.arxiv_2607_23778.onlineRandKernel` in `lemma_sufficiency_online_assignment`) is positive recurrent at `0` and stabilizes every model satisfying Condition (1) for all `|e| ≥ 1`, deterministic `L_+`-MaxWeight can fail to reach `0` when singleton hyperedges (`|e| = 1`) coexist with larger hyperedges: every singleton assignment leaves `L_+` unchanged (`ΔL_+ = 0`), which can prevent arrivals from draining an accumulating non-singleton edge.
   - This is witnessed under standard Lean axioms by `Papers.arxiv_2607_23778.counterexample_lplusMaxWeight_singleton_edge` on `Papers.arxiv_2607_23778.singletonCounterexampleModel` (`V = Fin 4`, `E = {{1}, {2}, {3}, {0, 1, 2, 3}}`, `μ = (1/10, 3/10, 3/10, 3/10)`): the model satisfies `IncCond`, `OnlCond`, `IsOnlineStabilizable`, and `IsStabilizable`, yet its `L_+`-MaxWeight Markov chain has a closed invariant trapping set `I` excluding `0` entered on step `1` with probability `1/10`, so `0` is transient (`IsTransient 0`) and not positive recurrent (`¬IsPositiveRecurrent 0`).
   - Imposing the sharp non-singleton hyperedge condition `∀ e : M.Edge, 2 ≤ M.edgeCard e` recovers reachability of `0` from every reduced state (`lplusMaxWeightKernel_reaches_zero`), positive recurrence at `0`, and maximum stability region for `L_+`-MaxWeight in `lplusMaxWeight_isPositiveRecurrent_and_stabilizes`, `theorem_necessity_and_sufficiency_of_onlcond`, and `theorem_necessity_and_sufficiency_of_gencond`.
