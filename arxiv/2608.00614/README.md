# Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with Idle-Time Balancing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, Algorithm 1, Propositions 1–3, the span-based idle-time threshold and range CNF encoding, size bounds, and MaxSAT/SAT optimization equivalences from `arXiv:2608.00614`.

## Source & Attribution

- **Title**: *Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with Idle-Time Balancing*
- **Author(s)**: Long Duc Nguyen, Tuyen Van Kieu, Khanh Van To
- **Copyright**: Copyright © 2026 Long Duc Nguyen, Tuyen Van Kieu, Khanh Van To (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00614 (`arXiv:2608.00614`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2608_00614.lean`](Papers/arxiv_2608_00614/): root export module for the formalization.
- [`Defs.lean`](Papers/arxiv_2608_00614/Defs.lean): B2B scheduling instances (`B2BInstance`), feasibility (`eq:participant`, `eq:capacity`, `eq:precedence`), interchangeable location extension, implied busy-participant parity, span endpoints `F_p(S)` and `L_p(S)`, internal idle slots `I_p(S)` (`eq:internal-idle`), idle-time range `Δ_I(S)` (`eq:idle-range`), aggregate idle `I_Σ(S)`, directed walk / longest-path transitive closure `R_{E*}`, and **Proposition 2** (`prop:closure-equivalence`).
- [`DomainFiltering.lean`](Papers/arxiv_2608_00614/DomainFiltering.lean): Algorithm 1 (`alg:domains`) via well-founded fixpoint iteration, `N₀` iteration bound, **Proposition 1** (`prop:domain-preservation`), `Full` vs. `Reduced` feasible-schedule equivalence, and Section 6.2 `Filter-E` vs. `Filter-E*` fixpoint equality and pass-count dominance.
- [`PrecedenceEncoding.lean`](Papers/arxiv_2608_00614/PrecedenceEncoding.lean): Tseitin CNF builders (`iffOrCNF`, `iffAndCNF`), Sinz's sequential counter (`seqCounterCNF`), core feasibility CNF (`eq:core-cnf`) built on `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.CNF.ExactlyOne`, `Pairwise` (`eq:pairwise-precedence`) and `SparseSuffix` (`eq:sparse-suffix`, `eq:suffix-link`) precedence CNF encodings, **Proposition 3** (`prop:suffix-equivalence`), and variable/clause size bounds.
- [`IdleTimeEncoding.lean`](Papers/arxiv_2608_00614/IdleTimeEncoding.lean): active participant domains `A_p`, valid idle upper bounds `U_p` and `U`, span-and-range idle-time CNF (`eq:span-threshold`, `eq:range-sum`), and auxiliary variable and clause count bounds.
- [`Optimization.lean`](Papers/arxiv_2608_00614/Optimization.lean): complete hard CNF `F`, MaxSAT soft-clause exactness (`UWrMaxSAT`), end-to-end reduced MaxSAT equivalence, and bounded-SAT binary-search exactness, monotonicity, and zero-range optimality.
- [`Witnesses.lean`](Papers/arxiv_2608_00614/Witnesses.lean): non-degenerate intended-domain instances, verification of the paper's inline idle-time examples and Figure 1(a)–(b), and a joint witness instantiating all main theorems simultaneously.

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2608_00614`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §3 Problem definition, `eq:participant`–`eq:precedence` (`main.tex:76–85`) | `B2BInstance`, `B2BInstance.IsFeasibleOn`, `B2BInstance.IsFeasible` |
| §3 Location assignment extension (`main.tex:87`) | `B2BInstance.capacity_iff_extendableToLocations` |
| §3 Span endpoints & `eq:internal-idle` (`main.tex:87–100`) | `B2BInstance.firstSlot`, `B2BInstance.lastSlot`, `B2BInstance.internalIdle`, `B2BInstance.internalIdle_eq_card_unoccupied_span` |
| §3 Range objective `eq:idle-range` & `I_Σ(S)` (`main.tex:103–108`) | `B2BInstance.activeParticipants`, `B2BInstance.idleRange`, `B2BInstance.aggregateIdle` |
| §4.1 Algorithm 1 (`alg:domains`, `main.tex:119–133`) | `B2BInstance.filterPass`, `B2BInstance.filterLoop`, `B2BInstance.filterDomains`, `endpointBoundOk_iff_min_max` |
| §4.1 Proposition 1 (`prop:domain-preservation`, `main.tex:135–139`) | `B2BInstance.filterPasses_le`, `B2BInstance.domain_preservation`, `B2BInstance.infeasible_of_filterDomains_eq_infeasible`, `B2BInstance.isFeasibleOn_reduced_iff` |
| §4.1 `Full` vs. `Reduced` bijection (`main.tex:141`) | `B2BInstance.full_reduced_schedule_correspondence`, `B2BInstance.fullDomainUnitCNF` |
| §4.2 Core feasibility CNF `eq:core-cnf` & implied parity (`main.tex:145–152`) | `B2BInstance.coreFeasCNF`, `B2BInstance.coreFeasCNF_sound`, `B2BInstance.coreFeasCNF_complete`, `B2BInstance.card_busyParticipantsAt_eq_two_mul` |
| §4.3 Proposition 2 (`prop:closure-equivalence`, `main.tex:159–162`) | `B2BInstance.closure_equivalence`, `B2BInstance.isFeasibleOn_iff_closure` |
| §4.3 `Pairwise` & `SparseSuffix` (`eq:pairwise-precedence`–`eq:suffix-link`, `main.tex:165–183`) | `pairwisePrecCNF`, `cutIndex`, `interiorCuts`, `sparseSuffixDefCNF`, `sparseSuffixLinkCNF`, `sparseSuffixPrecCNF` |
| §4.3 Proposition 3 (`prop:suffix-equivalence`, `main.tex:185–189`) | `suffix_equivalence`, `B2BInstance.suffix_equivalence_direct`, `B2BInstance.suffix_equivalence_closure`, `length_interiorCuts_le`, `length_sparseSuffixDefCNF_le`, `length_sparseSuffixLinkCNF_le` |
| §4.4 Upper bounds `U_p`, `U`, `eq:span-threshold`, `eq:range-sum` (`main.tex:193–254`) | `B2BInstance.idleUpperBound`, `B2BInstance.internalIdle_le_idleUpperBound`, `B2BInstance.idleEncodingCNF`, `B2BInstance.idleEncodingCNF_sound`, `B2BInstance.idleEncodingCNF_complete` |
| §4.4 Span/range variable & clause bounds (`main.tex:254`) | `B2BInstance.idleAuxVarCount_le`, `B2BInstance.length_idleEncodingCNF_le` |
| §5 MaxSAT (`UWrMaxSAT`) & bounded SAT binary search (`main.tex:256–260`) | `B2BInstance.fullHardCNF`, `B2BInstance.softIdleClauses`, `B2BInstance.maxsat_exact_equivalence`, `B2BInstance.maxsat_reduced_equivalence`, `B2BInstance.boundedSATCNF`, `B2BInstance.boundedSAT_satisfiable_iff`, `B2BInstance.boundedSAT_monotone`, `B2BInstance.zero_idleRange_optimal` |
| §6.2 `Filter-E` vs. `Filter-E*` fixpoints & pass counts (`main.tex:379`) | `B2BInstance.filterDomains_closure_eq_direct`, `B2BInstance.filterPasses_closure_le_direct` |
| §6 Stress-100 acyclicity & inline/Figure 1 examples (`main.tex:101, 108, 202–244, 266`) | `isAcyclic_of_schedule_order`, `sampleSchedule_idle_values`, `figure1a_cutIndex_witness`, `figure1b_span_threshold_witness`, `zeroRange_distinct_aggregates`, `headline_joint_witness` |

## Formalization Notes

- **Scope**: Every mathematical definition, algorithm, proposition, encoding equivalence, and asymptotic size bound in Sections 3–5 (together with the fixpoint/pass-count remarks in Section 6.2 and the Stress-100 acyclicity property in Section 6) is formalized unconditionally under standard Lean axioms. The empirical benchmark evaluations and solver runtime/memory tables in Sections 6–7 (`Tables 1–4`) are experimental measurements and are outside the scope of formal proof.
- **Upstream carriers**: Propositional CNF formulas, clause evaluation, satisfiability, injective relabeling, exact-one / at-most-one encodings, and MaxSAT falsified-clause counts reuse `CslibFrontier.Logics.Propositional.CNF` (`Cslib.Logic.PL.CNF`, `CNF.countUnsat`) and `CslibFrontier.Logics.Propositional.CNF.ExactlyOne` (`CNF.exactlyOne`, `CNF.atMostOne`). Directed precedence graphs and simple paths reuse `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`) and `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity` (`Digraph.IsDipath`).
- **Source consistency**: All compiled mathematical statements in `arXiv:2608.00614` (`main.tex`) formalized cleanly with no mathematical discrepancies requiring statement repair. In `SparseSuffix` (`eq:sparse-suffix`, `main.tex:176`), the predecessor-domain cut inequality `a_{i,r} > u - d` is expressed equivalently in `ℕ` as `a_{i,r} + d > u` to avoid truncated natural-number subtraction when `u < d`, matching `eq:pairwise-precedence` (`t + d > u`).
