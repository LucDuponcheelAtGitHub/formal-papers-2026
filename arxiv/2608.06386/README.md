# Endpoint Sufficiency and Behavioral Quotients of Generative Systems (`arXiv:2608.06386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *When Is Forgetting Provenance Lawful? Endpoint Sufficiency and Behavioral Quotients of Generative Systems* (cataloged as *Endpoint Sufficiency Behavioral Quotients*) by David Carr (`arXiv:2608.06386`). Every compiled definition, proposition, theorem, corollary, and separating example in `main.tex` (Sections 2–9) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, built directly on `Cslib.LTS` and Mathlib's `Setoid`, `Setoid.Partitions`, and `OrderHom.gfp` libraries.

## Source & Attribution

- **Title**: *Endpoint Sufficiency Behavioral Quotients*
- **Author(s)**: David Carr
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.06386 (`arXiv:2608.06386v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_06386` and are exported through [`Papers/arxiv_2608_06386.lean`](Papers/arxiv_2608_06386/):

- [`Defs.lean`](Papers/arxiv_2608_06386/Defs.lean): Lawful generative transition systems `LawfulGenerativeSystem`, endpoint equivalence `≡_U`, enabled label sets `En(s)`, finite-trace equivalence `≡_tr`, successor equivalence classes `Post_{E,a}(s)`, and the three levels of endpoint sufficiency (Sections 2–3).
- [`TraceAndQuotient.lean`](Papers/arxiv_2608_06386/TraceAndQuotient.lean): Trace criterion, canonical trace-safe refinement `E^{tr}_U`, strong bisimulation, exact quotient criterion, canonical endpoint quotient `T / ≡_U`, exact trace preservation, sufficiency hierarchy, and strictness counterexamples (Sections 4–6).
- [`MaximalBisimulation.lean`](Papers/arxiv_2608_06386/MaximalBisimulation.lean): Endpoint-respecting strong bisimulations, greatest endpoint-respecting bisimulation `≈_U`, canonical maximal safe forgetting, universal property of maximal lawful forgetting, trace-safety `≈_U ⊆ E^{tr}_U`, and Knaster–Tarski coinductive characterization `≈_U = gfp Φ_U` (Section 7).
- [`PartitionRefinement.lean`](Papers/arxiv_2608_06386/PartitionRefinement.lean): Endpoint-initialized partition refinement `P_0, P_{n+1} = F(P_n)` on `Setoid.Partitions`, termination within `|S| - |P_0|` strict refinements for finite `S`, and correctness at `≈_U` (Section 8).
- [`NRRG.lean`](Papers/arxiv_2608_06386/NRRG.lean): General enabled-mismatch failure and first-round separation theorems, concrete pointed typed directed graph and provenance-DAG NRRG witness system (`I → A → B`, `J(G̃) = ∅`, `ρ_C(A) = ∞` vs. `J(H̃) = {I}`, `ρ_C(A) = 1`), Proposition 9.1, Corollary 9.2, and concrete non-degenerate finite witnesses (Section 9).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_06386.*`) |
| :--- | :--- |
| Definition 2.1 (Lawful generative transition system, `L87–101`) | `LawfulGenerativeSystem` |
| Definition 2.4 (Endpoint equivalence, `L113–121`) | `LawfulGenerativeSystem.endpointEquiv` |
| Definition 2.5 (Finite trace language and enabled set, `L131–141`) | `Cslib.LTS.traces`, `LawfulGenerativeSystem.enabledSet`, `LawfulGenerativeSystem.traceEquiv` |
| Definition 3.1 (Enabled sufficiency, `L147–152`) | `LawfulGenerativeSystem.IsEnabledSufficient` |
| Definition 3.2 (Trace sufficiency, `L154–159`) | `LawfulGenerativeSystem.IsTraceSufficient` |
| Definition 3.3 (Quotient sufficiency, `L166–172`) | `LawfulGenerativeSystem.postClasses`, `LawfulGenerativeSystem.IsQuotientSufficient` |
| Proposition 4.1 (Trace criterion, `L178–183`) | `LawfulGenerativeSystem.isTraceSufficient_iff_le_traceEquiv` |
| Definition 4.2 (Canonical trace-safe refinement, `L191–196`) | `LawfulGenerativeSystem.canonicalTraceRefinement` |
| Proposition 4.3 (Coarsest endpoint-respecting trace-safe refinement, `L198–204`) | `LawfulGenerativeSystem.canonicalTraceRefinement_isGreatest` |
| Definition 5.1 (Strong bisimulation, `L216–222`) | `LawfulGenerativeSystem.IsStrongBisimulation` (`Cslib.LTS.IsHomBisimulation`) |
| Theorem 5.2 (Exact quotient criterion, `L224–235`) | `LawfulGenerativeSystem.exact_quotient_criterion_tfae`, `LawfulGenerativeSystem.isQuotientSufficient_iff_isStrongBisimulation` |
| Definition 5.3 (Canonical endpoint quotient, `L249–261`) | `LawfulGenerativeSystem.quotientLTS`, `LawfulGenerativeSystem.endpointQuotientLTS`, `LawfulGenerativeSystem.endpointQuotientLTS_tr_iff_forall_rep` |
| Corollary 5.4 (Exact trace preservation, `L263–269`) | `LawfulGenerativeSystem.endpointQuotient_traces_eq`, `LawfulGenerativeSystem.isTraceSufficient_of_isQuotientSufficient` |
| Corollary 5.5 (Hierarchy, `L275–284`) | `LawfulGenerativeSystem.sufficiency_hierarchy` |
| Example 6.1 (Enabled-sufficient but not trace-sufficient, `L294–308`) | `enabledNotTraceSystem`, `enabledNotTraceSystem_isEnabledSufficient`, `enabledNotTraceSystem_not_isTraceSufficient`, `exists_enabledSufficient_not_traceSufficient` |
| Example 6.2 (Trace-sufficient but not quotient-sufficient, `L310–328`) | `traceNotQuotientSystem`, `traceNotQuotientSystem_isTraceSufficient`, `traceNotQuotientSystem_not_isQuotientSufficient`, `exists_traceSufficient_not_quotientSufficient` |
| Definition 7.1 (Endpoint-respecting bisimulation, `L336–338`) | `LawfulGenerativeSystem.IsEndpointRespectingBisimulation` |
| Theorem 7.2 (Canonical maximal safe forgetting, `L347–356`) | `LawfulGenerativeSystem.greatestEndpointBisimRel`, `LawfulGenerativeSystem.greatestEndpointBisim`, `LawfulGenerativeSystem.canonical_maximal_safe_forgetting` |
| Corollary 7.3 (Universal property of maximal lawful forgetting, `L366–372`) | `LawfulGenerativeSystem.quotientFactor`, `LawfulGenerativeSystem.maximal_lawful_forgetting_universal_property` |
| Corollary 7.4 (Branching refinement is trace-safe, `L382–390`) | `LawfulGenerativeSystem.greatestEndpointBisim_le_canonicalTraceRefinement` |
| Proposition 7.5 (Coinductive characterization, `L422–424`) | `LawfulGenerativeSystem.endpointBisimStep`, `LawfulGenerativeSystem.greatestEndpointBisimRel_eq_gfp` |
| Theorem 8.1 (Termination and correctness of endpoint-initialized refinement, `L454–456`) | `LawfulGenerativeSystem.refineStep`, `LawfulGenerativeSystem.refineIter`, `LawfulGenerativeSystem.endpoint_partition_refinement_terminates_and_correct` |
| Figure 1 & Proposition 9.1 (NRRG endpoint failure at enabled level, `L484–531`) | `FinitePointedTypedDigraph`, `ProvenanceDAG`, `NRRGOccurrence`, `nrrgSystem`, `gTilde`, `hTilde`, `LawfulGenerativeSystem.not_sufficiencies_of_enabled_mismatch`, `nrrg_endpoint_failure_at_enabled_level` |
| Corollary 9.2 (Immediate separation by refinement, `L537–539`) | `LawfulGenerativeSystem.first_refinement_separates_of_enabled_mismatch`, `nrrg_first_round_refinement_separates` |

## Upstream Library Reuse

- **Cslib** (`Cslib.Foundations.Semantics.LTS.{Basic,TraceEq,Simulation,Bisimulation}`): `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.traces`, `Cslib.LTS.image`, `Cslib.LTS.HomTraceEq`, `Cslib.LTS.HomTraceEq.eqv`, `Cslib.LTS.IsBisimulation`, `Cslib.LTS.IsHomBisimulation`, `Cslib.LTS.IsSimulationMap`, `Cslib.LTS.IsBisimulation.traceEq`, `Cslib.LTS.bisimulationStep`.
- **Mathlib** (`Mathlib.Order.{Setoid.Basic,Setoid.Partition,FixedPoints,Bounds.Defs}`, `Mathlib.Data.{List.TFAE,Set.Card,ENat.Lattice}`): `Setoid`, `Setoid.comap`, `Setoid.ker`, `Setoid.map_of_le`, `Setoid.Partitions`, `Setoid.Partition.orderIso`, `Setoid.quotientEquivClasses`, `OrderHom.gfp`, `List.TFAE`, `IsGreatest`, `ENat`.

## Formalization Notes

- **Label-set finiteness in Section 8 (Theorem 8.1):** While the introductory paragraph of Section 8 (`main.tex:434`) assumes finiteness of both the state space `S` and the set of active transition labels, the proof of termination and correctness uses only the cardinality bound on `S`. Accordingly, `endpoint_partition_refinement_terminates_and_correct` requires only `[Finite State]`, strictly generalizing the label finiteness assumption while retaining the exact bound of at most `|S| - |P_0|` strict refinement rounds.
- **Self-contained NRRG witness in Section 9 (Proposition 9.1 and Corollary 9.2):** Because the cited NRRG companion manuscript (`\cite{carr2026nrrg}`) is external to `arXiv:2608.06386`, the formalization proves both the abstract enabled-mismatch failure and first-round refinement separation theorems (`not_sufficiencies_of_enabled_mismatch`, `first_refinement_separates_of_enabled_mismatch`) for any lawful generative transition system realizing the witness properties (`U(G̃) ≅_X U(H̃)`, `R_B ∈ En(G̃)`, `R_B ∉ En(H̃)`), and instantiates them on a concrete pointed typed directed graph and provenance-DAG system (`nrrgSystem`, `gTilde`, `hTilde`) realizing Figure 1 (`I → A → B`, `J(G̃) = ∅`, `ρ_C(A) = ∞`, `J(H̃) = {I}`, `ρ_C(A) = 1`).
