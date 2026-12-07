# Pending Conflicts Make Progress Impossible (`arXiv:2602.04013`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Petr Kuznetsov, Pierre Sutra, and Guillermo Toyos-Marfurt, *"Pending Conflicts Make Progress Impossible"* (`arXiv:2602.04013`, DOI `10.1016/j.ipl.2026.106668`).

## Source & Attribution

- **Title**: *Pending Conflicts Make Progress Impossible*
- **Author(s)**: Petr Kuznetsov, Pierre Sutra, Guillermo Toyos-Marfurt
- **Copyright**: Copyright © 2026 Petr Kuznetsov, Pierre Sutra, Guillermo Toyos-Marfurt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04013 (`arXiv:2602.04013`); DOI: https://doi.org/10.1016/j.ipl.2026.106668
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Conflict-obstruction-freedom (COF) generalizes obstruction-freedom to account for the commutativity structure of a sequential object specification $(Q, q_0, O, R, \sigma)$: an operation instance $\Phi$ executed by a correct process must complete whenever eventually no *conflicting* operation instance takes steps concurrently with $\Phi$ (even while non-conflicting operations continue taking steps).

The paper establishes two families of results, all formalized here under standard Lean axioms inside `namespace Papers.arxiv_2602_04013`:

1. **Extremal progress equivalences (Section 3):** On an object where all operations conflict ($\mathord{\asymp} = O \times O$), COF coincides with obstruction-freedom (Lemma 1); on an object where no operations conflict ($\mathord{\asymp} = \emptyset$), COF coincides with wait-freedom (Lemma 2).
2. **Impossibility for $\ge 3$ processes and sharpness at $2$ processes (Section 4):** No read-write shared-memory algorithm implements COF binary consensus for three or more processes (Theorem 6, via an FLP-style bivalency proof across Lemmas 3–5), and consequently no read-write universal construction is COF for three or more processes (Corollary 7). Conversely, for at most two processes, COF binary consensus *is* solvable from atomic read/write registers (`exists_cof_consensus_protocol_iff`, Section 4.1).

## Upstream Carriers Reused

All shared-memory and linearizability foundations are reused directly from `CslibFrontier`:

- `Cslib.Distributed.SharedMemory.ObjSpec`, `Protocol`, `Config`, `ProcState`, `Protocol.initConfig`, `Protocol.step`, `Protocol.run`, `Protocol.lts`, `Protocol.Reachable`, `Protocol.step_comm_of_ne_target`, `Protocol.procDecided_stable`, `Protocol.SolvesWaitFreeConsensus` (`CslibFrontier.Computability.Distributed.SharedMemory.Basic`)
- `Cslib.Distributed.SharedMemory.RegOp`, `registerObj`, `oneProcProtocol`, `solvesWaitFreeConsensus_one`, `testAndSetObj` (`CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy`)
- `Cslib.Distributed.ConcurrentObjects.Event`, `History`, `OpCall`, `OpId`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable` (`CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic`)

## Statement-by-Statement Mapping

Every compiled definition, lemma, theorem, and corollary in `main.tex` is formalized 1:1 in `namespace Papers.arxiv_2602_04013`:

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2: Commutativity & conflict relation $\asymp$ (L249–276) | `applySeq`, `CommutesAt`, `Conflicts`, `Conflicts.symm` | `Defs.lean` |
| Section 2–3: Shared counter & binary consensus objects (L356–375, L671–699) | `counterObj`, `consensusObj`, `conflicts_consensusObj_iff` | `Defs.lean` |
| Section 2: Read-write implementations, linearizability, WF & OF (L278–341) | `RWImpl`, `FinExec`, `IsLinearizable`, `InfiniteExec`, `IsWaitFree`, `IsObstructionFree` | `Defs.lean` |
| **Definition 1** (L473–478): Eventual conflict-step-contention freedom | `EventuallyConflictStepContentionFree` | `Defs.lean` |
| **Definition 2** (L480–484): Conflict-obstruction-freedom (COF) | `IsConflictObstructionFree` | `Defs.lean` |
| **Lemma 1** (L521–525): Universal conflict $\Rightarrow$ COF $\iff$ OF | `RWImpl.isConflictObstructionFree_iff_isObstructionFree` | `ProgressEquiv.lean` |
| **Lemma 2** (L539–543): Empty conflict $\Rightarrow$ COF $\iff$ WF | `RWImpl.isConflictObstructionFree_iff_isWaitFree` | `ProgressEquiv.lean` |
| **Lemma 3** (`lemma:init_config_1valent`, L874–876): Initial $(0,1,1)$ is $1$-valent | `init_config_one_valent` | `Impossibility.lean` |
| **Lemma 4** (`lemma:init_tobivalent`, L892–895): Reachable bivalent configuration | `exists_reachable_bivalent` | `Impossibility.lean` |
| **Lemma 5** (`lemma:bivalent_to_bivalent`, L1001–1005): $\{p_1, p_2\}$ step preserves bivalence | `exists_bivalent_step_p1_p2` | `Impossibility.lean` |
| **Theorem 6** (`th:no_quasi_cons`, L1097–1099): No COF consensus for $n \ge 3$ | `no_cof_consensus_protocol`, `no_cof_consensus_protocol_of_card`, `no_cof_consensus_impl`, `no_cof_consensus_impl_of_card` | `Impossibility.lean`, `UniversalConstruction.lean` |
| **Corollary 7** (`cor:no_cof_univ`, L1123–1125): No COF universal construction for $n \ge 3$ | `RWUniversalConstruction`, `no_cof_universal_construction`, `no_cof_universal_construction_of_card` | `Defs.lean`, `UniversalConstruction.lean` |
| Section 4.1 remark (L700–704): 2-process solvability & exact threshold | `twoProcCOFProtocol`, `solvesCOFConsensus_twoProc`, `solvesCOFConsensus_fin2`, `exists_cof_consensus_protocol_iff` | `TwoProcSharpness.lean` |

## Module Structure

- `Papers/arxiv_2602_04013.lean` — root export module importing all five submodules.
- `Papers/arxiv_2602_04013/Defs.lean` — sequential-object commutativity and conflicts, read-write shared-memory implementations (`RWImpl`), Herlihy–Wing linearizability, Definitions 1–2, and universal constructions.
- `Papers/arxiv_2602_04013/ProgressEquiv.lean` — progress hierarchy (`WF → COF → OF`), Lemmas 1–2, and concrete non-vacuity witnesses (`incOnlyCounterImpl`, `oneProcImpl`, `oneProcImpl_testAndSet_witness`, `oneProcImpl_incOnlyCounter_witness`).
- `Papers/arxiv_2602_04013/Impossibility.lean` — single-shot `SolvesCOFConsensus` on `Cslib.Distributed.SharedMemory.Protocol`, Lemmas 3–5, and Theorem 6 (protocol form).
- `Papers/arxiv_2602_04013/UniversalConstruction.lean` — linearizable multi-shot `RWImpl` bridge to `Protocol` (`RWImpl.toConsensusProtocol`), Theorem 6 (implementation form), and Corollary 7.
- `Papers/arxiv_2602_04013/TwoProcSharpness.lean` — explicit two-process atomic-register COF consensus protocol, concrete `Fin 2` witness, and the sharp threshold equivalence `Fintype.card P ≤ 2`.
