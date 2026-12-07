# Fair Binding for Hidden-State Authorization in Byzantine SMR (`arXiv:2608.17349`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, propositions, lemmas, observation, and
the main characterization theorem from Arnab Mallick and Indraveni Chebolu, *"Brief Announcement:
Fair Binding for Hidden-State Authorization in Byzantine SMR"* (`arXiv:2608.17349`, DISC 2026),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Brief Announcement: Fair Binding for Hidden-State Authorization in Byzantine SMR*
- **Author(s)**: Arnab Mallick, Indraveni Chebolu
- **Copyright**: Copyright © 2026 Arnab Mallick
- **Source**: https://arxiv.org/abs/2608.17349 (`arXiv:2608.17349`); DOI: https://doi.org/10.4230/LIPIcs.DISC.2026.58
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Layout

All declarations live inside `namespace Papers.arxiv_2608_17349` and are re-exported by
`Papers/arxiv_2608_17349.lean`:

- **`Papers/arxiv_2608_17349/Defs.lean`** — Replica cluster (`n = 3f + 1`, linked to
  `Cslib.Distributed.ByzantineQuorum.disseminationThresholdQuorums`), one-resource hidden-state
  authorization object (`AuthObject`, `IsOneShotHiddenStateAuth`), slot executions and
  well-formedness (`Execution`, `Execution.WellFormed`, `LegalHiddenExecution`), evidence-local
  validation (`IsEvidenceLocal`, `reserveUseValidator`, `HasReservationRule`), fair commit order
  (`FairCommitOrder`), binding validity (`BindingValidity`), authorization safety
  (`AuthorizationSafety`), first-arrival liveness (`FirstArrivalLiveness`), and validated SMR
  protocols (`ValidatedSMRProtocol`).
- **`Papers/arxiv_2608_17349/TrustedFifo.lean`** — Operational trusted-FIFO admission and atomic
  execution baseline (`FifoRequest`, `FifoState`, `fifoStep`, `fifoRun`, `trustedFifo_baseline`,
  `trustedFifo_realizes_fair_and_binding`).
- **`Papers/arxiv_2608_17349/Necessity.lean`** — Necessity of fair commit order
  (`fairOrder_necessary_for_firstArrivalLiveness`, `protocol_requires_fairCommitOrder`),
  insufficiency of non-binding historical attestations (`historical_attestations_dilemma`,
  `historical_attestations_insufficient`), concrete separation executions matching Figure 1(a)
  and Figure 1(b) (`unfairBindingExec`, `fairClaimAttackExec`, `fairClaimDoubleSpendExec`), and
  logical orthogonality (`fairOrder_bindingValidity_independent`).
- **`Papers/arxiv_2608_17349/Sufficiency.lean`** — Two-phase fair reserve/use protocol
  (`fairReserveUseProtocol`, `fairReserveUse_authorizationSafety`,
  `fairReserveUse_firstArrivalLiveness`, `fairReserveUse_protocol_safe_and_live`) and the
  one-resource characterization theorem (`oneResource_characterization`).
- **`Papers/arxiv_2608_17349/Example.lean`** — Concrete non-degenerate `n = 4, f = 1`
  confidential API-invocation instantiation (`fourReplicaCluster`, `apiAuthObject`), state-hiding
  and commitment-relative witness demonstrations, Figure 1(c) admissible execution
  (`fairReserveUseExampleExec`), and unconditional joint non-vacuity witnesses
  (`joint_nonvacuity_characterization`, `joint_nonvacuity_trustedFifo`).

## Source-to-Lean Correspondence

Every compiled definition, proposition, lemma, observation, and theorem in
`main.tex` is formalized 1:1:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2608_17349.*`) |
| :--- | :--- |
| Definition (`def:object`, L193–202) | `AuthObject`, `IsOneShotHiddenStateAuth`, `ResourceState`, `Command`, `LogEntry`, `ReserveOutcome`, `UseOutcome`, `ClaimOutcome` |
| Definition (`def:fairbinding`, L221–224) | `FairCommitOrder`, `BindingValidity` |
| Definition (`def:evloc`, L226–229) | `StateAwareValidator`, `IsEvidenceLocal`, `EvidenceLocalValidator`, `liftEvidenceLocal`, `isEvidenceLocal_liftEvidenceLocal`, `reserveUseValidator` |
| Definition (`def:properties`, L231–234) | `AuthorizationSafety`, `FirstArrivalLiveness`, `IsFirstArrivingPriority`, `HonestClientReady` |
| Proposition (`prop:fifo`, L236–239) | `trustedFifo_trace_eq`, `trustedFifo_baseline`, `trustedFifo_realizes_fair_and_binding` |
| Lemma (`lem:fairnecessary`, L245–252) | `fairOrder_necessary_for_firstArrivalLiveness`, `protocol_requires_fairCommitOrder`, `unfairBindingExec_properties` |
| Lemma (`lem:bindingnecessary`, L256–263) | `claim_prefix_preserves_reserve_validity`, `historical_attestations_dilemma`, `fairClaimAttackExec_properties`, `fairClaimDoubleSpendExec_violates_safety`, `historical_attestations_insufficient` |
| Observation (Orthogonality, L265–267) | `fairOrder_bindingValidity_independent` |
| Proposition (`prop:reserveuse`, L271–286) | `fairReserveUseProtocol`, `fairReserveUse_authorizationSafety`, `fairReserveUse_firstArrivalLiveness`, `fairReserveUse_protocol_safe_and_live` |
| Theorem (`thm:characterization`, L291–303) | `oneResource_characterization` |

## Upstream Reuse

- `CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems`: used in
  `ByzantineCluster.byzantine_mem_thresholdAdversary`,
  `ByzantineCluster.isThresholdDisseminationQuorumSystem`, and
  `ByzantineCluster.exists_correct_mem_inter` to connect the `n = 3f + 1` replica model to
  `Cslib.Distributed.ByzantineQuorum.disseminationThresholdQuorums` and `thresholdAdversary`.
- `Mathlib.Data.Finset.Card`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Set.Basic`.

## Formalization Notes

No source statement discrepancies were encountered in `arXiv:2608.17349`. The following modeling
conventions make the informal assumptions of Section 2 explicit:

- **Conflict relation `#_r`**: Modeled as a symmetric, irreflexive relation `obj.conflict r` on
  competing distinct actions (`IsOneShotHiddenStateAuth.conflict_symm`, `conflict_irrefl`),
  generalizing the all-distinct single-unit conflict `a ≠ b` while matching the paper's
  statement that no two conflicting actions `a #_r b` both execute.
- **Evidence refresh under contention (`HonestClientReady`)**: The honest client's refreshed
  current-valid witness assumption (`main.tex:233`) is guarded by no conflicting reservation
  having already bound the prefix (`¬ hasConflictingReservedFact obj (exec.prefixLog j) r a`),
  which is strictly weaker as a hypothesis for Proposition 2 (`fairReserveUse_firstArrivalLiveness`)
  and remains jointly satisfiable in the Figure 1(a) and Figure 1(b) necessity executions after a
  conflicting `use(r, b)` consumes the hidden unit.
- **Contention non-degeneracy (`HasContendedUnit`)**: The separation results (`lem:bindingnecessary`,
  `obs:orthogonality`, and Clause (ii) of `thm:characterization`) explicitly take
  `HasContendedUnit obj r`, capturing the paper's setting where two conflicting authorized actions
  compete for an available unit that transitions from `free` to `used`.
