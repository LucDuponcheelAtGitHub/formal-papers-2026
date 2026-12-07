# Atomic Decision Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in Autonomous Systems (`arXiv:2604.17511`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marcelo Fernandez, *Atomic Decision Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in Autonomous Systems* (`arXiv:2604.17511`), built on `Cslib.LTS` and `Cslib.LTS.Execution` and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Atomic Decision Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in Autonomous Systems*
- **Author(s)**: Marcelo Fernandez
- **Copyright**: Copyright © 2026 Marcelo Fernandez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17511 (`arXiv:2604.17511`); DOI: https://doi.org/10.5281/zenodo.19670649
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations are scoped under `namespace Papers.arxiv_2604_17511` and exported via `Papers/arxiv_2604_17511.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_17511/SystemModel.lean` | Partitioned LTS (`def:lts`), finite execution traces (`def:trace`), admissibility preservation (`def:adm`, `def:admpres`), `Disposition`, `DecisionConsistent` (`def:decfun`), and `LiteralNonTrivial` / `CoupledNonTrivial` (`asm:nontrivial`). |
| `Papers/arxiv_2604_17511/DecisionBoundary.lean` | `EscalationState` (`def:escstate`), `atomicBoundary` and `AtomicSystem` (`def:atomic`, `def:esctrans`), `SplitSystem` and `canonicalSplitSystem` (`def:split`, `asm:env`), sequential preservation (`rem:scope`), and `resolve` (`def:resolve`). |
| `Papers/arxiv_2604_17511/MainResults.lean` | Theorem 5.1 (`thm:main`), Corollaries 5.3–5.6 (`cor:impossibility`, `cor:extstate`, `cor:execprop`, `cor:escalate`), and Remark 6.1 (`rem:partial-atomic`). |
| `Papers/arxiv_2604_17511/Examples.lean` | Examples 2.7 and 4.1 (`ex:running`, `ex:violation`), concrete non-degenerate joint witnesses for all main results, and counterexamples for decoupled Assumption 2.5. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_17511.*`) |
| :--- | :--- |
| Def. 2.1 (`def:lts`, L240–253) | `ActionLabel`, `GovernanceLTS` (over `Cslib.LTS`) |
| Def. 2.2 (`def:trace`, L255–261) | `ExecutionTrace` (over `Cslib.LTS.Execution`) |
| Def. 2.3–2.4 (`def:adm`, `def:admpres`, L263–277) | `PreservesAdmissibilityOn`, `PreservesAdmissibility` |
| Asm. 2.5 (`asm:nontrivial`, L304–314) | `LiteralNonTrivial`, `CoupledNonTrivial` (see Formalization Notes) |
| Asm. 2.6 (`asm:env`, L325–343) | Structural laws of `SplitSystem` (`dec_exists`, `env_interleave`, `exec_exists`) |
| Ex. 2.7 (`ex:running`, L355–365) | `FileState`, `fileAdm`, `fileD`, `fileT`, `fileEnvLTS`, `file_coupledNonTrivial` |
| Def. 3.1–3.3 (`def:decfun`, `def:transfun`, L374–405) | `Disposition`, `DecisionConsistent`, `DecisionConsistent.allow_iff_adm_of_ne_escalate` |
| Rem. 3.4 (`rem:fvscomp`, L407–423) | `pointwiseDecisionTransition` |
| Def. 3.5 (`def:atomic`, L428–452) | `atomicBoundary`, `AtomicSystem`, `canonicalAtomicSystem`, `AtomicSystem.preservesAdmissibility_of_consistent` |
| Def. 3.7 (`def:split`, L473–490) | `SplitLabel`, `SplitSystem`, `CanonicalSplitState`, `canonicalSplitSystem`, `SplitSystem.env_interleave_mTr` |
| Def. 3.8–3.9 (`def:escstate`, `def:esctrans`, L505–522) | `EscalationState`, `EscalationState.addPending`, `atomicBoundary_of_escalate` |
| Def. 3.10 (`def:resolve`, L524–542) | `ResolutionDisposition`, `ResolutionConsistent`, `resolve`, `resolve_allow_of_mem`, `resolve_refuse_of_mem`, `resolve_eq_none_of_not_mem` |
| Ex. 4.1 (`ex:violation`, L649–670) | `file_split_violation_trace`, `file_atomic_refuses_locked` |
| Thm. 5.1 (`thm:main`, L706–789) | `split_witness_trace`, `non_equivalence_split_atomic` |
| Rem. 5.2 (`rem:scope`, L791–816) | `canonicalSplitSystem_preservesAdmissibility_of_sequential` |
| Cor. 5.3 (`cor:impossibility`, L820–831) | `impossibility_split_admissibility` |
| Cor. 5.4 (`cor:extstate`, L833–852) | `external_state_does_not_restore_atomicity`, `external_state_does_not_restore_atomicity_of_extOf`, `external_state_atomic_restores_admissibility` |
| Cor. 5.5 (`cor:execprop`, L854–866) | `admissibility_is_property_of_execution` |
| Cor. 5.6 (`cor:escalate`, L870–911) | `atomicEscalation_preservesAdmissibility`, `splitEscalation_not_preservesAdmissibility`, `splitEscalation_exists_violating_trace_from_clean`, `escalation_closure_iff` |
| Rem. 6.1 (`rem:partial-atomic`, L1069–1084) | `localProtectingEnvLTS`, `partiallyAtomic_preservesAdmissibility_of_local_adm`, `partiallyAtomic_not_preservesAdmissibility_of_global_dep` |

## Formalization Notes

- **Quantifier coupling in Assumption 2.5 (`asm:nontrivial`, `main.tex:304-314`, `arXiv:2604.17511`):**
  In the statement of Assumption 2.5 (`main.tex:304-314`), clauses (i) and (ii) bind separate existential quantifiers for `(s, a)`:
  - (i) $\exists s \in S,\, \exists a \in A$ with $\mathrm{Adm}(s, a) = \mathsf{true}$ and $D(s, a) = \textsc{Allow}$;
  - (ii) $\exists s \in S,\, \exists a \in A,\, \exists e \in A_{\mathrm{env}}$ with $s \xrightarrow{e} s^*$ and $\mathrm{Adm}(s^*, a) = \mathsf{false}$.

  Under this literal decoupled reading (`Papers.arxiv_2604_17511.LiteralNonTrivial`), Theorem 5.1 (`main.tex:706-722`) and Corollary 5.3 (`main.tex:820-824`) do not hold in general, even for canonical split systems satisfying Definition 3.2 (`DecisionConsistent`) and Assumption 2.6:
  - `Papers.arxiv_2604_17511.literal_nontrivial_counterexample_two_actions` constructs a canonical split system with $S = \mathrm{Bool}$, $A = \mathrm{Bool}$ (one always-admissible action and one always-inadmissible action), and a total state-flipping environment transition $s \to \neg s$ satisfying `DecisionConsistent`, `LiteralNonTrivial` (even sharing the same state $s$ across both clauses), and Assumption 2.6 that nevertheless preserves admissibility on every trace.
  - `Papers.arxiv_2604_17511.literal_nontrivial_counterexample_single_action` constructs a second canonical split system with a single action $A = \mathrm{Unit}$ and $S = \mathrm{Bool}$ satisfying `DecisionConsistent`, `LiteralNonTrivial` (sharing the same action across both clauses), and Assumption 2.6 that also preserves admissibility on every trace.

  As the proof of Theorem 5.1 (`main.tex:725-728`) makes clear, the intended hypothesis couples $(s, a)$ across clauses (i) and (ii): there exist $s \in S$, $a \in A$, $e \in A_{\mathrm{env}}$, and $s^* \in S$ such that $\mathrm{Adm}(s, a) = \mathsf{true}$, $D(s, a) = \textsc{Allow}$, $s \xrightarrow{e} s^*$, and $\mathrm{Adm}(s^*, a) = \mathsf{false}$. This sharp coupled hypothesis is formalized as `Papers.arxiv_2604_17511.CoupledNonTrivial`, under which Theorem 5.1 and all its corollaries are proved in full under standard Lean axioms. Similarly, Corollary 5.6 (`cor:escalate`, `main.tex:870-911`) uses the coupled resolution-time non-triviality hypothesis `Papers.arxiv_2604_17511.EscalationNonTrivial` for an escalated request resolved by the supervisor decision function `DSup : S → A → ResolutionDisposition`.
