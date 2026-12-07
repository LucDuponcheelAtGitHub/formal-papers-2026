# A Fault-Tolerant Version of Safra's Termination Detection Algorithm (`arXiv:2602.00272`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all algorithms, correctness theorems, worked examples, and
counterexamples in Wan Fokkink, Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of
Safra's Termination Detection Algorithm* (`arXiv:2602.00272`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *A Fault-Tolerant Version of Safra's Termination Detection Algorithm*
- **Author(s)**: Wan Fokkink, Georgios Karlos, Andy S. Tatman
- **Copyright**: Copyright © 2026 Wan Fokkink, Georgios Karlos, Andy S. Tatman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00272 (`arXiv:2602.00272`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The operational semantics and failure-detector specifications directly reuse upstream definitions
from `Cslib` and `CslibFrontier` alongside `Mathlib`:

- **`Cslib`**: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.IsTerminal`, `Cslib.LTS.OmegaExecution`,
  `Cslib.ωSequence` (`Cslib.Foundations.Semantics.LTS.Basic`,
  `Cslib.Foundations.Semantics.LTS.OmegaExecution`).
- **`CslibFrontier`**: `Cslib.Distributed.FailureDetectors.FailurePattern`,
  `FailurePattern.ofSucc`, `FailurePattern.Crashed`, `FailurePattern.Correct`,
  `FailurePattern.exists_stabilize`, `DetectorHistory`, `StrongAccuracy`, `StrongCompleteness`,
  `IsPerfect` (`CslibFrontier.Computability.Distributed.FailureDetectors.Hierarchy`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2602_00272` and are re-exported from
`Papers/arxiv_2602_00272.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2602_00272.RingOrder` | Cyclic ring successor `ringNext`, `lastNode`, `ringDist`, `furthest` (`furthest_i`), `RingBetween`, and `NewSuccessor_i` traversal `nextAliveFrom`. |
| `Papers.arxiv_2602_00272.ImprovedSafra` | Section 3–4 failure-sensitive Safra algorithm (Algorithms 1–4) as `safraLTS : Cslib.LTS`, termination predicate `SafraState.Terminated`, and certified **Example 1** (`example1_fs_run`). |
| `Papers.arxiv_2602_00272.ImprovedSafraCorrectness` | Ghost-free safety invariant `SafraInv`, drain measure `safraDrainMeasure`, **Theorem 1** (`improved_safra_correct`), non-vacuity (`improved_safra_nonvacuity`), and `[DemAro00]` omission counterexample (`demirbas_arora_omission_counterexample`). |
| `Papers.arxiv_2602_00272.FaultTolerantSafra` | Section 5 fault-tolerant Safra algorithm (Algorithms 5–10) as `ftLTS : Cslib.LTS`, `FTState.Terminated`, Chandra–Toueg bridges (`ftFailurePattern`, `ftDetectorHistory`), certified **Example 2** (`example2_ft_run`), and Section 6 `[KFF21]` omission counterexample (`kff21_omission_counterexample`). |
| `Papers.arxiv_2602_00272.FaultTolerantInvariants` | Progress coordinates (`nodeNext`, `tokProg`, `nodeHorizon`, `tokHorizon`), cutoff excess (`cutSum`, `cutExcess`), structural invariant `FTBaseInv`, and pairwise message conservation (`FTBaseInv.sum_count_eq_card_basicMsgs`). |
| `Papers.arxiv_2602_00272.FaultTolerantSafetyInv` | Cutoff admissibility `FTCutValid`, inductive safety invariant `FTFullInv`, and preservation across initialization, basic communication, crashes, and failure-detector reports. |
| `Papers.arxiv_2602_00272.FaultTolerantSafety` | Token-reception preservation of `FTFullInv`, reachability (`ftReachable_fullInv`), and Safety of Algorithms 5–10 (`ft_safety`, `ft_safety_at_announce`). |
| `Papers.arxiv_2602_00272.FaultTolerantCorrectness` | `FTStabilized`, `FTFair`, Chandra–Toueg `StrongAccuracy` (`ft_strongAccuracy`), finite bounded-drain Liveness (`ft_liveness_bounded`), infinite-execution Liveness under `IsPerfect` (`ft_liveness_omega`), **Theorem 2** (`fault_tolerant_safra_correct`), and 3-node faulty fair non-vacuity witness (`fault_tolerant_safra_nonvacuity`). |

## Source-to-Lean Mapping

Every compiled definition, algorithm, worked example, bug counterexample, and theorem in
`main.tex` (`arXiv:2602.00272`) corresponds to the following
declarations in `namespace Papers.arxiv_2602_00272`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 3 (`sec:model`, `main.tex:132-147`): ring model, crash failures, termination, Liveness & Safety, Perfect Failure Detector | `SafraState.Terminated`, `FTState.Terminated`, `ftFailurePattern`, `ftDetectorHistory`, `Cslib.Distributed.FailureDetectors.IsPerfect` |
| Section 4 (`main.tex:164`): `furthest_i(j, k)` | `furthest`, `ringDist_le_iff`, `ringDist_furthest` |
| Section 4 (`algo:ifs`, `main.tex:171-228`): Algorithms 1–4 (improved failure-sensitive Safra) | `SafraState`, `safraInitState`, `SafraAction`, `safraStep?`, `safraLTS`, `SafraReachable` |
| Section 4 (`example:fs`, `main.tex:230-256`): Example 1 | `example1Trace`, `example1_fs_run` |
| Section 4 (`main.tex:158,258`): `[DemAro00]` omission of `(j > i ∧ seq_m = seq_i)` | `demAroStep?`, `demirbas_arora_omission_counterexample` |
| **Theorem 1** (`main.tex:262-269`): correctness of improved failure-sensitive Safra | `safra_safety`, `safra_liveness_all_maximal`, `safra_liveness_bounded`, `improved_safra_correct`, `improved_safra_nonvacuity` |
| Section 5 (`algo:fts`, `main.tex:317-463`): Algorithms 5–10 (fault-tolerant Safra) | `FTState`, `ftInitState`, `FTAction`, `ftStep?`, `ftLTS`, `FTReachable` |
| Section 5 (`example:ft`, `main.tex:507-517`): Example 2 | `example2Trace`, `example2_ft_run` |
| **Theorem 2** (`main.tex:519-534`): correctness of fault-tolerant Safra with Perfect Failure Detector | `ft_safety`, `ft_safety_at_announce`, `ft_strongAccuracy`, `ft_liveness_bounded`, `ft_liveness_omega`, `fault_tolerant_safra_correct`, `fault_tolerant_safra_nonvacuity` |
| Section 6 (`main.tex:556-558`): `[KFF21]` omission of line 6 of `NewSuccessor_i` (`Crashed_i ← Crashed_i ∪ Report_i; Report_i ← ∅`) | `kff21Step?`, `kff21_omission_counterexample` |
