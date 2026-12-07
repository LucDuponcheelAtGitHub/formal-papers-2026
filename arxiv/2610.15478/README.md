# Execution-Time Opacity in (Controllable) Timed Automata is Hard (`arXiv:2610.15478`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarah Dépernet and Engel Lefaucheux, *Execution-Time Opacity in
(Controllable) Timed Automata is Hard* (`arXiv:2610.15478`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Execution-Time Opacity in (Controllable) Timed Automata is Hard*
- **Author(s)**: Sarah Dépernet, Engel Lefaucheux
- **Copyright**: Copyright © 2026 Sarah Dépernet, Engel Lefaucheux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15478 (`arXiv:2610.15478v1`); DOI: https://doi.org/10.4204/EPTCS.454.7; EPTCS 454, 2026, pp. 84-100
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every definition, worked example, proposition, and theorem from `ET-opacity.tex` is formalized in
`namespace Papers.arxiv_2610_15478`:

| Paper item (`ET-opacity.tex`) | Lean declaration(s) | Module(s) |
| :--- | :--- | :--- |
| Definition 1: Timed automata (`:895`) | `TimedAutomaton`, `AtomicConstraint`, `CompOp`, `ConcreteTA`, `ConcreteTA.WellFormed`, `ConcreteTA.toTA` | `TimedAutomata` |
| Example 1 (`:995`) | `exampleConcreteTA`, `exampleConcreteTA_wellFormed`, `exampleTA` | `Examples` |
| Definition 2: Semantics of a TA (`def:semantics`, `:1009`) | `DelayStep`, `DiscreteStep`, `Step`, `Run`, `Run.duration`, `Run.isPrivate`, `privDurations`, `pubDurations` | `TimedAutomata` |
| Sequential strategies & ET-opacity (`:1070-1155`) | `SequentialStrategy`, `StrategyImpl`, `Run.IsCompatible`, `WeaklyETOpaqueUnder`, `FullyETOpaqueUnder`, `WeaklyETOpaque`, `FullyETOpaque`, `WeakETOpacityTA`, `FullETOpacityTA`, `ControlledWeakETOpacity`, `ControlledFullETOpacity` | `TimedAutomata` |
| Examples 2 & 3 (`exa:strategy`, `exa:strategy-weak`, `:1116, 1163`) | `exampleTA_pubDurationsUnder_eq`, `exampleTA_privDurationsUnder_eq`, `exampleTA_weak_not_full_under_strategy₁`, `exampleConcreteTA_mem_controlledWeakETOpacity` | `Examples` |
| Proposition 1: Weak/full inter-reducibility (`prop:weak-full`, `:1193`) | `polyTimeReducible_weak_full`, `polyTimeReducible_full_weak`, `polyTimeReducible_controlledWeak_controlledFull`, `polyTimeReducible_controlledFull_controlledWeak` | `InterReducibility`, `FullToWeak`, `FullToWeakLift`, `FullToWeakProof` |
| Theorem 1 (upper bound): Uncontrolled ET-opacity in `coNEXP` (`ET-opac-unc`, `:1325`) | `weakETOpacityTA_mem_coNEXP`, `fullETOpacityTA_mem_coNEXP` | `SlotInvariance`, `Regions`, `RegionGraph`, `PartialRun`, `RegionBisim`, `UpperBoundsCommon`, `UpperBoundsPolyTime`, `UpperBoundsUncontrolled` |
| Theorem 1 (hardness & completeness): Uncontrolled ET-opacity is `coNEXP`-complete (`ET-opac-unc`, `:1325`) | `syncProblem_NEXPHard`, `polyTimeReducible_sync_weakETOpacity_compl`, `weakETOpacityTA_coNEXPComplete`, `fullETOpacityTA_coNEXPComplete` | `SyncToOpacity`, `BitProg`, `BitProgPolyTime`, `BitProgSoundness`, `BitProgMacros`, `BitProgEval`, `NEXPToBitProg`, `UncontrolledHardness` |
| Theorem 2 (upper bound): Controlled ET-opacity in `EXPSPACE` (`th:ET-opac-comp`, `:1491`) | `controlledWeakETOpacity_mem_EXPSPACE`, `controlledFullETOpacity_mem_EXPSPACE` | `UpperBoundsControlled` |
| Theorem 2 (hardness & completeness): Controlled ET-opacity is `EXPSPACE`-complete (`th:ET-opac-comp`, `:1491`) | `two_pow_le_lcmRange`, `countdownTA_not_opaque_at_lcm`, `regExpDNFNonUniversal_EXPSPACEHard`, `diffTA_wellFormed`, `computableInPolyTime_diffTA`, `diffTA_mem_controlledWeakETOpacity_iff`, `controlledWeakETOpacity_EXPSPACEHard`, `controlledWeakETOpacity_EXPSPACEComplete`, `controlledFullETOpacity_EXPSPACEComplete` | `NumberTheory`, `CountdownGadget`, `RegExpSq`, `TMHistory`, `RegExpHardness`, `RegexToTA`, `ControlledHardnessCore`, `ControlledHardnessB2`, `ControlledHardness` |

## Upstream Reuse

The formalization builds directly on Mathlib, `Cslib`, and `CslibFrontier`:

- **Multi-tape Turing machines & complexity classes (`Cslib`, `CslibFrontier`)**:
  `Turing.MultiTapeTM.Deterministic`, `EXP`, `NEXP`, `coNEXP`, `EXPSPACE`, `PolyTimeReducible`,
  `NEXPHard`, `coNEXPComplete`, `EXPSPACEHard`, `EXPSPACEComplete`, Savitch-style reachability and
  space-complexity closure (`CslibFrontier.Computability.Complexity.Classes.Space.*`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability`),
  polynomial-time verifier characterizations (`CslibFrontier.Computability.Complexity.Classes.Time.Verifier`),
  succinct Boolean circuit tableau decoders (`CslibFrontier.Computability.Circuit.Boolean.*`), and
  polynomial-time binary/unary/list/option/structure encodings and combinators
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.*`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`).

## Formalization Notes

- **Encoding of timed automata**: Clock bounds and parameters in `ConcreteTA` are encoded in binary
  (`encNat` from `CslibFrontier`), while locations, clocks, and actions are finite indices, matching
  the paper's convention that constants in timed automata are represented in binary.
- **Uncontrolled hardness (`Theorem 1`)**: Rather than invoking an external oracle for the
  `NEXP`-completeness of the synchronization problem, the formalization proves
  `syncProblem_NEXPHard` directly from `NEXP` via a self-contained polynomial-time bit-program
  compilation (`BitProg*`, `NEXPToBitProg`) and reduces `SyncProblem` to the complement of
  `WeakETOpacityTA` (`SyncToOpacity`, `UncontrolledHardness`).
- **Controlled hardness (`Theorem 2`)**: Similarly, rather than assuming an external proof of
  `EXPSPACE`-hardness of regular-expression universality with squaring, the formalization proves
  `regExpDNFNonUniversal_EXPSPACEHard` directly from `EXPSPACE` via Turing-machine computation
  histories (`TMHistory`, `RegExpSq`, `RegExpHardness`) and reduces `RegExpDNFNonUniversal` to
  `ControlledWeakETOpacity` using the four-block automaton `diffTA` (`CountdownGadget`, `RegexToTA`,
  `ControlledHardnessCore`, `ControlledHardnessB2`, `ControlledHardness`).
- **Elementary `lcm` lower bound (`NumberTheory`)**: The bound `2 ^ m ≤ lcm(1, ..., 2m)` used to
  size the countdown gadget `B_♯` is proved completely elementarily via central binomial
  coefficients (`centralBinom_primePow_le`, `choose_dvd_lcmRange`, `two_pow_le_lcmRange`),
  avoiding any analytic Prime Number Theorem dependency.
