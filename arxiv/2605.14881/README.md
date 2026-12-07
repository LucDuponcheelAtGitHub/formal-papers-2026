# QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, symbolic bit-sliced operators, and soundness theorems of **QSeqSim** from `arXiv:2605.14881`.

## Source & Attribution

- **Title**: *QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits*
- **Author(s)**: Zihao Li, Ji Guan, Mingsheng Ying
- **Copyright**: Copyright © 2026 Zihao Li, Ji Guan, Mingsheng Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14881 (`arXiv:2605.14881v1`); DOI: https://doi.org/10.1007/978-3-032-26204-2_30
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes every mathematical definition, theorem, corollary, algorithm soundness statement, reachability law, and worked example in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. All declarations live in `namespace Papers.arxiv_2605_14881` and build directly on canonical quantum and Boolean carriers from `Cslib` (`Cslib.BitString`, `Cslib.BooleanFunction`) and `CslibFrontier` (`Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit, ket, measureProb, projOutcomes, prodState, condState, postMeasure, pureState, partialTraceLeft, normalizeDensity, classicalDensityBranch, Circuit.mapWires}`).

Section 6 of the paper (`main.tex:668–1017`) also reports empirical Python/Qiskit runtime and memory benchmarks (Tables 1–4); those empirical software timing measurements are outside the scope of mathematical formalization, while the underlying mathematical reachability equations and cumulative termination probability laws (`main.tex:626–666`, `main.tex:913–1017`) are formally proved.

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2605_14881.BitSlice` | Cyclotomic normal form $\frac{1}{\sqrt{2}^k}(a\omega^3 + b\omega^2 + c\omega + d)$ (`AmpComp`, `omega`, `ampEval`), signed $r$-bit two's-complement encoding (`decodeTwosComp`, `encodeTwosComp`), bit-sliced quantum states `BitSlicedState`, uniqueness of computational basis encodings (`BitSlicedState.eq_basisState_of_toState_ket`), and weighted model counting (`modelCount`, `wmcProb`, `getProb`, `wmcProb_eq_measureProb`). |
| `Papers.arxiv_2605_14881.SeqOperators` | Register partition $Q_{\mathrm{ex}}[m] \cup Q_{\mathrm{in}}[l]$ (`splitStateEquiv`), Boolean literals and cofactors, Theorem 1 (`stateCompose`, `stateCompose_sound`) and Appendix B remark (`prepared_external_compose_unitary`, `prepared_external_compose_circuit`), Theorem 2 (`midMeasure`, `midMeasure_sound`), Corollary 1 (`midMeasureMulti`, `midMeasureMulti_sound`), and Theorem 3 (`stateRetain`, `stateRetain_sound`, `stateRetain_partialTraceLeft`, `stateRetain_normalize_eq_postMeasure`). |
| `Papers.arxiv_2605_14881.BooleanGates` | Ripple-carry Boolean arithmetic (`bitAdd`, `bitSub`, `bitNeg`) and exact Boolean gate transformations for the Clifford+T gate set $\{X, Z, H, S, T, \mathrm{CNOT}\}$ (`applyGate`, `applyCircuit`), proved sound against `Cslib.Quantum.PlacedGate.eval` and `Cslib.Quantum.Circuit.eval` (`applyGate_sound`, `applyCircuit_sound`). |
| `Papers.arxiv_2605_14881.Simulator` | Block-structured CQC/DQC/SQC IR (`CircuitOp`, `CircuitBlock`), Algorithm 1 (`SimConfig`, `handleMeasure`, `SimExecOps`, `SimExecBlocks`, `handleMeasure_sound`, `simulator_sound`), Algorithm 2 and Appendix A (`BDDSeqSimStep`, `BDDSeqSimRun`, `sqcStep_sound`, `bddSeqSim_sound`), delayed-normalization equivalence (`sqcUnitary_unnorm_eq_norm`), and quantum/measurement reachability laws (`termPathProb`, `cumTermProb`, `survivalProb`, `cumTermProb_add_survivalProb`, `cumTermProb_mono`). |
| `Papers.arxiv_2605_14881.RusExample` | Exact bit-sliced trace of the Appendix E Repeat-Until-Success (RUS) $X$-gate iteration (`rusComposed_slice_d0`, `rusAfterBody_slice_d0`, `rusRetained_slice_d0`, `rusRetained_toState`, `rusRetained_prob`, `rusRetained_bddSeqSimStep`), general multi-iteration RUS correctness (`rus_termPathProb`, `rus_cumTermProb`, `rus_postMeasure_eq_not`), and non-degenerate joint non-vacuity witnesses (`simulator_while_loop_witness`, `multiQubit_complex_witness`). |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_14881` |
| :--- | :--- |
| Bit-sliced representation $(k, \{F_x^i\})$ & cyclotomic amplitudes (Sec. 2, `L247–266`; App. A, `L1044–1048`) | `BitSlicedState`, `AmpComp`, `omega`, `ampEval`, `decodeTwosComp`, `BitSlicedState.toState`, `BitSlicedState.eq_basisState_of_toState_ket` (`BitSlice.lean`) |
| Weighted model counting `GetProb` (Sec. 4, `L498–501`, `L587–602`) | `modelCount`, `wmcPairSum`, `wmcProb`, `getProb`, `wmcProb_eq_measureProb`, `getProb_fst`, `getProb_snd`, `getProb_add` (`BitSlice.lean`) |
| Clifford+T Boolean gate semantics (Sec. 2, `L256–260`; Sec. 4, `L460–464`; App. E, `L1220–1239`) | `bitAdd`, `bitSub`, `bitNeg`, `CliffordTGate`, `applyGate`, `applyGate_sound`, `applyCircuit`, `applyCircuit_sound` (`BooleanGates.lean`) |
| Algorithm 1 `Simulator` / `ExecuteBlocks` / `HandleMeasure` (`alg:bddsim`, `L427–486`) | `SimConfig`, `handleMeasure`, `handleMeasure_sound`, `handleMeasure_pGlobal_eq_norm_sq`, `SimExecOps`, `SimExecBlocks`, `simExecOps_sound`, `simExecBlocks_sound`, `simulator_sound` (`Simulator.lean`) |
| Algorithm 2 `BDDSeqSim` (`alg:seqsim`, `L547–576`) & Appendix A SQC soundness (`L1061–1063`) | `BDDSeqSimStep`, `QuantumSQCStep`, `sqcStep_sound`, `BDDSeqSimRun`, `QuantumSQCRun`, `bddSeqSim_sound`, `sqcUnitary_unnorm_eq_norm` (`Simulator.lean`) |
| Quantum state & measurement outcome reachability (Sec. 5.2–5.3, `L626–666`; Sec. 6.2–6.3, `L913–1017`) | `termPathProb`, `cumTermProb`, `survivalProb`, `norm_sqcUnitaryStep_add`, `termPathProb_pos_iff`, `cumTermProb_add_survivalProb`, `cumTermProb_mem_Icc`, `cumTermProb_mono` (`Simulator.lean`) |
| Theorem 1: State composition (`thm:app-tensor`, `L1072–1107`) | `stateCompose`, `stateCompose_amp_joinBits`, `stateCompose_sound` (`SeqOperators.lean`) |
| Appendix B Remark: Prepared external inputs (`L1109–1117`) | `prepared_external_compose_unitary`, `prepared_external_compose_circuit` (`SeqOperators.lean`) |
| Theorem 2: Mid-circuit measurement (`thm:app-mid`, `L1126–1146`) | `midMeasure`, `midMeasure_sound`, `midMeasure_pureState`, `norm_midMeasure_sq`, `midMeasure_comm`, `midMeasure_self` (`SeqOperators.lean`) |
| Corollary 1: Multi-qubit mid-circuit measurement (`cor:app-mid-multi`, `L1148–1162`) | `midMeasureMulti`, `midMeasurePrefixFold`, `midMeasureMulti_eq_fold`, `midMeasureMulti_sound`, `midMeasureMulti_pureState`, `norm_midMeasureMulti_sq` (`SeqOperators.lean`) |
| Theorem 3: State retention / partial trace (`thm:app-trace`, `L1169–1192`) & relation to mid-circuit measurement (`L1194–1198`) | `stateRetain`, `stateRetain_sound`, `midMeasureMulti_eq_prodState_stateRetain`, `stateRetain_partialTraceLeft`, `norm_stateRetain_sq`, `stateRetain_normalize_eq_postMeasure`, `stateRetain_normalizeDensity` (`SeqOperators.lean`) |
| Section 2 & Appendix E worked example: RUS $X$-gate (`app:rus-example`, `L239–245`, `L267–277`, `L1202–1246`) | `rusComposed_slice_d0`, `rusBody_noOverflow`, `rusAfterBody_slice_d0`, `rusRetained_slice_d0`, `rusRetained_toState`, `rusRetained_prob`, `rusRetained_bddSeqSimStep`, `rus_termPathProb`, `rus_cumTermProb`, `rus_postMeasure_eq_not` (`RusExample.lean`) |
