# $\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A `sorry`-free Lean 4 (`v4.36.0`) formalization of all 30 compiled theorems, lemmas,
propositions, corollaries, facts, and claims in Daniel Grier, Jackson Morris, and Kewen Wu,
*"$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)"* (`arXiv:2601.03243`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2601_03243`.

## Source & Attribution

- **Title**: *$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)*
- **Author(s)**: Daniel Grier, Jackson Morris, Kewen Wu
- **Copyright**: Copyright © 2026 Daniel Grier, Jackson Morris, Kewen Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03243 (`arXiv:2601.03243v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 30 compiled claims — including the cited results used internally (exact amplitude amplification
via Grover/Brassard–Høyer–Mosca–Tapp, modular deterministic hashing, polylogarithmic symmetric
functions in $\mathsf{AC}^0$, the Moran / Brustmann–Wegener characterization of
$\mathsf{Sym}\mathsf{AC}^0$, Muroga's integer-weight theorem for linear threshold functions,
and Smolensky's $\mathsf{Maj} \notin \mathsf{AC}^0[p]$ separation from `CslibFrontier`) — are
proved unconditionally under standard Lean axioms with zero custom axioms and zero `sorry`.

## Claim Coverage

Every numbered theorem, lemma, corollary, fact, and claim compiled in `main.tex` (lines 1–1055) is
formalized 1-to-1 inside `namespace Papers.arxiv_2601_03243` and re-exported by
`Papers/arxiv_2601_03243.lean`:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2601_03243.*`) | Module |
| :--- | :--- | :--- |
| Theorem `thm:intro_sep_thm` (`L125`) | `thm_intro_sep_thm` | `Separation.lean` |
| Theorem `thm:poly_copies` (`L133`) | `thm_poly_copies` | `Separation.lean` |
| Corollary `cor:qac0_exact_intro` (`L141`) | `cor_qac0_exact_intro` | `ExactQAC.lean` |
| Corollary `cor:qtc0_exact_intro` (`L144`) | `cor_qtc0_exact_intro` | `QTCCollapse.lean` |
| Theorem `thm:exact_w` (`L155`) | `thm_exact_w` | `WStateTest.lean` |
| Theorem `thm:symac0` (`L247`) | `thm_symac0` | `SymmetricAC0.lean` |
| Theorem `thm:flag_grover` (`L400`) | `thm_flag_grover` | `AmplitudeAmp.lean` |
| Corollary `cor:exact_qac0` (`L411`) | `cor_exact_qac0` | `ExactQAC.lean` |
| Corollary `cor:exact_qtc0` (`L414`) | `cor_exact_qtc0`, `exact_qtc_nekomata` | `QTCCollapse.lean`, `QTCNekomata.lean` |
| Corollary `cor:poly-log-fan` (`L459`) | `cor_poly_log_fan` | `ExactQAC.lean` |
| Lemma `lem:polylog_threshold_in_qac0` (`L479`) | `lem_polylog_threshold_in_qac0` | `SymmetricAC0.lean` |
| Fact `fct:mod_det_hash` (`L487`) | `fct_mod_det_hash` | `ModHash.lean` |
| Fact `fct:polylog_sym_in_ac0_polylog` (`L520`) | `fct_polylog_sym_in_ac0_polylog` | `SymmetricAC0.lean` |
| Theorem `thm:symAC0characterization` (`L536`) | `thm_symAC0characterization` | `ModHash.lean` |
| Corollary `cor:sym_ac0_in_qac0` (`L543`) | `cor_sym_ac0_in_qac0` | `SymmetricAC0.lean` |
| Theorem `thm:exact_w_1` (`L574`) | `thm_exact_w_1` | `WStateTest.lean` |
| Lemma `lem:w_test` (`L603`) | `lem_w_test` | `WStateTest.lean` |
| Corollary `cor:general_w_test` (`L644`) | `cor_general_w_test` | `WStateTest.lean` |
| Theorem `thm:qac0_copy_sym` (`L661`) | `thm_qac0_copy_sym` | `CopyLift.lean` |
| Theorem `thm:tc0_in_qac0_copy` (`L676`) | `thm_tc0_in_qac0_copy` | `Separation.lean` |
| Lemma `lem:copy_lift` (`L700`) | `lem_copy_lift`, `lem_copy_lift_exact` | `CopyLift.lean` |
| Corollary `cor:tc_0_copy_in_qac0` (`L715`) | `cor_tc_0_copy_in_qac0` | `Separation.lean` |
| Theorem `thm:qac0_sep` (`L724`) | `thm_qac0_sep` | `Separation.lean` |
| Theorem `thm:junta_needs_fanout` (`L845`) | `thm_junta_needs_fanout` | `IndexingFanout.lean` |
| Corollary `cor:indexing_needs_fanout` (`L860`) | `cor_indexing_needs_fanout` | `IndexingFanout.lean` |
| Theorem `thm:parallel_rep_trunc` (`L887`) | `thm_parallel_rep_trunc` | `TruncParallelRep.lean` |
| Claim `clm:thm:parallel_rep_trunc_1` (`L910`) | `clm_parallel_rep_trunc_1` | `TruncParallelRepTest.lean` |
| Claim `clm:thm:parallel_rep_trunc_2` (`L960`) | `clm_parallel_rep_trunc_2` | `TruncParallelRepDist.lean` |
| Corollary `cor:parallel_rep_trunc` (`L1001`) | `cor_parallel_rep_trunc` | `CopyComplexity.lean` |
| Appendix C.2 Theorem (`L1021–L1028`) | `thm_probabilistic_parity` | `ProbabilisticParity.lean` |

Remark `rmk:PRU-in-QAC0` (`main.tex:469–471`) is an informal bibliographic remark citing external
literature on pseudorandom unitaries in connection with `cor:exact_qac0` and `cor:exact_qtc0`, and
contains no formal claim.

## Architecture & Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:
- **Quantum circuits & states**: `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit, ket, measureProb, unitaryEquiv}` extended with a disjoint-layer `LayeredCircuit` model (`LayeredCircuit.lean`, `Defs.lean`) defining `QACGateSet`, `QTCGateSet`, `QNCwfGateSet`, `QNCGateSet`, `EQAC0`, `BQAC0`, `EQTC0`, `BQTC0`, `EQNC0_wf`, `BQAC0_comp_NC0`, and `IsNekomata`.
- **Classical circuit complexity**: `Cslib.Circuits.{Circuit, Formula, Signature, Interpretation}`, `Cslib.Circuits.Boolean.{AC0, ACC0, TC0, AC0Mod, Threshold, Majority, Mod, Razborov, Smolensky}`, `Cslib.BitString`, and `PolynomiallyBounded`.
- **Probability & concentration**: `Cslib.Probability.PMF.{uniform_abs_sum_div_sub_expect_ge_le, card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le}` for Appendix C.2 probabilistic parity.

### Module Structure

1. **Foundations & Quantum Gadgets**: `LayeredCircuit.lean`, `Defs.lean`, `Gadgets.lean`, `CleanCombinators.lean`, `NekomataParity.lean`, `GateSimulation.lean`, `QNCwfGates.lean`.
2. **Exact Amplitude Amplification & Nekomatas (§3, App. A)**: `AmplitudeAmp.lean`, `BaseQACNekomata.lean`, `ExactQAC.lean`, `QTCFourier.lean`, `QTCNekomataBase.lean`, `QTCNekomata.lean`, `QTCCollapse.lean`.
3. **Polylogarithmic Thresholds & $\mathsf{Sym}\mathsf{AC}^0 \subseteq \mathsf{EQAC}^0$ (§3.1–§3.2)**: `ModHash.lean`, `SymmetricAC0.lean`.
4. **Exact $|W\rangle$ State Preparation & Hamming Weight Tests (§4.1)**: `ExactWeight.lean`, `WStateTest.lean`.
5. **Copy-Lifted $\mathsf{TC}^0$ in $\mathsf{QAC}^0$ & Classical Separations (§4.2)**: `Muroga.lean`, `TC0FanIn.lean`, `CopyCompose.lean`, `CopyLift.lean`, `Separation.lean`.
6. **Indexing Fan-Out Lower Bound (App. B)**: `IndexingFanout.lean`.
7. **Truncated Parallel Repetition & Probabilistic Parity (App. C)**: `TruncParallelRepTest.lean`, `TruncParallelRepDist.lean`, `TruncParallelRep.lean`, `CopyComplexity.lean`, `ProbabilisticParity.lean`.
8. **Root Umbrella & Non-Vacuity Witnesses**: `Papers/arxiv_2601_03243.lean`.
