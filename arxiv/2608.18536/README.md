# Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun,
*Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*,
`arXiv:2608.18536v1`.

## Source & Attribution

- **Title**: *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
- **Author(s)**: Emile Anand, Elia Gorokhovsky, Jennifer Hritz, Jingtong Sun
- **Copyright**: Copyright © 2026 Emile Anand, Elia Gorokhovsky, Jennifer Hritz, Jingtong Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18536 (`arXiv:2608.18536v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and
appendix results of `arXiv:2608.18536v1` are formalized inside `namespace Papers.arxiv_2608_18536`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms or conditional hypotheses.

## Headline Theorems

| Source Item | Lean Declaration | Module |
|---|---|---|
| Theorem 1.1 [Informal] (Sec. 1.2) | `randomMatchingCircuit_asymptotic_good_code` | `MainTheorems.lean` |
| Theorem 1.2 (`theorem: main`, Sec. 1.2) | `randomMatchingCircuit_good_stabilizer_code` | `MainTheorems.lean` |
| Corollary 1.3 (`cor:CNOTs-main`, Sec. 1.2 & Sec. 2.1) | `cnotTwirlCircuit_code_distance`, `cyclicCnotTwirlCircuit_code_distance`, `symmetrizedEntanglingCircuit_code_distance`, `cyclicSymmetrizedEntanglingCircuit_code_distance`, `cnotTwirlCircuit_good_stabilizer_code`, `cyclicCnotTwirlCircuit_good_stabilizer_code`, `symmetrizedEntanglingCircuit_good_stabilizer_code`, `cyclicSymmetrizedEntanglingCircuit_good_stabilizer_code` | `TwirlCorollaries.lean` |
| Remark 2.1 (`rmk:cyclic-local-twirl`, Sec. 2.1) | `universalityConditions_cyclicCnotTwirlDist`, `universalityConditions_cyclicSymmetrizedEntanglingTwirlDist` | `TwirlEnsembles.lean` |
| Lemma 2.2 (`lem:K'-reversible`, Sec. 2.2) | `isReversibleTwoBitKernel_twoBitKernelFromDist` | `TwoBitKernel.lean` |
| Theorem 2.3 (`thm:main-formal`, Sec. 2.3) | `randomMatchingCircuit_code_distance_universality` | `MainTheorems.lean` |
| Lemma 3.2 (`lem:stationary`, Sec. 3) | `stringStatDist_mul_stringChainKernel_comm`, `weightStatDist_mul_weightChainKernel_comm`, `sum_weightStatDist_mul_weightChainStepProb`, `isIrreducible_nonzeroStringChainMarkovKernel`, `isAperiodic_nonzeroStringChainMarkovKernel`, `isIrreducible_nonzeroWeightChainMarkovKernel`, `isAperiodic_nonzeroWeightChainMarkovKernel`, `isReversible_weightChainMarkovKernel` | `ChainStationary.lean` |
| Lemma 3.3 (`lem:bound-from-stationarity`, Sec. 3) | `weightChainStepProb_le_of_near_three_quarters`, `weightChainLeProb_le_of_near_three_quarters`, `weightChainStepProb_le_stat_add_hittingTail`, `weightChainLeProb_le_entropy_add_hittingTail` | `StationaryTail.lean` |
| Theorem 3.4 (`thm:markov-chain-main`, Sec. 3) | `weightChain_main_bounds`, `weightChainStepProb_le_of_log_le`, `weightChainLeProb_le_of_log_le` | `HittingTimeHigh.lean` |
| Lemma 3.5 (`lem:hoeffding`, Sec. 3.1) | `martingale_azuma_hoeffding_upper`, `martingale_azuma_hoeffding_lower` | `ExpectedDrift.lean` |
| Lemma 3.6 (`lem:hoeffding-for-weight`, Sec. 3.1) | `weightChainMarkovKernel_upper_tail`, `weightChainMarkovKernel_lower_tail` | `MatchingMartingale.lean` |
| Lemma 3.7 (`lem:expected-drift`, Sec. 3.1) | `oneStepExpectedWeight_sub_eq`, `n_mul_driftPoly_le_oneStepExpectedWeight`, `oneStepExpectedWeight_le_n_mul_driftPoly_add_one` | `ExpectedDrift.lean` |
| Lemma 3.8 (`lem:large-jumps`, Sec. 3.2) | `weightChainMarkovKernel_low_weight_jump_le`, `sum_weightChainKernel_le_of_low_weight` | `LowWeightJump.lean` |
| Lemma 3.9 (`lem:escape-time`, Sec. 3.2) | `weightChainHittingTail_escape_le` | `EscapeTime.lean` |
| Proposition 3.1 (`prop:hitting-from-below`, Sec. 3.2) | `weightChainHittingTail_highWeight_le` | `HittingTimeLow.lean` |
| Lemma 3.10 (`lem:contraction`, Sec. 3.3) | `weightChainMarkovKernel_contraction_le` | `HittingTimeNarrow.lean` |
| Lemma 3.11 (`lem:hitting-time-narrow`, Sec. 3.3) | `weightChainHittingTail_nearStationary_highWeight_le` | `HittingTimeNarrow.lean` |
| Lemma 3.12 (`lem:rare-downcross`, Sec. 3.3) | `weightChainMarkovKernel_downcross_le` | `HittingTimeNarrow.lean` |
| Proposition 3.2 (`prop:hitting-time`, Sec. 3.3) | `weightChainHittingTail_nearStationary_le` | `HittingTimeHigh.lean` |
| Proposition A.1 (`prop: a1` / `"BF_II1_proof"`, Sec. 1.1 & App. A.1) | `hasCodeDistanceAtLeast_iff_trace_eq_zero` | `CodeDistance.lean` |
| Proposition A.2 (`prop: light-cone`, Sec. 1.3 & App. A.2) | `lightCone_gate_count_lower_bound`, `lightCone_asymptotic_lower_bound` | `LightCone.lean` |
| Intended-domain non-vacuity witness | `exists_good_stabilizer_code_parameters` | `TwirlCorollaries.lean` |

## Section-to-Module Mapping

- **Pauli strings, Clifford group, and stabilizer code distance (Section 1.1, Section 2 & Appendix A.1)**:
  - `Defs.lean`: two-bit stationary measure `twoBitStatDist`, reversible kernel structure `IsReversibleTwoBitKernel`, single- and $n$-qubit Pauli operators `singlePauli` and `pauliString`, Clifford predicates `IsCliffordSingle` and `IsClifford`, projective unitary / Clifford groups `ProjectiveUnitary` and `ProjectiveClifford1`, `IsEntanglingGate2`, and Definition 2.1 (`UniversalityConditions`).
  - `PauliOps.lean`: Hilbert–Schmidt orthogonality and completeness of $n$-qubit Pauli strings, plus Hadamard, phase, CNOT, SWAP, and cyclic twirl $R = HS$ identities.
  - `CliffordGroup.lean`: signed Pauli-index action of Clifford conjugation, entangling two-qubit Clifford characterization `IsEntanglingClifford2`, and non-product dichotomy.
  - `SkolemNoether.lean`: explicit $2 \times 2$ Skolem–Noether theorem proving equivalence of projective non-product gates `IsEntanglingGate2` and `IsEntanglingClifford2`.
  - `SingleClifford.lean`: exact $24$-element parameterization `Fin 6 × Fin 4 ≃ ProjectiveClifford1` (`card_projectiveClifford1`).
  - `CodeDistance.lean`: logical-ancilla computational basis encoding, Knill–Laflamme distance predicate `HasCodeDistanceAtLeast`, and Appendix A.1 Proposition A.1 (`hasCodeDistanceAtLeast_iff_trace_eq_zero`).
- **Random-matching circuits, twirled ensembles, and second-moment reduction (Sections 2.1–2.2)**:
  - `CircuitEnsemble.lean`: ordered perfect matchings `matchingLayerMatrix`, random matching layers `randomMatchingLayerDist` (Definition 2.2), and depth-$T$ random-matching circuits `randomMatchingCircuitDist` (Eq. `(equation: encoder)`).
  - `TwirlEnsembles.lean`: `cnotTwirlDist` (Definition 2.3), `cyclicCnotTwirlDist` (Remark 2.1), `symmetrizedEntanglingTwirlDist` (Section 1.2), explicit Figure 2 circuit decomposition `TwirledCircuitSample` with $(n / 2) T$ two-qubit gates and $2 n T$ single-qubit Clifford gates (`twirledCircuitSamplePMF_map_evalMatrix`), and proofs of `UniversalityConditions`.
  - `SecondMoment.lean`: $2$-fold Pauli tensor basis and second-moment superoperator `secondMomentOp` (Definition 2.4).
  - `LocalTwirl.lean`: single-qubit Clifford twirl identity (Eq. `(eq:one-qubit-twirl)`) and binary-support invariant subspace $E_x$.
  - `TwoBitKernel.lean`: two-bit transition kernel `twoBitKernelFromDist` and Lemma 2.2 (`isReversibleTwoBitKernel_twoBitKernelFromDist`).
  - `TwirlInvariance.lean`, `SecondMomentChain.lean`, `PauliKernel.lean`: invariance of $E_x$ under matching layers, reduction to `stringChainStepProb`, and trace-overlap kernel identity.
- **Birth-and-death Markov chain, stationarity, and concentration (Sections 3–3.1)**:
  - `ChainDefs.lean`, `ChainLumpability.lean`, `ChainStationary.lean`: Algorithms 1 and 2 (`stringChainKernel`, `weightChainKernel`), Remark 3.1 symmetry, lumpability, `ProbabilityTheory.Kernel` lifts, and Lemma 3.2 (reversibility, stationarity, `Kernel.IsIrreducible`, and `Kernel.IsAperiodic` on nonzero states).
  - `StationaryTail.lean`: Lemma 3.3 (`weightChainStepProb_le_of_near_three_quarters`, `weightChainLeProb_le_of_near_three_quarters`, `weightChainStepProb_le_stat_add_hittingTail`, `weightChainLeProb_le_entropy_add_hittingTail`) via Stirling bounds, $q$-ary entropy `Real.qaryEntropyBase`, and stopping-time strong Markov decomposition.
  - `ExpectedDrift.lean`: Lemma 3.5 (`martingale_azuma_hoeffding_upper`, `martingale_azuma_hoeffding_lower`) and Lemma 3.7 (`oneStepExpectedWeight_sub_eq`, `n_mul_driftPoly_le_oneStepExpectedWeight`, `oneStepExpectedWeight_le_n_mul_driftPoly_add_one`).
  - `StepExposure.lean`, `MatchingMartingale.lean`: sequential pair-exposure Doob martingale, matching-switch coupling ($|D_k| \le 4$), and Lemma 3.6 (`weightChainMarkovKernel_upper_tail`, `weightChainMarkovKernel_lower_tail`).
- **Multi-scale hitting times and Theorem 3.4 (Sections 3.2–3.3)**:
  - `LowWeightJump.lean`, `EscapePotential.lean`, `EscapeTime.lean`: Lemma 3.8 (`weightChainMarkovKernel_low_weight_jump_le`, `sum_weightChainKernel_le_of_low_weight`), exponential escape supermartingale, and Lemma 3.9 (`weightChainHittingTail_escape_le`).
  - `HittingTimeLow.lean`: Proposition 3.1 (`weightChainHittingTail_highWeight_le`) via reversible Markov chain time-reversal duality (`Kernel.tfae_isReversible_revPrefix`).
  - `HittingTimeNarrow.lean`, `HittingTimeHigh.lean`: Lemmas 3.10–3.12 (`weightChainMarkovKernel_contraction_le`, `weightChainHittingTail_nearStationary_highWeight_le`, `weightChainMarkovKernel_downcross_le`), Proposition 3.2 (`weightChainHittingTail_nearStationary_le`), and Theorem 3.4 (`weightChainStepProb_le_of_log_le`, `weightChainLeProb_le_of_log_le`).
- **Light-cone gate lower bound and main stabilizer-code theorems (Sections 1.2–1.3, 2.3 & Appendix A.2)**:
  - `SparseMatching.lean`, `LightCone.lean`: sparse $B_r$-gate random-matching circuits, forward light cones `circuitLightCone`, Pauli conjugation support containment, and Proposition A.2 (`lightCone_gate_count_lower_bound`, `lightCone_asymptotic_lower_bound`).
  - `MainTheorems.lean`: Equation `(eq:code-prob)` union bound and fiber counting, Theorem 2.3 (`randomMatchingCircuit_code_distance_universality`), Theorem 1.2 (`randomMatchingCircuit_good_stabilizer_code`), and Section 1.2 Theorem 1.1 [Informal] rate–distance tradeoff theorem (`randomMatchingCircuit_asymptotic_good_code`).
  - `TwirlCorollaries.lean`: Corollary 1.3 (`cnotTwirlCircuit_code_distance`, `cyclicCnotTwirlCircuit_code_distance`, `symmetrizedEntanglingCircuit_code_distance`, `cyclicSymmetrizedEntanglingCircuit_code_distance`, `cnotTwirlCircuit_good_stabilizer_code`, `cyclicCnotTwirlCircuit_good_stabilizer_code`, `symmetrizedEntanglingCircuit_good_stabilizer_code`, `cyclicSymmetrizedEntanglingCircuit_good_stabilizer_code`) with explicit $O(n \log n)$ gate-count bounds, plus `exists_good_stabilizer_code_parameters`.
