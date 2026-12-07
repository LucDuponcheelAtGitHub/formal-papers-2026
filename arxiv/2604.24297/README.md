# Exhaustive and Feasible Parametrisation with Applications to the Travelling Salesperson Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, lemmas, corollaries, and quantum
circuit constructions from Marvin Schwiering, Timo Ziegler, Lennart Binkowski, and Benjamin
Sambale, *"Exhaustive and feasible parametrisation with applications to the travelling salesperson
problem"* (`arXiv:2604.24297`).

## Source & Attribution

- **Title**: *Exhaustive and feasible parametrisation with applications to the travelling salesperson problem*
- **Author(s)**: Marvin Schwiering, Timo Ziegler, Lennart Binkowski, Benjamin Sambale
- **Copyright**: Copyright © 2026 Marvin Schwiering, Timo Ziegler, Lennart Binkowski, Benjamin Sambale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24297 (`arXiv:2604.24297v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all analytical definitions, group-theoretic results, unitary circuit
constructions, and architecture connectivity proofs in Sections 3–5 and the Appendix of
`arXiv:2604.24297` unconditionally under standard Lean axioms, built directly on the quantum
register and gate-level circuit carriers of `CslibFrontier` (`Cslib.Quantum.Qubits`, `Gate`,
`PlacedGate`, `Circuit`, `ket`, `unitaryEquiv`, `measureProb`) and `Mathlib` (`Equiv.Perm`,
`MulAction`, `NormedSpace.exp`, `SimpleGraph`, `Matrix.unitaryGroup`).

The empirical numerical optimization experiments in Section 5.3 (`main.tex:752-791`, comparing
COBYLA optimization trajectories on a 9-city TSP instance using the Orkan simulator) are outside
the scope of formal proof; however, the analytical circuit-length equality noted in Section 5.3
(`main.tex:761-762`) is formally proved in `binaryInsertion_totalSwaps`.

## Module Guide

All declarations live in `namespace Papers.arxiv_2604_24297` and are re-exported by
`Papers/arxiv_2604_24297.lean`:

- **`Papers/arxiv_2604_24297/Defs.lean`** — Feasible subspaces (`feasibleSubspace`), Definitions
  1–3 (`IsExhaustivelyParametrised`, `IsFeasibilityRespecting`, `IsGeneratingSequence`), diagonal
  objective Hamiltonians (`objectiveHamiltonian`), optimal-parameter reachability
  (`IsExhaustivelyParametrised.exists_optimal_params`), and the cardinality lower bound
  `IsGeneratingSequence.card_le_two_pow` (`|G| ≤ 2^d`).
- **`Papers/arxiv_2604_24297/Pipeline.lean`** — Equation (2) for exponentials of involutions in
  general complex Banach algebras (`exp_neg_I_smul_of_sq_eq_one`) and complex matrices
  (`matrix_exp_neg_I_smul_of_sq_eq_one`), `expInvolution` and its periodicity properties,
  `canonicalExtension`, `pauliXPrep`, `pipelineUnitary`, and **Theorem 4** (`main_theorem`,
  `main_theorem_canonical`).
- **`Papers/arxiv_2604_24297/BubbleSort.lean`** — Adjacency transpositions (`adjTransposition`),
  symmetric group embeddings (`embedPermCastSucc`, `embedPermSucc`), the bubble sort generating
  sequence `Δ_n` (`bubbleSortSeq`, length `n (n - 1) / 2`) and its shifted-inductive variant
  (`bubbleSortSeqInductive`), and the inversion-number optimality lower bound of Footnote 3
  (`adjTransposition_generatingSequence_length_ge`).
- **`Papers/arxiv_2604_24297/BinaryInsertion.lean`** — Binary shift involutions `π_ℓ`
  (`binaryShiftPerm`), disjoint transposition factorization (`binaryShiftPerm_eq_prod_swaps`),
  Equation (6) and **Lemma 6** (`appending_lemma`), the binary insertion sequence `Ξ_n`
  (`binaryInsertionSeq`, length `binaryInsertionLen n = ∑_{i = 2}^n ⌈log₂ i⌉`), asymptotic
  optimality (`log2_factorial_le_binaryInsertionLen`, `binaryInsertionLen_le_log2_factorial_add`),
  and total swap count parity (`binaryInsertion_totalSwaps`).
- **`Papers/arxiv_2604_24297/AncillaCircuit.lean`** — Gate-level `RX`, `SWAP`, and Fredkin
  (`CSWAP`) gates (`gateRX`, `gateSwap`, `gateFredkin`), controlled-ancilla unitaries
  (`controlledAncilla`), the Figure 3 1-ancilla exponentiation identity
  (`ancilla_exp_involution_identity`, `ancillaExpCircuit_eval`), `pauliXPrepCircuit`, and the
  Figure 4 star-augmented nearest-neighbour connectivity graph (`starAugmentedChain`,
  `RespectsArch`).
- **`Papers/arxiv_2604_24297/Tsp.lean`** — Row-major and column-major layouts (`rowMajorEquiv`,
  `colMajorEquiv`), generic `n`-subregister encodings (`encodePerm`, `subregisterFeasible`),
  sharply transitive `S_n`-action (`subregisterMulAction`, `subregisterMulAction_isPretransitive`)
  and unitary swap representations (`subregisterRep`, Equations 5 and 8), twofold one-hot (`n²`)
  and compact binary (`n ⌈log₂ n⌉`) characterizations (`oneHotFeasible_iff_permMatrix`,
  `binaryFeasible_iff_perm`, `hammingWeight_oneHot_id`), and exact TSP quadratic objectives
  (`oneHotObjective_encodePerm`, `reducedOneHotObjective_encodePerm`).
- **`Papers/arxiv_2604_24297/TspCircuits.lean`** — Gate-level 1-ancilla pipeline compiler
  (`ancillaPipelineCircuit`, `ancillaPipelineCircuit_exhaustive_and_feasible`,
  `ancillaPipelineCircuit_respectsArch`), **Corollary 5**
  (`corollary_exhaustive_bubble_sort_circuit_generic`,
  `corollary_exhaustive_bubble_sort_circuit_oneHot`,
  `corollary_exhaustive_bubble_sort_circuit_binary`), **Corollary 7**
  (`corollary_exhaustive_binary_insertion_circuit_generic`,
  `corollary_exhaustive_binary_insertion_circuit_oneHot`,
  `corollary_exhaustive_binary_insertion_circuit_binary`,
  `corollary_exhaustive_binary_insertion_circuit_binary_reduced`), optimal-tour reachability
  (`tsp_optimal_tour_reachable_reduced_bubbleSort`, `tsp_optimal_tour_reachable_binaryInsertion`),
  and concrete `n = 4` non-vacuity witnesses (`nonvacuity_bubbleSort_tsp4`,
  `nonvacuity_binaryInsertion_tsp4`).

## Source-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_24297` |
| :--- | :--- |
| One-hot `n²`-encoding & objective (`main.tex:286-299`) | `oneHotCityEnc`, `oneHotFeasible`, `oneHotFeasible_iff_permMatrix`, `oneHotObjective_encodePerm` |
| Compact `n ⌈log₂ n⌉`-encoding (`main.tex:301-310, 328`) | `binaryCityEnc`, `decodeBinary_binaryCityEnc`, `binaryFeasible`, `binaryFeasible_iff_perm` |
| City-reduced `(n - 1)²` objective (`main.tex:311-319`) | `reducedOneHotObjective`, `reducedOneHotObjective_encodePerm` |
| Definition 1 (`main.tex:494-498`) | `IsExhaustivelyParametrised`, `IsExhaustivelyParametrised.exists_optimal_params` |
| Definition 2 (`main.tex:506-510`) | `IsFeasibilityRespecting`, `isFeasibilityRespecting_iff_mem_feasibleSubspace` |
| Definition 3 (`main.tex:514-518`) | `seqProd`, `IsGeneratingSequence`, `IsGeneratingSequence.card_le_two_pow` |
| Equation (2) (`main.tex:532-536`) | `exp_neg_I_smul_of_sq_eq_one`, `matrix_exp_neg_I_smul_of_sq_eq_one`, `expInvolution_coe` |
| Theorem 4 (`main.tex:540-564`) | `main_theorem`, `main_theorem_canonical` |
| Figure 3 ancilla identity (`main.tex:579, 611-621`) | `ancilla_exp_involution_identity`, `ancillaExpCircuit_eval`, `ancillaPipelineCircuit_eval` |
| Equations (3)–(4) (`main.tex:624-632`) | `bubbleSortSeq`, `bubbleSortSeq_isInvolution`, `bubbleSortSeq_isGeneratingSequence` |
| Equation (5) (`main.tex:644, 649`) | `subregisterSwapCircuit_matrix`, `subregisterFredkinCircuit_matrix` |
| Figure 4 connectivity (`main.tex:647-687`) | `colMajorEquiv`, `starAugmentedChain`, `RespectsArch`, `subregisterFredkinCircuit_colMajor_adj_respectsArch` |
| Corollary 5 (`main.tex:689-691`) | `corollary_exhaustive_bubble_sort_circuit_generic`, `corollary_exhaustive_bubble_sort_circuit_oneHot`, `corollary_exhaustive_bubble_sort_circuit_binary` |
| Footnote 3 optimality (`main.tex:696-700`) | `invCount`, `adjTransposition_generatingSequence_length_ge` |
| Shifted-inductive bubble sort (`main.tex:704`) | `embedPermSucc`, `bubbleSortSeqInductive`, `bubbleSortSeqInductive_isGeneratingSequence` |
| Lemma 6 & Appendix (`main.tex:708-725, 824-866`) | `binaryShiftPerm`, `binaryShift_claim`, `appending_lemma` |
| Binary insertion sequence `Ξ_n` & Eq. (7) (`main.tex:729-735`) | `binaryInsertionLen`, `binaryInsertionSeq`, `binaryInsertionSeq_isGeneratingSequence`, `log2_factorial_le_binaryInsertionLen`, `binaryInsertionLen_le_log2_factorial_add` |
| Equation (8) (`main.tex:738-743`) | `binaryShiftPerm_eq_prod_swaps`, `binaryShiftSwapCircuit_matrix`, `binaryShiftFredkinCircuit_matrix` |
| Corollary 7 (`main.tex:747-749`) | `corollary_exhaustive_binary_insertion_circuit_generic`, `corollary_exhaustive_binary_insertion_circuit_oneHot`, `corollary_exhaustive_binary_insertion_circuit_binary` |
| Equal total swap count (`main.tex:761-762`) | `sum_binaryShiftCount`, `binaryInsertion_totalSwaps` |

## Formalization Notes

- **Sign in the `π`-shift remark (`main.tex:572`, `arXiv:2604.24297`):** The prose remark
  following Theorem 4 writes $e^{-i (\theta + \pi) H_i} = e^{-i \theta H_i} = -e^{i \theta H_i}$
  for an involution $H_i$ ($H_i^2 = 1$). Because $\cos(\theta + \pi) = -\cos(\theta)$ and
  $\sin(\theta + \pi) = -\sin(\theta)$, the exact matrix identity is $\pi$-antiperiodicity:
  $e^{-i (\theta + \pi) H_i} = -e^{-i \theta H_i}$. This global phase factor of $-1$ leaves all
  measurement probabilities invariant, so the paper's conclusion that parameters $\theta_i$ may
  be restricted to $[0, \pi)$ still holds; the literal sign equality is refuted by
  `Papers.arxiv_2604_24297.expInvolution_add_pi_ne_self_counterexample` (using $H = I$ on $1$
  qubit at $\theta = 0$, where $e^{-i\pi I} = -I \neq I$), and the corrected identity is proved in
  `Papers.arxiv_2604_24297.expInvolution_add_pi_coe`.

## Encoding Conventions

- Cities and time slots are indexed by `Fin n` (`0, …, n - 1`), so `binaryCityEnc n` encodes city
  `u : Fin n` as the `⌈log₂ n⌉`-bit binary representation of `u.val` (matching `main.tex:597, 756`,
  where e.g. $n = 8$ uses $8 \lceil\log_2 8\rceil = 24$ qubits).
- In `TspInstance n`, complete digraphs $K_n$ are loopless (`main.tex:281`), so `tourCost` and
  `oneHotObjective` evaluate to `0` for `n ≤ 1`.
