# Quantum Sketches, Hashing, and Approximate Nearest Neighbors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Quantum Sketches, Hashing, and Approximate Nearest Neighbors* by Sajjad Hashemian (`arXiv:2602.19259`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) building on `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Quantum Sketches, Hashing, and Approximate Nearest Neighbors*
- **Author(s)**: Sajjad Hashemian
- **Copyright**: Copyright © 2026 Sajjad Hashemian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19259 (`arXiv:2602.19259v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes an information-theoretic barrier against compressing arbitrary $n$-point $c$-approximate nearest neighbor ($c$-ANN) datasets into $O(\log n)$ qubits, even when each query is answered by an arbitrary query-dependent quantum measurement (with ancillas and internal randomness) on a fresh copy of the encoded $m$-qubit state $\rho_P$:

1. **Nayak's QRAC lower bound (`Nayak.lean`)**: Formalizes the full Appendix A information-theoretic proof via classical–quantum mutual information, the chain rule, Holevo's bound, and Fano's inequality, proving $m \ge (1 - h(p)) n$ for every $(n, m, p)$-QRAC with $p \ge 1/2$.
2. **Worst-case Hamming ANN lower bound (`LowerBound.lean`)**: Proves the probabilistic code existence bound (`lem:code`, pairwise Hamming distance $\ge m/4$ for $m \ge 64 \log_2 n$), the forcing lemma (`lem:forcing`), and the $m \ge (1 - h(p)) n = \Omega(n)$ lower bound ruling out $O(\log n)$-qubit sketches already in ambient dimension $d = \Theta(\log n)$ (`thm:main`).
3. **Capacity viewpoint (`Capacity.lean`)**: Connects near-neighbor decision sketches to Vapnik–Chervonenkis shattering and VC dimension (`prop:vc`), proving $m \ge (1 - h(p)) t$ whenever the induced near-neighbor concept class shatters $t$ queries.
4. **Candidate-scanning quantum query bounds (`CandidateSearch.lean`)**: Formalizes Grover's algorithm (`thm:grover`, success probability $\ge 1/2$ in at most $(\pi/4)\sqrt{M/t}$ oracle calls for all $1 \le t \le M$) and the matching BBBV hybrid optimality bound (`thm:bbbv`, $\Omega(\sqrt{M/t})$ oracle calls for arbitrary final POVMs and arbitrary constant success probability $\alpha > 0$, specializing to $\Omega(\sqrt{M})$ at $t = 1$).
5. **Non-vacuity witnesses (`Witnesses.lean`)**: Exhibits concrete intended-domain witnesses jointly inhabiting the hypotheses of all main theorems, including the $(2, 1, (2+\sqrt{2})/4)$-QRAC on one qubit.

## Formalization Map

All declarations live in `namespace Papers.arxiv_2602_19259` and are re-exported from `Papers/arxiv_2602_19259.lean`.

| Paper Item (`main.tex`, `arXiv:2602.19259`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 ($c$-ANN, L138–146) | `Defs.lean` | `minDist`, `IsApproxNearestNeighbor`, `IsApproxNearestNeighborIdx` |
| Definition 2 (Quantum sketch, L151–156) | `Defs.lean` | `QuantumSketch`, `IndexQuantumSketch`, `DecisionQuantumSketch`, `AncillaRandomizedDecoder.toPOVM` |
| Definition 3 (QRAC, L168–170) | `Defs.lean` | `GenQRAC`, `QRAC`, `binaryEntropy` |
| Theorem 1 & Appendix A (`thm:nayak`, L174–181, L484–547) | `Nayak.lean` | `holevoInformation_qrac_le`, `mul_one_sub_binaryEntropy_le_holevoInformation`, `nayak_qrac_lower_bound`, `nayak_qrac_omega_linear` |
| Lemma 1 (`lem:code`, L256–281) | `LowerBound.lean` | `exists_well_separated_code` |
| Lemma 2 (`lem:forcing`, L307–330) | `LowerBound.lean` | `hardPointU`, `hardPointV`, `hardDataset`, `hardQuery`, `forcing_lemma` |
| Theorem 2 (`thm:main`, L333–351) | `LowerBound.lean` | `ann_quantum_sketch_lower_bound`, `ann_quantum_sketch_not_log_qubits`, `swappedPair_index_quantum_sketch_lower_bound` |
| Proposition 1 (`prop:vc`, L375–389) | `Capacity.lean` | `nearIndicator`, `nearConceptClass`, `vc_shattering_quantum_sketch_lower_bound`, `vcDim_quantum_sketch_lower_bound` |
| Definition 4 (`def:candidate`, L406–416) | `CandidateSearch.lean` | `candidateOracleBits`, `candidateSatisfyingCount`, `regPOVM` |
| Theorem 3 (`thm:grover`, L418–434) | `CandidateSearch.lean` | `groverIterations`, `grover_candidate_search`, `grover_candidate_search_on_set` |
| Theorem 4 (`thm:bbbv`, L436–448) | `CandidateSearch.lean` | `bbbv_hybrid_sum_sq_blocks`, `bbbv_candidate_search_povm_lower_bound`, `bbbv_candidate_search_sqrt_lower_bound`, `bbbv_unique_marked_lower_bound` |
| Non-vacuity witnesses | `Witnesses.lean` | `witness_wiesner_two_to_one_qrac`, `witness_ann_sketch_hypotheses`, `witness_vc_shattering_hypotheses`, `witness_candidate_search_hypotheses` |

## Formalization Notes

1. **Point-outputting vs. literal index-outputting decoders (`main.tex:138-156`, `main.tex:296-303`, `main.tex:333-351`, `arXiv:2602.19259`)**:
   Definition 1 (`main.tex:142`) defines $c$-ANN as outputting a dataset **point** $p \in P$, and Lemma 2 (`lem:forcing`, `main.tex:307-330`) proves that on $P_x$ and query $q_i$, the unique valid output point is $u_i$ when $x_i = 0$ and $v_i$ when $x_i = 1$. Definition 2 (`main.tex:155`) instead phrases the sketch decoder as outputting an **index** in $[n]$ interpreted as the returned dataset point, and the proof of Theorem 2 (`main.tex:347`) infers $x_i$ from that output. Under the literal fixed-order tuple $P_x = (p_1, \dots, p_n)$ of `main.tex:296-303`, however, the unique valid $c$-ANN index for query $q_i$ is always $j = i$ independently of $x$ (`forcing_lemma_idx`), so an index-only decoder cannot be forced to reveal $x_i$ without returning point coordinates or varying the point-to-index assignment.
   - `Papers.arxiv_2602_19259.indexOnlySketch_zero_qubits_counterexample` formalizes this discrepancy as a compiling theorem under standard Lean axioms: for every $n \ge 1$, $c \ge 1$, $p \in (1/2, 1]$, and code $C$ satisfying Lemma 1 and $m/4 \ge c + 1$, a $0$-qubit `IndexQuantumSketch` succeeds on `(hardPoint C, hardQuery C)` with probability $1 \ge p$, while $(1 - h(p)) n > 0$.
   - `Papers.arxiv_2602_19259.ann_quantum_sketch_lower_bound` and `Papers.arxiv_2602_19259.ann_quantum_sketch_not_log_qubits` formalize Theorem 2 on the paper's exact dataset family $\{P_x\}$ for point-outputting sketches (`QuantumSketch`, matching Definition 1 and Lemma 2).
   - `Papers.arxiv_2602_19259.swappedPair_index_quantum_sketch_lower_bound` establishes the matching $m \ge (1 - h(p)) n$ lower bound under the literal index-outputting interface (`IndexQuantumSketch`) via the $2n$-point swapped-pair family `swappedPairDataset`, which places $(u_i, v_i)$ vs. $(v_i, u_i)$ at indices $(2i, 2i+1)$.

2. **Binary channel symmetry in Appendix A (`main.tex:525-528`)**:
   Appendix A notes that $(X_i, G_i)$ conditioned on $X_{<i} = a$ is a binary symmetric channel when bounding $H(X_i \mid G_i, X_{<i} = a) \le h(p)$. Although a general decoding measurement need not have equal error probabilities for $X_i = 0$ and $X_i = 1$, the entropy bound $H(X_i \mid G_i, X_{<i} = a) \le h(p)$ holds without symmetry by binary Fano's inequality (`Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb`), which `Nayak.lean` applies directly.

3. **Ancillas and internal randomness (`main.tex:154-155`)**:
   `AncillaRandomizedDecoder.toPOVM` and `AncillaRandomizedDecoder.measureDensity_toPOVM` prove that any decoder using an arbitrary finite ancilla register initialized in a density matrix together with randomized classical postprocessing induces an equivalent single POVM on the $m$-qubit state, so every lower bound proved for POVM decoders applies verbatim to the full model of Definition 2.
