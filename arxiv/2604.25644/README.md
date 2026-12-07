# Efficient Complex-Valued State Preparation on Bucket Brigade QRAM (`arXiv:2604.25644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Efficient Complex-Valued State Preparation on Bucket Brigade QRAM*
by Alessandro Berti and Francesco Ghisoni (`arXiv:2604.25644v1`). Every definition, lemma,
proposition, theorem, corollary, algorithm, precision bound, scaling table, and numerical example
from the paper is formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, built directly on canonical `Mathlib` and
`CslibFrontier` (`Cslib.Quantum` and `Cslib.BitString`) quantum-circuit carriers.

## Source & Attribution

- **Title**: *Efficient Complex-Valued State Preparation on Bucket Brigade QRAM*
- **Author(s)**: Alessandro Berti, Francesco Ghisoni
- **Copyright**: Copyright © 2026 Alessandro Berti, Francesco Ghisoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25644v1 (`arXiv:2604.25644v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2604_25644`, exported via
`Papers/arxiv_2604_25644.lean`, and build directly on:

- **`CslibFrontier` (`Cslib.Quantum`, `Cslib.BitString`)**: `Qubits`, `Gate`, `PlacedGate`,
  `Circuit`, `unitaryEquiv`, `ket`, `prodState`, `pauliZ`, `xorQuery`, `queryRegisters`,
  `BitString.equivFin`, `BitString.fstBits`, `BitString.sndBits`.
- **`Mathlib`**: `Matrix.frobeniusSeminormedAddCommGroup`, `Complex.arg`, `Real.arcsin`,
  `Real.Angle`, `finRotate`, `Asymptotics.IsBigO`.

### Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_25644/Encodings.lean` | Basis and amplitude encodings (Definition 2, Definition 3), Frobenius norm equivalence, `R_y` / `P` / `Z` / controlled gates, fixed-point angle decoders, and controlled rotation cascades (Definition 4, Lemma 5). |
| `Papers/arxiv_2604_25644/BBQRAM.lean` | `BBQRAM` memory model, XOR query gate (Definition 6), explicit collision-free pipelined tree routing schedule (`4n + 1` steps), and `O(log_2 N)` / `O(log_2^2 K)` query-time bounds (Lemma 7). |
| `Papers/arxiv_2604_25644/Trees.lean` | Segment tree of squared moduli (Definition 8), heap-indexed precomputed angles (Definition 9, Equation (2)), angle tree (Definition 10), polar decomposition (Equation (5), Equation (6)), complex angle tree (Definition 16), circular distance and nearest-grid fixed-point quantization bounds, and BBQRAM memory layouts (Proposition 11, Proposition 17). |
| `Papers/arxiv_2604_25644/MagnitudePrep.lean` | Unified `(w_θ^t, w_aux^s, v^1, a^k)` QPU register layout, left circular shift (Definition 12), routing-marker invariant (Lemma 13), magnitude preparation without reversible arithmetic (Theorem 14), and real signed specialization (Corollary 15, Algorithm 1). |
| `Papers/arxiv_2604_25644/ComplexPrep.lean` | Two-step complex state preparation (Algorithm 2, Theorem 18), hybrid finite-precision and cascade-synthesis error analysis (Equation (8)), quantitative `(k + π) / 2^t` fixed-point bound (`t ≥ 2`), target-accuracy bit width `t = O(log((k + 1) / η))`, and unified summary (Theorem 1). |
| `Papers/arxiv_2604_25644/Examples.lean` | Section 7 `2 × 4` numerical example (`‖A‖_F = √33`, exact segment tree, `θ_2 = θ_4 = π / 2`, quadrant phases), Table IV resource counts, and concrete non-degenerate witnesses for all exact unitary, fixed-point, and exact-grid circuit theorems. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2604_25644` |
| :--- | :--- |
| Theorem 1 (Informal, L112–116) | `main_state_preparation_summary` |
| Definition 2 (Basis encoding, L167–169) | `basisEncoding`, `norm_basisEncoding` |
| Definition 3 (Amplitude encoding, L171–174) | `amplitudeEncoding`, `matrixAmplitudeEncoding`, `bipartiteMatrixAmplitudeEncoding`, `magnitudeAmplitudeEncoding`, `matrixAmplitudeEncoding_eq_bipartite` |
| Definition 4 (Cascade of controlled rotations, L182–189) | `magnitudeIncrement`, `phaseIncrement`, `fixedPointValue`, `magnitudeDecode`, `phaseDecode`, `cascadeCircuit` |
| Lemma 5 (Cascade equivalence, L191–194) | `cascadeCircuit_eval_ket`, `cascadeCircuit_ry_eval_ket_false`, `cascadeCircuit_phase_eval_ket`, `cascadeCircuit_length`, `cascadeCircuit_depth_isBigO` |
| Definition 6 (BBQRAM query, L219–223) | `BBQRAM`, `bbqramQuery`, `bbqramQuery_eval_ket`, `bbqramQuery_eval_twice`, `bbqramQuery_eval_superposition` |
| Lemma 7 (BBQRAM retrieval cost, L277–279) | `pipelinedRetrievalTime`, `addrArrivalStep_gt_switchConfigStep`, `addrArrivalStep_injective_at_depth`, `addrArrivalStep_lt_busDescentStep`, `bus_schedule_ordered`, `pipelinedRetrievalTime_isBigO_log2`, `magnitudeQueryTime_isBigO_sq_log2`, `complexQueryTime_isBigO_sq_log2` |
| Definition 8 (Segment tree of squared moduli, L287–293) | `segmentTree`, `segmentTree_root`, `segmentTree_leaf`, `segmentTree_parent_eq_add_children`, `segmentTreeNodeCount_eq`, `segmentTreeNodeCount_isBigO` |
| Definition 9 & Equation (2) (Precomputed rotation angle, L357–363) | `heapLevel`, `heapPos`, `segmentTreeLeft`, `segmentTreeRight`, `precomputedAngle`, `ryGate_precomputedAngle_eval_ket_false` |
| Definition 10 (Angle tree, L371–377) | `angleTree`, `angleTreeNodeCount_eq`, `sqrt_segmentTree_mul_cos_half`, `sqrt_segmentTree_mul_sin_half` |
| Proposition 11 (Memory layout for the angle tree, L385–411) | `angleMemoryCell`, `angleTreeBBQRAMWith`, `angleTreeIndexEquiv`, `angle_tree_memory_layout`, `real_signed_memory_layout` |
| Algorithm 1 (Real signed state preparation, L419–445) | `magnitudeIterCircuit`, `magnitudeLoopCircuit`, `realSignStepCircuit`, `realSignedPrepCircuit` |
| Definition 12 (Circular-shift convention, L449–455) | `shiftLeftAddr`, `leftCircularShiftGate`, `leftCircularShiftGate_eval_ket` |
| Lemma 13 (Routing-marker invariant, L457–470) | `initialPrepState`, `routingMarkerState`, `leafMagnitudeState`, `routing_marker_invariant_exact`, `routing_marker_invariant_circuit` |
| Theorem 14 (Magnitude preparation without `U_{2CR}`, L473–479) | `exactMagnitudePrepUnitary`, `magnitude_preparation_exact`, `magnitude_preparation_circuit_exact_grid` |
| Corollary 15 (Real signed data, L507–509) | `exactRealSignedPrepUnitary`, `real_signed_preparation_exact`, `real_signed_preparation_circuit_exact_grid` |
| Definition 16, Equation (5), Equation (6) (Complex angle tree, polar form, L524–536) | `entryPhase`, `entryPhaseModTwoPi`, `polar_decomposition`, `ComplexAngleTree`, `complexAngleTree` |
| Proposition 17 (Memory layout for complex matrices, L590–603) | `complexMemoryCellWith`, `complexAngleTreeBBQRAM`, `complex_memory_layout` |
| Algorithm 2 (Complex state preparation, L685–716) | `phaseEncodingCircuit`, `complexPrepCircuit`, `complexPrepCircuit_length` |
| Theorem 18 (Efficient state preparation for complex matrices, L717–729) | `exactComplexPrepUnitary`, `complex_state_prep_exact`, `complex_state_prep_circuit_exact_grid` |
| Equation (8) (Finite-precision & synthesis error, L741–771) | `circleDist`, `abs_magnitudeDecode_nearestMagnitudeBits_sub_le`, `circleDist_phaseDecode_nearestPhaseBits_le`, `complex_state_prep_hybrid_error_bound`, `complex_state_prep_circuit_fixed_point_bound`, `complex_state_prep_target_accuracy` |
| Table IV & Section 7 Numerical Example (L810–957) | `exampleMatrix`, `exampleMatrix_segmentTree_levels`, `exampleMatrix_exact_angles_and_phases`, `exampleMatrix_complex_prep`, `scaling_table_values` |

## Conventions & Standing Assumptions

- **Matrix dimensions and non-degeneracy**: State-preparation theorems assume `A ≠ 0` (explicitly
  assumed in Section 3.4 of `arXiv:2604.25644v1`) and `1 ≤ m + n` (`K = 2^{m+n} ≥ 2`, matching the
  initial routing-marker state `|0^{k-1}1⟩_a`, the circular shift on `(v, a)`, and angle-tree
  depth `k - 1 ≥ 0`).
- **Fixed-point precision**: Nearest-grid magnitude rounding satisfies `δ_θ ≤ 2^{1-t}` for all
  `θ ∈ [0, π]` whenever `t ≥ 2` (since the largest representable grid value is `4 - 2^{2-t} ≥ 3`,
  matching the `[0, 4)` fixed-point cascade of Figure 1), while nearest-grid phase
  rounding satisfies `δ_φ ≤ π / 2^t` for all `t : ℕ`.
- **Precision bound (Equation (8))**: The paper's first-order estimate
  `‖|Ψ̃⟩ - |0⟩^t|0⟩^t|1⟩|A⟩‖ ≲ k(δ_θ/2 + ε_y) + δ_φ + ε_φ` is proved as an exact inequality `≤`
  in `complex_state_prep_hybrid_error_bound` (and `≤ (k + π) / 2^t` for nearest-grid encoding in
  `complex_state_prep_circuit_fixed_point_bound`).
