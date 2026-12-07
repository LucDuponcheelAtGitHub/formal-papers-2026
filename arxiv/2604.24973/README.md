# Approximate Sparse State Preparation with the Grover--Rudolph Algorithm (`arXiv:2604.24973`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact and approximate gate-merging results,
overlap estimator exactness, and rigorous multi-layer overlap lower bound from *Approximate Sparse
State Preparation with the Grover--Rudolph Algorithm* (`arXiv:2604.24973v1`). All formalized
theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` and `CslibFrontier` (`Cslib.Quantum`) quantum state and
circuit carriers.

## Source & Attribution

- **Title**: *Approximate Sparse State Preparation with the Grover-Rudolph Algorithm*
- **Author(s)**: Debora Ramacciotti, Martin Steinbach, Bence Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo
- **Copyright**: Copyright © 2026 Debora Ramacciotti, Martin Steinbach, Bence Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24973v1 (`arXiv:2604.24973v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

- **`Papers/arxiv_2604_24973.lean`**: Root module re-exporting all four submodules.
- **`Papers/arxiv_2604_24973/Defs.lean`**: Bitstring prefix/extension operations on
  `Fin n → Bool`, real-amplitude states in `EuclideanSpace ℂ ι`, pure-state square-root fidelity
  bridge (`Cslib.Quantum.rootFidelity`), single-qubit `R_y(θ)` rotation matrices/gates, and
  ternary control patterns `{0, 1, e}^k` with consistent bitstring sets `B(x)` (Definition 2).
- **`Papers/arxiv_2604_24973/Circuit.lean`**: Pattern-controlled `R_y` placed gates on
  `Cslib.Quantum.Circuit`, layered Grover--Rudolph circuits, coarse-grained preparation tree
  `ψ^{(k)}`, prefix probabilities `P_s^{(k)}`, nonzero prefix sets `S_k`, sparsity bound
  `|S_k| ≤ d`, baseline rotation angles `θ_s^{(k)}`, and exact state-preparation correctness.
- **`Papers/arxiv_2604_24973/ExactOpt.lean`**: Exact neighboring merges, exact control stripping
  on unreachable branches (`S_k ∩ B(x') = ∅`), the non-reiteration theorem (pair merges create no
  new stripping opportunities), single-rotation vs. UCR CNOT cost bounds, and worked examples from
  Sections 2.2 and 3.
- **`Papers/arxiv_2604_24973/ApproxOverlap.lean`**: Proposition 6 (single-merge overlap formula),
  active clusters, cluster overlap loss `L_C`, incremental estimator updates, optimal merged angle
  `θ_C = 2 arg(X_C + i Y_C)`, Proposition 7 (single-layer exactness `F_est = ⟨ψ̃ | ψ⟩`), Theorem 8
  (rigorous multi-layer lower bound `⟨ψ̃ | ψ⟩ ≥ 1 - ∑_C R_C L_C` and root-fidelity corollary),
  threshold schedule, Section 4 worked examples, and an intended-domain multi-layer non-vacuity
  witness.

## Correspondence with `arXiv:2604.24973v1` (`main.tex`)

All theorem-like environments in `main.tex` share a single sequential counter (`Example 1`,
`Definition 2`, `Examples 3–5`, `Proposition 6`, `Proposition 7`, `Theorem 8`).

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Grover--Rudolph recursion, angles & state preparation (Sec. 2.1, Eqs. (1)–(3), L172–212) | `Papers.arxiv_2604_24973.coarseAmp`, `coarseAmp_rec`, `baselineAngle`, `groverRudolphCircuit`, `groverRudolph_prepares_state` |
| Sparsity bound `\|S_k\| ≤ d` (Sec. 2.1, L216, L248) | `Papers.arxiv_2604_24973.supportPrefixes`, `card_supportPrefixes_le` |
| Prefix probability product formula (Sec. 2.1, L231–246) | `Papers.arxiv_2604_24973.prefixProb`, `branchProb`, `prefixProb_eq_prod` |
| Exact neighboring merges & Fig. 3 example (Sec. 2.2 & Sec. 3.1, L250–268, L361) | `Papers.arxiv_2604_24973.layerCircuit_neighbor_merge_matrix`, `layeredCircuit_neighbor_merge_matrix`, `example_merging_11_10` |
| Example 1 (Stripping) on `a\|001⟩ + b\|011⟩ + c\|100⟩` (Sec. 3.1, Eq. (4), L225–227, L366–373) | `Papers.arxiv_2604_24973.exampleSparseState`, `example_stripping_sparse_state` |
| Definition 2: consistent bitstrings `B(x)` & `\|B(x)\| = 2^m` (Sec. 3.1, L376–382) | `Papers.arxiv_2604_24973.ControlPattern`, `consistentBitstrings`, `card_consistentBitstrings`, `example_consistentBitstrings_0e` |
| Disjoint union `B(z) = B(x) ∪ B(x')` & exact control stripping (Sec. 3.1, Eq. (5), L384–402) | `Papers.arxiv_2604_24973.consistentBitstrings_strip`, `exact_control_stripping_preserves_state` |
| Single-rotation & UCR CNOT cost bounds (Sec. 3.2, L408–422) | `Papers.arxiv_2604_24973.singleRotationCnotCount`, `singleRotationCnotCount_strip_lt`, `singleRotationCnotCount_neighbor_merge_lt`, `hybridLayerCnotCount` |
| Non-reiteration of control stripping after pair merge (Sec. 3.2, L424–435) | `Papers.arxiv_2604_24973.consistentBitstrings_flipAt_strip`, `strippable_after_neighbor_merge_iff` |
| Sequential stripping necessity example (Sec. 3.2, L437–447) | `Papers.arxiv_2604_24973.example_sequential_stripping_necessity` |
| Example 3 (Not allowed Stripping) (Sec. 4.1, L521–536) | `Papers.arxiv_2604_24973.example_not_allowed_stripping` |
| Square-root fidelity equals overlap on nonnegative real states (Sec. 4.2, L538–541) | `Papers.arxiv_2604_24973.rootFidelity_pureState`, `rootFidelity_realState_eq_overlap` |
| Threshold schedule & Section 4.2 examples (Examples 4–5, Sec. 4.2, L548–591) | `Papers.arxiv_2604_24973.thresholdSchedule`, `example_cascaded_stripping`, `example_clusters` |
| Proposition 6 (Single-merge overlap) (Sec. 4.3.1, L616–639) | `Papers.arxiv_2604_24973.braZero_ryMatrix_mul_ketZero`, `patternProb`, `single_merge_overlap`, `single_merge_overlap_complex`, `single_merge_overlap_neighbor`, `single_merge_overlap_strip` |
| Cluster loss, estimator updates & optimal angle `θ_C = 2 arg(X_C + i Y_C)` (Sec. 4.3.2, Eq. (6), L644–692) | `Papers.arxiv_2604_24973.ActiveCluster`, `clusterLoss`, `overlapEstimator`, `overlapEstimator_merge`, `overlapEstimator_strip`, `trig_linear_comb_eq_sqrt_cos_sub_arg`, `optimalClusterAngle`, `optimalClusterAngle_minimizes_clusterLoss`, `optimalClusterAngle_mem_Icc` |
| Proposition 7 (Exactness within one layer) (Sec. 4.3.2, L693–702) | `Papers.arxiv_2604_24973.overlapEstimator_exact_single_layer`, `rootFidelity_eq_overlapEstimator_single_layer` |
| Theorem 8 (Lower bound) (Sec. 4.4, Eq. (7), L709–837) | `Papers.arxiv_2604_24973.amplificationFactor`, `clusterAmplification`, `clusterAmplification_eq_sup'_of_nonneg`, `subtreeOverlap_ge`, `overlap_lower_bound`, `rootFidelity_lower_bound` |
| Joint multi-layer non-vacuity witness | `Papers.arxiv_2604_24973.nonvacuity_multilayer_witness` |

## Upstream Carriers Reused

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` (`Cslib.Quantum`)
definitions rather than re-declaring local surrogates:

- `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`
  (`CslibFrontier.Foundations.Quantum.Measurement`)
- `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`,
  `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.run`, `Cslib.Quantum.unitaryEquiv`
  (`CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.pureState`, `Cslib.Quantum.rootFidelity`
  (`CslibFrontier.Foundations.Quantum.DensityMatrix`,
  `CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap`,
  `CslibFrontier.Foundations.Quantum.DensityMatrix.Pure`)
- `EuclideanSpace`, `Real.arccos`, `Complex.arg`, `Matrix.unitaryGroup` (`Mathlib`)

## Conventions & Scope

- **Layer indexing convention:** Following Eqs. (2)–(3) and the prefix-probability product formula
  in Section 2.1 (`main.tex:189–246`), layer `k : Fin n` has `k` control qubits (`0, …, k - 1`) and
  acts on target qubit `k`, preparing the `(k + 1)`-qubit coarse-grained state from the `k`-qubit
  state (Section 2.1 prose at `main.tex:188` shifts this index by one, while all equations use `k`
  controls).
- **Supported prefixes in `R_x^{(k)}` and `R_C`:** In `main.tex:709–729`, the amplification
  factor `R_x^{(k)}` divides by `g(θ_{x_{<l}}, x_l)`, which is nonzero precisely on supported
  prefixes `x ∈ S_k` (matching Section 4.5, `main.tex:910–912`, which computes `R_x^{(k)}` over
  supported prefixes). Accordingly, `clusterAmplification` takes the maximum of `R_x^{(k)}` over
  `x ∈ C ∩ S_k` (defaulting to `0` when `C ∩ S_k = ∅`, in which case `L_C = 0`). The theorem
  `clusterAmplification_eq_sup'_of_nonneg` proves that whenever active angles lie in `[0, π]`
  (preserved by `optimalClusterAngle_mem_Icc`) and `C ∩ S_k` is nonempty, this coincides with
  `max_{x ∈ C} R_x^{(k)}`.
- **Scope:** All mathematical definitions, propositions, theorems, and worked examples in
  `main.tex` are formalized. Empirical simulation plots and informal big-`O` classical runtime
  estimates (Sections 3.3–3.4 and 4.5–4.6) are outside the scope of the Lean formalization.
