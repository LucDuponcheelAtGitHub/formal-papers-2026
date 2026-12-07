# Ancilla-Mediated Fixed-Point Quantum Search Using Grover Iterations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Ancilla-mediated fixed-point quantum search using Grover iterations*
(`arXiv:2608.29839`) by Yash Prabhat, Snigdha Thakur, and Ankur Raina. All mathematical results
are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Ancilla-mediated fixed-point quantum search using Grover iterations*
- **Author(s)**: Yash Prabhat, Snigdha Thakur, Ankur Raina
- **Copyright**: Copyright © 2026 Yash Prabhat, Snigdha Thakur, Ankur Raina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29839 (`arXiv:2608.29839v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, gate-level unitary constructions,
invariant-subspace identities, measurement dynamics, algorithm semantics, probability bounds, and
query-complexity theorems in Sections 2 and 3 of `arXiv:2608.29839`. The paper's numerical plots
for `N = 10¹⁰` (Figs. 4–5, including the empirical mean ratio `≈ 1.33` in Eq. (38)) and literature
comparison table (Table I) are empirical/comparative commentary; the analytical expected query
complexity scaling `𝔼(O_j) = O(√(N / M))` (Eq. (39)) is proved unconditionally with explicit
universal constant `3 / 2`. Note on global phases: Fig. 1 implements `P̂ (I - 2|0⟩^{⊗ n}⟨0|^{⊗ n})
P̂† Ô = -Ĝ` (`groverCircuitOp_eq_neg_groverOp`), and the normalized post-measurement state after
measuring `|0_a⟩` carries the global sign `-cos φ / |cos φ| ∈ {±1}`
(`postMeasure_fixedPointOp_false`), matching the paper's state equations up to unobservable global
phase.

The formalization builds directly on upstream quantum and Hilbert-space foundations from
`CslibFrontier` (`Cslib.Quantum.{ket, measureProb, measure, prodState, condState, postMeasure,
searchAngle, Qubits, Gate.hadamardMatrix}`) and `Mathlib` (`EuclideanSpace`,
`Submodule.reflection`).

## Module Structure

- `Papers/arxiv_2608_29839/Defs.lean`: Phase oracle `Ô`, amplitude-amplification operator `Ĝ`,
  gate-level fixed-point operator `F̂ = D̂ Ĉ_S`, `4 × 4` orthogonal matrix `F̂(θ)|_V`, concrete
  `n`-qubit gates (`H^{⊗ n}`, `X^{⊗ n}`, `MCZ`), deterministic schedule quantities, and
  quantum-instrument execution semantics for Algorithm 1.
- `Papers/arxiv_2608_29839/Operators.lean`: Proofs of all Section 2 identities — oracle projector
  form, Grover `2θ` rotation, Fig. 1 and Fig. 2 gate realizations, Step 1 ancilla flag `Ĉ_S` (and
  necessity of ancilla control), Step 2 conditional reflection `D̂`, `4 × 4` matrix orthogonality
  and representation on the invariant subspace `V`, ancilla measurement probabilities and
  collapse/reset states, and uniform `n`-qubit preparation.
- `Papers/arxiv_2608_29839/Analysis.lean`: Proofs of all Section 3 analytical bounds — schedule
  length properties, critical-index existence and uniqueness, exact sharp minimum `25 / 27 > 0.9259`
  of `p_{c,1}`, telescoping cumulative success probability and monotonicity, exact oracle count
  `O_j = 2^j`, strict worst-case `< π √(N / M)` bound, `M = 0` exhaustion bound, and unconditional
  `(3 / 2) √(N / M)` expected query bound via Viète's cosine product identity.
- `Papers/arxiv_2608_29839/Algorithm.lean`: End-to-end correctness and query-complexity theorems
  for Algorithm 1 on general state preparations, uniform superpositions (`1 ≤ M ≤ N`), concrete
  `n`-qubit registers (`Qubits n`), and no-solution (`M = 0`) instances, together with concrete
  non-vacuity and sharpness witnesses.
- `Papers/arxiv_2608_29839.lean`: Top-level export module.

## Main Results & Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2608_29839.*`) |
| :--- | :--- |
| Eq. (1) (`eq: oracle`), L224–233 | `phaseOracle_ket`, `phaseOracle_eq_id_sub_two_proj`, `phaseOracle_of_solution`, `phaseOracle_of_nonSolution` |
| Eqs. (2), (5), (7)–(8), L235–298 | `walshHadamard_ket_zeroBits`, `uniform_state_decomposition`, `fpSearchAngle` |
| Eqs. (3)–(4), Fig. 1, L246–270 | `groverOp_initial`, `groverOp_iterate_initial`, `groverCircuitOp_eq_neg_groverOp`, `allNot_multiCtrlZ_allNot_qubits` |
| Eqs. (6), (22), L279–282, L487–489 | `groverOptIter_le_maxGroverIter`, `exact_peak_lt_small_angle_approx` |
| Eqs. (12)–(15), Fig. 2, L334–429 | `fixedPointMatrix_orthogonal`, `flagOp_apply_coord`, `ancillaHadamard_dataLift_phaseOracle_ancillaHadamard`, `allNot_multiCtrlZ_allNot_withAncilla`, `condReflectOp_prodState_false`, `condReflectOp_prodState_true`, `fixedPointOp_eq_fixedPointMatrix` |
| Eqs. (16)–(21), L432–479 | `fixedPointOp_prodState_angleState`, `measure_fixedPointOp_ancilla`, `postMeasure_fixedPointOp_true`, `postMeasure_fixedPointOp_false` |
| Eqs. (23)–(26), Alg. 1, L494–572 | `scheduleLen_reaches_peak`, `scheduleLen_pow_bounds`, `algoBeforeCheckState_eq`, `algoUnconvergedState_succ_eq`, `algoSuccessBranch_eq`, `algoSuccessBranch_solution_certainty` |
| Eq. (28) (`eq: jtheta`), L591–603 | `existsUnique_critical_index`, `critical_index_succ_le_scheduleLen_sub_one`, `no_critical_index_at_pi_div_two` |
| Eqs. (27), (29)–(33), L577–618 | `twoCheckProb_eq_one_sub`, `twoCheckProb_ge_twentyFive_div_twentySeven`, `twoCheckProb_ge_09259`, `twoCheckProb_pi_div_four`, `twoCheckProb_min_attained`, `cumSuccessProb_eq_one_sub_prod`, `cumSuccessProb_mono`, `cumSuccessProb_ge_twoCheckProb` |
| Eqs. (34)–(36), L632–648 | `cumOracleCost_eq`, `worstCase_oracle_bound`, `exists_check_guaranteed_bound`, `noSolution_oracle_bound` |
| Eqs. (37), (39), L650–663 | `expectedTotalQueries_eq_sum_stepOracleCost`, `expectedQueries_le_three_halves_sqrt` |
| End-to-end Algorithm 1 & Witnesses | `fixedPointSearch_general`, `fixedPointSearch_uniform`, `fixedPointSearch_qubits`, `fixedPointSearch_no_solution`, `fixedPointSearch_threeQubit_witness`, `twoCheckProb_sixState_sharp_witness` |

## Formalization Notes

1. **Right endpoint `θ = π / 2` in critical-index existence (`main.tex:603`, Eq. (28), `arXiv:2608.29839`)**:
   Section 3 states that one of the doubling angles `2^j θ` lies in `[π / 4, π / 2)` for every
   `θ ∈ (0, π / 2]`. At the right endpoint `θ = π / 2` (corresponding to `M = N`, where all basis
   states are marked), every `2^j (π / 2)` is at least `π / 2`, so no index `c ∈ ℕ` lies in
   `[π / 4, π / 2)` (proved in `Papers.arxiv_2608_29839.no_critical_index_at_pi_div_two`).
   Uniqueness and existence hold for all `θ ∈ (0, π / 2)` (`existsUnique_critical_index`), and at
   `θ = π / 2` Algorithm 1 converges with probability `1` already at check `j = 0` in `1 < π`
   oracle call (`cumSuccessProb_at_pi_div_two`, `algo_all_solutions`), so all main guarantees hold
   for every `1 ≤ M ≤ N` (`fixedPointSearch_uniform`, `fixedPointSearch_qubits`).
2. **Closed-form schedule length `a = ⌈log₂(π √N)⌉` vs. minimal integer (`main.tex:498–502`, Eq. (24), `arXiv:2608.29839`)**:
   Because `θ_min = arcsin(1 / √N) > 1 / √N`, the explicit formula `a = ⌈log₂(π √N)⌉` always
   satisfies `2^{a - 1} θ_min ≥ π / 2` (`scheduleLen_reaches_peak`), ensuring both `c` and `c + 1`
   lie within `{0, ..., a - 1}` for every `1 ≤ M < N` (`critical_index_succ_le_scheduleLen_sub_one`).
   However, `⌈log₂(π √N)⌉` is not always the smallest integer satisfying `2^{a - 1} θ_min ≥ π / 2`:
   at `N = 2` (`θ_min = π / 4`), `a = 2` already satisfies `2^{2 - 1} θ_min = π / 2`, whereas
   `⌈log₂(π √2)⌉ = 3` (`Papers.arxiv_2608_29839.scheduleLen_two_strictly_gt_minimal`).
3. **Exact constant `25 / 27` vs. rounded `92.6%` (`main.tex:145, 200, 603, 623, 628, 644, 648`, Eq. (33), `arXiv:2608.29839`)**:
   On `[π / 4, π / 2)`, `cos²(x) cos²(2x)` attains its exact maximum `2 / 27 = 0.074074...` at
   `x = arccos(1 / √6)`, giving the sharp minimum `p_{c,1}(x) ≥ 25 / 27 = 0.925925...`
   (`twoCheckProb_ge_twentyFive_div_twentySeven`, `twoCheckProb_min_attained`, witnessed by
   `N = 6, M = 5` in `twoCheckProb_sixState_sharp_witness`). This strictly satisfies Eq. (33)'s
   analytical bound `0.9259` (`twoCheckProb_ge_09259`), whereas `25 / 27 < 0.926` is strictly below
   the 3-significant-figure rounded value `92.6%` / `0.926` stated in prose.
