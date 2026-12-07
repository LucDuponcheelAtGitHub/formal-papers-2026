# Pauli-Z Moment Matrices in the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a Correlation-Based Circuit-Cutting Heuristic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Pauli-Z Moment Matrices in the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a Correlation-Based Circuit-Cutting Heuristic*
- **Author(s)**: Ammar Daskin
- **Copyright**: Copyright © 2026 Ammar Daskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23727 (`arXiv:2606.23727`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the staged LaTeX source `main.tex` carries the working title "Certifying Quantum Optimization and Circuit Cutting by Using Quantum--Classical Moment Duality".)*

## Overview

This formalization covers all definitions, theorems, lemmas, and analytical claims in `main.tex` (`arXiv:2606.23727`) under `namespace Papers.arxiv_2606_23727`, built on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers:

1. **`Papers/arxiv_2606_23727/MomentMatrix.lean`** (Section 2): The classical degree-2 Sum-of-Squares cone (`SoSCone`), the quantum-to-classical Pauli-`Z` moment map `Φ(ρ)` (`quantumMomentMatrix`), Theorem 2.1 (`thm:feasibility`), Theorem 2.2 (`thm:certificate`, universal Goemans--Williamson rounding certificate and deficit decomposition), and computational-basis rounding exactness.
2. **`Papers/arxiv_2606_23727/Variational.lean`** (Section 3): Depth-1 QAOA state preparation and universal per-state certificate (Eq. `eq:qaoa-cert`), exact 4-cycle `C_4` QAOA correlations at `(π/4, π/8)`, quantum power iteration (Eq. `eq:qpistate`) and eigenvalue magnitude `|1 - e^{iλ}| = 2|sin(λ/2)|`, Max-Cut `ℤ₂` symmetry and QUBO encoding, projective qubit locking (`lockQubit`), exact locked moment-matrix entry formulas (plus counterexample to the sign-omitted display at `main.tex:473`), Lemma 3.1 (`lem:leakage`), and a concrete 2-qubit joint non-vacuity witness (`leakage_nonvacuity_witness`).
3. **`Papers/arxiv_2606_23727/CircuitCutting.lean`** (Sections 4.1, 4.3, 4.4.1): Connected Pauli-`Z` correlation matrix `C_{ij}` (Eq. `eq:connected`), thresholded correlation graph (`correlationGraph`), cut correlation weight (Eq. `eq:mincut`), vanishing correlations and disconnection across exact product cuts, bipartite purity criterion `Tr(ρ_S²) = 1 ↔ |ψ⟩ = |φ_S⟩ ⊗ |φ_T⟩`, global bipartite mutual information `I(S:T) = 2 S(ρ_S)` and exact factorization characterization `I(S:T) = 0 ↔ |ψ⟩ = |φ_S⟩ ⊗ |φ_T⟩`, the universal entropy-eigenvalue bound `1 - λ_max ≤ S(ρ)` (base 2), and Theorem 4.1 (`thm:unitary-product`, single-probe proximity to product unitaries).
4. **`Papers/arxiv_2606_23727/PairwiseMI.lean`** (Section 4.2): Pairwise two-qubit mutual information `I(i:j)` (Eq. `eq:pairwiseMI`), proof that factorization implies `I(i:j) = 0` for all cross-cut pairs, and the 4-qubit linear cluster state counterexample to the converse claimed at `main.tex:567`.
5. **`Papers/arxiv_2606_23727/ChoiCert.lean`** (Section 4.4.2): The `2n`-qubit Choi--Jamiołkowski state `|U⟩ = (I ⊗ U)|Φ⟩^{⊗n}`, overlap identity `⟨U | V⟩ = 2^{-n} Tr(U† V)`, exact unitary factorization `I_Choi(S:T) = 0 ↔ U = A_S ⊗ B_T`, Theorem 4.2 (`thm:choi-unitary`, global unitary approximation `‖U - A_S ⊗ B_T‖_∞ ≤ 2^{(n+1)/2} √(1 - √(1 - ε/2))`) proved unconditionally via polar-factor Frobenius projection and the binary-entropy lower bound, its simplified `2^{n/2} √ε` corollary, and a concrete 2-qubit joint non-vacuity witness (`circuitCutting_nonvacuity_witness`).

## Formalized Results

| Paper Reference (`main.tex`) | Description | Lean Declaration (`Papers.arxiv_2606_23727.*`) |
| :--- | :--- | :--- |
| Sec. 2.1, Eq. `eq:Scone` (`L163`) | Degree-2 SoS relaxation cone `SoSCone` | `SoSCone` |
| Sec. 2.2, Eq. `eq:Phi` (`L213`) | Quantum-to-classical Pauli-`Z` moment map `Φ(ρ)` | `quantumMomentMatrix` |
| **Theorem 2.1** (`thm:feasibility`, `L219`) | `Φ(ρ) ∈ SoSCone` for every density matrix `ρ` | `quantumMomentMatrix_mem_SoSCone` |
| Sec. 2.3 (`L255`) | Objective matching `L(Φ(ρ)) = E_ρ` | `quantumEnergy_eq_sosObjective` |
| **Theorem 2.2** (`thm:certificate`, `L274`, `eq:mainbound`, `eq:deficit`) | Universal GW rounding lower bound & deficit decomposition | `performance_certificate`, `performance_certificate_ratio` |
| Sec. 3.1, Eq. `eq:qaoa-cert` (`L354`) | Per-state QAOA performance certificate | `qaoa_performance_certificate` |
| Sec. 3.2 (`L367–385`) | Exact `C_4` QAOA (`p=1`) correlations, energy `3`, ratio `8/3` | `qaoa_c4_optimal_correlations` |
| Sec. 3.3.1, Eq. `eq:qpistate` (`L401`) | Quantum power iteration output state & `|1 - e^{iλ}| = 2|sin(λ/2)|` | `qpi_circuit_state`, `norm_one_sub_exp_I_mul` |
| Sec. 3.3.2 & 3.3.4 (`L417, L446`) | Max-Cut `ℤ₂` flip invariance & QUBO encoding | `cutValue_flip`, `cutValue_eq_qubo` |
| Sec. 3.3.4–3.3.5 (`L454–474`) | Projective qubit locking, feasibility retention, locked entries | `isDensityMatrix_lockQubit`, `quantumMomentMatrix_lockQubit_mem_SoSCone`, `quantumMomentMatrix_lockQubit_zero_entry`, `quantumMomentMatrix_lockQubit_row_entry` |
| Sec. 3.3.6 (`L510`) | Exactness of GW rounding on computational basis states | `gwRoundedObjective_pureState_ket` |
| **Lemma 3.1** (`lem:leakage`, `L477`) | Energy leakage bound under majority-outcome qubit locking | `energy_leakage_under_locking` |
| Sec. 4.1 & 4.3 (`L530–591`, `eq:connected`, `eq:mincut`) | Vanishing connected correlations & graph disconnection on product cuts | `connectedCorr_eq_zero_of_prodState`, `correlationGraph_not_reachable_of_prodState` |
| Sec. 4.1 (`L542–551`) | Reduced purity criterion `Tr(ρ_S²) = 1 ↔ |ψ⟩ = |φ_S⟩ ⊗ |φ_T⟩` | `purity_eq_one_iff_exists_prodState` |
| Sec. 4.2 (`L560–567`, `eq:pairwiseMI`) | Pairwise `I(i:j) = 0` on product cuts; exact global `I(S:T) = 0` criterion | `pairwiseMutualInfo_eq_zero_of_prodState`, `bipartiteMutualInfo_eq_zero_iff_exists_prodState` |
| **Theorem 4.1** (`thm:unitary-product`, `L598`) | Single-probe proximity `‖(U - A_S ⊗ B_T)|0⟩^{⊗n}‖ ≤ √ε` | `proximity_to_product_unitaries` |
| Sec. 4.4.2 (`L645–653, L670`) | Choi state `|U⟩`, overlap `2^{-n} Tr(U† V)`, exact factorization iff `I_Choi = 0` | `choiState`, `inner_choiState_eq_trace`, `choiMutualInfo_eq_zero_iff_exists_prodUnitary` |
| **Theorem 4.2** (`thm:choi-unitary`, `L655`) | Global unitary approximation `‖U - A_S ⊗ B_T‖_∞ ≤ 2^{(n+1)/2} √(1 - √(1 - ε/2))` and `2^{n/2} √ε` | `global_unitary_approximation_from_choi`, `global_unitary_approximation_from_choi_simplified` |

## Upstream Libraries Reused

This formalization directly reuses canonical carriers and theorems from `Mathlib`, `TauCeti`, and `CslibFrontier`:

- **`CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`** & **`CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson`**: `cutValue`, `sdpValue`, `hyperplaneSide`, `integral_cutValue_hyperplaneSide`, `goemansWilliamsonConstant_mul_sdpValue_le_integral`, `Real.goemansWilliamsonConstant`.
- **`CslibFrontier.Foundations.Quantum.DensityMatrix`** & **`DensityMatrix.Holevo`**: `IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`, `posSemidef_partialTraceRight`, `trace_partialTraceRight`, `vonNeumannEntropy`, `vonNeumannEntropy_eq_sum_eigenvalues`, `vonNeumannEntropy_nonneg`, `vonNeumannEntropy_pureState`, `vonNeumannEntropy_maximallyMixed`, `vonNeumannEntropy_kronecker`, `vonNeumannEntropy_conj_isometry`, `vonNeumannEntropy_partialTrace_pureState_eq`.
- **`CslibFrontier.Foundations.Quantum.{PauliTwirl, Bipartite, Measurement, Bell}`**: `pauliZPow`, `prodState`, `norm_prodState`, `kronecker_mulVec_prodState`, `ket`, `norm_ket`, `maxEntangled`, `maxEntangled_apply_self`.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.{PolarDecomposition, PosSemidefTrace, UnitaryGroup}`**: `Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq`, `Matrix.exists_unitary_polar`, `Matrix.IsHermitian.re_trace_conjTranspose_mul`, `Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **`TauCeti.Analysis.Matrix.Sqrt`**: `Matrix.PosSemidef.sqrt_mul_transpose_sqrt`.

## Formalization Notes

Three minor discrepancies in displayed equations or prose remarks of `main.tex` (`arXiv:2606.23727`) were identified during formalization and verified with compiling witnesses under standard Lean axioms; all five numbered theorems and lemmas (`thm:feasibility`, `thm:certificate`, `lem:leakage`, `thm:unitary-product`, `thm:choi-unitary`) hold unconditionally as stated:

1. **Locked moment-matrix entry sign (`main.tex:473`, Section 3.3.5, `arXiv:2606.23727`)**: The displayed equation at `main.tex:473` writes $Y^{\mathrm{locked}}_{i,j} = (Y_{0,j} + s_i Y_{i,j}) / (1 + s_i Y_{0,i})$. That ratio equals the top-row entry $Y^{\mathrm{locked}}_{0,j} = \langle Z_j \rangle_{\rho_{\mathrm{locked}}}$ (`Papers.arxiv_2606_23727.quantumMomentMatrix_lockQubit_zero_entry`), while the row-$i$ entry carries an additional factor of $s_i$: $Y^{\mathrm{locked}}_{i,j} = s_i Y^{\mathrm{locked}}_{0,j}$ (`Papers.arxiv_2606_23727.quantumMomentMatrix_lockQubit_row_entry`). When locking $|+\rangle$ to outcome $|1\rangle$ ($s_i = -1$) and taking $j = i$, the displayed ratio evaluates to $-1$ whereas $Y^{\mathrm{locked}}_{i,i} = 1$, witnessed by `Papers.arxiv_2606_23727.locked_momentMatrix_literal_eq_counterexample`.
2. **Pairwise mutual information converse (`main.tex:567`, Section 4.2, `arXiv:2606.23727`)**: The prose sentence at `main.tex:567` asserts that a pure state $|\psi\rangle$ factorizes across $(S, T)$ if and only if $I(i:j) = 0$ for all $i \in S, j \in T$. While the forward implication holds (`Papers.arxiv_2606_23727.pairwiseMutualInfo_eq_zero_of_prodState`), the converse fails for the 4-qubit linear cluster state across $S = \{0, 1\}$, where every cross-cut two-qubit marginal is maximally mixed ($I(i:j) = 0$) yet $\mathrm{Tr}(\rho_S^2) = 1/2 \neq 1$, witnessed by `Papers.arxiv_2606_23727.pairwiseMutualInfo_zero_not_prodState_counterexample`. The exact basis-independent equivalence holds for global bipartite mutual information $I(S:T) = 0$ (`Papers.arxiv_2606_23727.bipartiteMutualInfo_eq_zero_iff_exists_prodState`).
3. **Distance-2 correlations of depth-1 QAOA on $C_4$ (`main.tex:372–380`, Section 3.2, `arXiv:2606.23727`)**: In the 4-cycle illustration at $(\gamma^*, \beta^*) = (\pi/4, \pi/8)$, `main.tex:377` writes $y_{02} = y_{13} = 0$. Exact evaluation confirms $\langle Z_i \rangle = 0$, edge correlations $\langle Z_i Z_j \rangle = -1/2$, expected cut $E_{\mathrm{QAOA}} = 3$, and ratio $F = 8/3$, while the non-edge correlations are $\langle Z_0 Z_2 \rangle = \langle Z_1 Z_3 \rangle = +1/4$ because opposite vertices on $C_4$ share two neighbors within the $p = 1$ light-cone (`Papers.arxiv_2606_23727.qaoa_c4_optimal_correlations`).
