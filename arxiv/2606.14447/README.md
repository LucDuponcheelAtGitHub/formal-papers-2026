# Dealing with Locality in QAOA (`arXiv:2606.14447`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and circuit-synthesis identities in Mithilesh Kumar and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`). All formalized results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Dealing with locality in QAOA*
- **Author(s)**: Mithilesh Kumar, Yusuf Tahir
- **Copyright**: Copyright © 2026 Mithilesh Kumar, Yusuf Tahir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14447 (`arXiv:2606.14447`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All paper-specific definitions, theorems, and proofs live under `namespace Papers.arxiv_2606_14447` and are re-exported from [`Papers/arxiv_2606_14447.lean`](Papers/arxiv_2606_14447/). The formalization builds directly on canonical upstream carriers:

- **TauCeti**: `TauCeti.QuantumSpin.inclusion` (`TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra`) for finite-subset local operator embeddings; `SimpleGraph.EdgeColoring` (`TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`) for scheduled `XX+YY` edge-colored transport layers.
- **Cslib / CslibFrontier**: `Cslib.Quantum.{pauliX, pauliY, pauliZ}`, `Cslib.Quantum.Gate.{hadamardMatrix, cnotMatrix}`, and supporting Pauli/Clifford/unitary-group/density-matrix API (`CslibFrontier.Foundations.Quantum.{Pauli, Clifford, DensityMatrix}`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`, `CslibFrontier.Computability.Circuit.Quantum.{Basic, GateMatrix}`).
- **Mathlib**: `SimpleGraph`, extended graph distances and diameters (`SimpleGraph.edist`, `SimpleGraph.ediam` in `ℕ∞`), `Matrix.unitaryGroup`, `NormedSpace.exp`, `EuclideanSpace ℂ (V → Bool)`, and `Subgroup (Equiv.Perm V)`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| [`LocalAlgebra.lean`](Papers/arxiv_2606_14447/LocalAlgebra.lean) | Multi-qubit Hilbert space `QubitSpace V`, operator algebra `QubitOp V`, `embed`, minimal support `opSupport`, `commutator`, product states, product density matrices, and disjoint factorization of expectations |
| [`GraphGrowth.lean`](Papers/arxiv_2606_14447/GraphGrowth.lean) | Extended-distance neighborhoods `graphNeighborhood` / `graphBall`, one-step growth maps `Φ` (`growthMap`) and `Ψ_q` (`scheduledGrowthMap`), set-dynamics properties, full-lightcone criteria, and bounded-degree volume bounds |
| [`QAOA.lean`](Papers/arxiv_2606_14447/QAOA.lean) | MaxCut Hamiltonian `maxCutHamiltonian`, `costUnitary`, `standardQAOAUnitary`, commuting `XX` transport mixer (`XXMixerParams`, `xxMixerUnitary`, `xxQAOAUnitary`), and edge-colored scheduled `XX+YY` mixer (`XYMixerParams`, `xyMixerUnitary`, `xyQAOAUnitary`) |
| [`CircuitSynthesis.lean`](Papers/arxiv_2606_14447/CircuitSynthesis.lean) | Section 3.1 gate-synthesis identities (`XX+YY` raising/lowering form, two-CNOT decompositions of `R_XX` and `R_YY`, `R_XY = R_XX R_YY`, two-CNOT `R_XY` counterexample and sharp repair, and adjacent-edge `XX+YY` commutator) |
| [`VariationalMonotonicity.lean`](Papers/arxiv_2606_14447/VariationalMonotonicity.lean) | MaxCut expectation `maxCutObjective`, compactness of the variational parameter domain, and monotonic improvement under mixer-edge augmentation (both supremum and attained-maximum formulations) |
| [`Lightcone.lean`](Papers/arxiv_2606_14447/Lightcone.lean) | Standard QAOA locality, `XX` operator-growth recursion and radius-`2p` bound, scheduled `XX+YY` support bound, exact finite-depth commutator bound, locality reduction, volume bounds, necessary depth lower bound, connected-correlation obstruction, and Schrödinger-picture objective locality |
| [`Augmentation.lean`](Papers/arxiv_2606_14447/Augmentation.lean) | Diameter-reducing augmentation problem `𝒜_D(G)` and `α_D(G)`, optimal depth-`p` augmentation, tradeoff monotonicity, and root-centered augmentation bound |
| [`Sharpness.lean`](Papers/arxiv_2606_14447/Sharpness.lean) | Exact single-Pauli-string Heisenberg evolution on the `(2p + 2)`-vertex alternating chain proving sharpness of the radius-`2p` bound for all `p : ℕ` |
| [`Symmetry.lean`](Papers/arxiv_2606_14447/Symmetry.lean) | Permutation representation `permUnitary`, symmetry sectors `fixedPointSubspace` and `characterSector`, automorphism-sector invariance, and non-degenerate joint-hypothesis non-vacuity witnesses |

## Paper-to-Lean Mapping

Every compiled definition, lemma, proposition, theorem, corollary, and Section 3.1 circuit identity in `main.tex` maps 1:1 to public declarations in `namespace Papers.arxiv_2606_14447`:

| Source item (`main.tex` lines) | Lean declaration(s) |
| :--- | :--- |
| Lemma: Locality of standard QAOA (`274-306`) | `standard_qaoa_locality` |
| Definition: Commuting `XX` intermediate mixer family (`321-346`) | `XXMixerParams`, `xxMixerHamiltonian`, `xxMixerUnitary`, `xxQAOAUnitary`, `xxQAOAState` |
| Definition: Scheduled `XX+YY` transport mixer (`348-377`) | `XYMixerParams`, `xyEdgeGate`, `xyColorLayer`, `xyMixerUnitary`, `xyQAOAUnitary` |
| Section 3.1 circuit-synthesis identities (`379-540`) | `xx_plus_yy_eq_raising_lowering`, `rXX_eq_hadamard_conj_rZZ`, `rZZ_eq_cnot_rz_cnot`, `rXX_eq_two_cnot_decomp`, `rYY_eq_phase_hadamard_conj_rZZ`, `rYY_eq_two_cnot_decomp`, `rXY_eq_rXX_mul_rYY`, `two_cnot_ry_ry_ne_rXY`, `rXY_eq_two_cnot_rx_rz`, `commutator_xy_adjacent_edges` |
| Proposition: Monotonic improvement under mixer-edge augmentation (`548-575`) | `monotonic_improvement_mixer_augmentation`, `monotonic_improvement_mixer_augmentation_max` |
| Definition: `r`-neighborhood in the interaction graph (`594-608`) | `graphNeighborhood`, `graphBall` |
| Definition: One-step growth maps (`610-613`) | `oneStepExpand`, `growthMap`, `scheduledGrowthMap` |
| Theorem: Operator-growth recursion and lightcone bound (`615-662`) | `xx_operator_growth_lightcone` |
| Theorem: Support bound for scheduled `XX+YY` transport mixers (`664-708`) | `scheduled_xy_support_bound`, `scheduled_xy_support_bound_one` |
| Corollary: Full-lightcone criterion for scheduled `XX+YY` (`735-767`) | `full_lightcone_criterion_scheduled_xy` |
| Corollary: Exact finite-depth commutator bound (`770-776`) | `exact_finite_depth_commutator_bound`, `commutator_eq_zero_of_edist_gt` |
| Corollary: Full-lightcone criterion (`795-824`) | `full_lightcone_criterion` |
| Definition: Diameter-reducing augmentation problem (`863-881`) | `feasibleAugmentations`, `diamReductionNum`, `IsOptimalAugmentation` |
| Theorem: Optimal augmentation for depth-`p` locality reduction (`917-926`) | `optimal_augmentation_depth_p_locality` |
| Proposition: Set-dynamics properties of the growth map (`1114-1137`) | `growthMap_mono`, `subset_growthMap`, `graphNeighborhood_one_subset_growthMap`, `growthMap_subset_graphNeighborhood_two`, `graphNeighborhood_subset_iterate_growthMap`, `iterate_growthMap_subset_graphNeighborhood`, `iterate_growthMap_stabilizes`, `card_strictGrowthSteps_le`, `iterate_growthMap_diam_eq_univ` |
| Corollary: Locality reduction through mixer augmentation (`1139-1151`) | `locality_reduction_through_mixer_augmentation` |
| Corollary: Schrödinger-picture objective locality (`1153-1164`) | `schrodinger_objective_locality_xx`, `schrodinger_objective_locality_xy` |
| Corollary: Lightcone-volume bound (`1166-1172`) | `lightcone_volume_bound` |
| Corollary: Bounded-degree lightcone-volume estimate (`1174-1220`) | `bounded_degree_lightcone_volume`, `bounded_degree_lightcone_volume_two`, `bounded_degree_lightcone_volume_ge_three` |
| Corollary: Necessary depth for nontrivial operator influence (`1222-1228`) | `necessary_depth_for_nontrivial_influence` |
| Proposition: Sharpness of the radius-`2p` bound (`1230-1258`) | `sharpness_heisenberg_pauliZZ`, `sharpness_radius_two_p_bound` |
| Corollary: Connected-correlation obstruction (`1260-1278`) | `connected_correlation_obstruction` |
| Proposition: Tradeoff monotonicity of optimal augmentation size (`1283-1311`) | `feasibleAugmentations_mono`, `diamReductionNum_anti`, `diamReductionNum_eq_zero_of_ediam_le` |
| Appendix C root-eccentricity diameter criterion (`1321-1343`) | `ediam_le_two_mul_of_root_eccent` |
| Proposition: Polynomial-time root-centered augmentation (`1361-1378`) | `rootCenteredAugmentation`, `root_centered_augmentation_bound` |
| Theorem: Automorphism-sector invariance (`1485-1557`) | `permUnitary`, `fixedPointSubspace`, `characterSector`, `automorphism_sector_invariance` |
| Non-degenerate joint-hypothesis witnesses | `nonvacuity_c4_automorphism_witness`, `nonvacuity_p4_augmentation_and_coloring_witness` |

## Formalization Notes

- **Two-CNOT synthesis display in Section 3.1 (`main.tex:506-523`, `arXiv:2606.14447`)**: The unnumbered circuit display in Section 3.1 writes
  $$(K_i \otimes K_j)\,\mathrm{CNOT}_{ij}\,\bigl(R_y(2\theta_x)_i \otimes R_y(2\theta_y)_j\bigr)\,\mathrm{CNOT}_{ij}\,(K_i^\dagger \otimes K_j^\dagger)$$
  with $K = H S^\dagger$ for $R_{XY}^{ij}(\theta_x, \theta_y) = \exp[-i(\theta_x X_i X_j + \theta_y Y_i Y_j)]$. Under the paper's stated convention $K = H S^\dagger$ (which satisfies $K X K^\dagger = Y$, $K Y K^\dagger = Z$, and $K Z K^\dagger = X$), conjugating $Y_i$ through $\mathrm{CNOT}_{ij}$ and $K_i \otimes K_j$ yields $Z_i Y_j$ rather than $X_i X_j$. In [`CircuitSynthesis.lean`](Papers/arxiv_2606_14447/CircuitSynthesis.lean) we prove both the concrete counterexample `Papers.arxiv_2606_14447.two_cnot_ry_ry_ne_rXY` (on two qubits at $\theta_x = \pi/4$, $\theta_y = 0$) and the exact repaired two-CNOT synthesis identity `Papers.arxiv_2606_14447.rXY_eq_two_cnot_rx_rz`, where the central single-qubit layer is $R_x(2\theta_y)_i \otimes R_z(2\theta_x)_j$ (so $\mathrm{CNOT}_{ij}(X_i)\mathrm{CNOT}_{ij} = X_i X_j \mapsto Y_i Y_j$ and $\mathrm{CNOT}_{ij}(Z_j)\mathrm{CNOT}_{ij} = Z_i Z_j \mapsto X_i X_j$). No downstream results depend on this unnumbered circuit display.
