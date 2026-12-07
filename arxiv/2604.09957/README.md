# Mitigating Barren Plateaus in Variational Quantum Circuits through PDE-Constrained Loss Functions (`arXiv:2604.09957`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Prasad Nimantha Madusanka Ukwatta Hewage, Midhun Chakkravarthy,
and Ruvan Kumara Abeysekara, *"Mitigating Barren Plateaus in Variational Quantum Circuits through
PDE-Constrained Loss Functions"* (`arXiv:2604.09957v1`), built on `Mathlib` and `CslibFrontier`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Status

- **Proved results (under standard Lean axioms):** All circuit, observable, finite-difference,
  reduced-density-matrix, and PDE-loss definitions; the Section 2 parameter-shift rule
  (`eq:param_shift`); the Section 4 gate-count comparison (`main.tex:230`); **Theorem 1**
  (`thm:locality`, `main.tex:163–175`) together with Section 5 PDE instantiations (discrete physics
  loss `eq:discrete_physics`, heat `eq:heat`, Burgers `eq:burgers`, Saint-Venant `eq:sv1`–`eq:sv2`);
  and valid **output-space** dimension and volume-ratio companions to Theorem 2 on `[-1, 1]^n`.
- **Formally refuted claims (under standard Lean axioms):** As detailed in
  [Formalization Notes](#formalization-notes),
  three theoretical claims of Section 3 do not hold as stated on the paper's own physics-structured
  ansatz `U_phys` (`eq:phys_ansatz`) and discrete physics loss (`eq:discrete_physics`) under
  `Uniform([0, 2π)^{2nL})`: the **Section 3.1 Corollary** (`eq:pde_bound`), **Theorem 2**
  (`thm:narrowing`, both volume ratio `eq:vol_ratio` and effective dimension), and the
  **Section 3.3 Combined Bound** (`eq:combined_bound`). Each is disproved by public, `sorry`-free
  theorems under all standing and local hypotheses, accompanied by public standing-hypothesis
  non-vacuity witnesses.
- **Numerical experiments:** Sections 5–6 (`main.tex:236–449`) report PennyLane numerical
  simulations (`n ∈ {4, 6, 8}`, `L ∈ {1, …, 5}`) rather than formal theorems; their circuit
  architectures and PDE residual loss expressions are formalized in `Ansatz.lean` and
  `Locality.lean`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_09957.lean` | Root re-export of all five submodules. |
| `Papers/arxiv_2604_09957/Ansatz.lean` | `R_Y`/`R_Z`/CNOT gates on `Cslib.Quantum.Qubits n`, `physAnsatzCircuit` (`eq:phys_ansatz`), `physAnsatzCircuitOrder`, `allToAllAnsatzCircuit`, Section 4 gate counts, Pauli-`Z` expectations (`eq:output`), parameter-shift rule (`eq:param_shift`). |
| `Papers/arxiv_2604_09957/AnsatzEvaluation.lean` | Exact evaluation of `R_Z` and `R_Y` layers, invariance under dead `R_Z` parameters in both gate orders, and depth-1 closed form `f_k(φ) = ∏_{i ≤ k} cos(θ_i)`. |
| `Papers/arxiv_2604_09957/Locality.lean` | Finite-difference stencils, reduced density matrices via `Cslib.Quantum.partialTraceRight`, **Theorem 1** (`thm:locality`), Section 5 PDE instantiations, and the non-linearity obstruction `pauliZExpect_sq_not_linear_expectation`. |
| `Papers/arxiv_2604_09957/GradientVariance.lean` | Uniform parameter measure on `[0, 2π)^{2nL}`, exact moment `E[cos⁴ θ] = 3/8`, refutations of `eq:pde_bound` and `eq:combined_bound`, variance-covariance identity, and standing-hypothesis non-vacuity witness. |
| `Papers/arxiv_2604_09957/LandscapeNarrowing.lean` | Full-rank verification of `discretePhysicsLinearMap`, parameter-space volume and Hausdorff-dimension refutations of Theorem 2 (`thm:narrowing`), valid output-space companions on `[-1, 1]^n`, and non-vacuity witness. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_09957` | Status |
| :--- | :--- | :--- |
| Eq. `eq:pqc_state`, `eq:hea`, `eq:phys_ansatz` (`L89–98`, `L222–225`) | `physAnsatzCircuit`, `physAnsatzCircuitOrder`, `allToAllAnsatzCircuit`, `pqcState` | Proved |
| Eq. `eq:cost`, `eq:output` (`L101–104`, `L151–154`) | `expectationVal`, `pauliZMatrix`, `pauliZExpect`, `pauliZVector` | Proved |
| Eq. `eq:param_shift` (`L107–110`) | `hasDerivAt_expectationVal_paramShift_ry`, `hasDerivAt_expectationVal_paramShift_rz`, `hasDerivAt_expectationVal_physAnsatz_paramShift` | Proved |
| Theorem 1 (`thm:locality`, `eq:pde_loss`, `eq:local_residual`, `L157–175`) | `theorem_1_locality_of_pde_residuals`, `theorem_1_nonvacuous` | Proved |
| Corollary (`eq:pde_bound`, `L177–182`) | `corollary_pde_bound_refuted_rz_matrixOrder`, `corollary_pde_bound_refuted_rz_allToAll`, `corollary_pde_bound_refuted_rz_circuitOrder`, `variance_deriv_discretePhysicsLoss_last_ry_le`, `corollary_pde_bound_refuted_active_ry`, `corollary_pde_bound_refuted_active_ry_refining_grid`, `corollary_standing_hyps_nonvacuous` | Refuted |
| Theorem 2 (`thm:narrowing`, `eq:vol_ratio`, `L189–201`) | `discretePhysicsLinearMap_surjective`, `discretePhysicsLinearMap_finrank_range`, `sublevelSet_volume_ratio_ge`, `theorem_2_volume_ratio_refuted`, `theorem_2_dimH_sublevel_refuted`, `theorem_2_dimH_zero_level_refuted`, `theorem_2_standing_hyps_nonvacuous`; output-space companions `output_zero_level_finrank`, `output_sublevel_volume_ratio_le` | Refuted (with valid output-space companions) |
| Combined Bound (`eq:combined_bound`, `L207–212`) | `variance_combined_loss_identity`, `combined_bound_covariance_cancellation`, `combined_bound_refuted_rz`, `combined_bound_refuted_active_ry` | Refuted |
| Section 4 gate counts (`L230`) | `physAnsatzCircuit_length`, `physAnsatzCircuitOrder_length`, `allToAllAnsatzCircuit_length`, `physAnsatz_length_le_allToAll`, `physAnsatz_length_lt_allToAll` | Proved |
| Section 5 PDE losses (`eq:discrete_physics`, `eq:heat`, `eq:burgers`, `eq:sv1`–`eq:sv2`, `L261–293`) | `discretePhysicsLoss_isLocal`, `heatResidual_isLocal`, `burgersResidual_isLocal`, `saintVenantFluxResidual_isLocal` | Proved |

## Formalization Notes

1. **Gate-ordering conventions in `eq:hea` (`main.tex:95`) and `eq:phys_ansatz` (`main.tex:223`):**
   In matrix-multiplication order (`R_Z` applied first, then `R_Y`, then nearest-neighbor CNOTs
   `W_nn`), the first-layer `R_Z` gates act diagonally on `|0⟩^{⊗n}` and contribute only a global
   phase, leaving every observable expectation strictly independent of those parameters (yielding
   vanishing gradient variance on both the nearest-neighbor and all-to-all ansätze:
   `Papers.arxiv_2604_09957.corollary_pde_bound_refuted_rz_matrixOrder` and
   `Papers.arxiv_2604_09957.corollary_pde_bound_refuted_rz_allToAll`). In circuit execution order
   (`R_Y` applied first, then `R_Z`, then `W_nn`), the final-layer `R_Z` gates commute with
   Pauli-`Z` measurement probabilities through the CNOT layer, so every `f_k` is strictly
   independent of the final-layer `R_Z` parameters
   (`Papers.arxiv_2604_09957.corollary_pde_bound_refuted_rz_circuitOrder`). Both conventions are
   formalized (`physAnsatzCircuit` and `physAnsatzCircuitOrder`); both yield the exact same depth-1
   output formula `f_k(φ) = ∏_{i ≤ k} cos(θ_i)` (`pauliZExpect_physAnsatz_depthOne`,
   `pauliZExpect_physAnsatzCircuitOrder_depthOne`).

2. **Non-linearity of squared PDE residuals and the Section 3.1 Corollary (`main.tex:177–182`,
   `arXiv:2604.09957`):**
   While Theorem 1 (`thm:locality`) holds — each squared residual `R_j(f(ψ))^2` depends only on the
   reduced density matrix of at most `2p + 1` qubits — the map `ψ ↦ f_k(ψ)^2` is quartic in the
   statevector and cannot be written as a linear expectation `⟨ψ|O|ψ⟩` for any operator `O`
   (`pauliZExpect_sq_not_linear_expectation`). Consequently, the local-observable lower bound of
   Cerezo et al. does not directly apply to `L_PDE`. Moreover, on the paper's own nearest-neighbor
   ansatz `U_phys` at shallow depth `L = 1` (which uses a sequential CNOT chain rather than a
   local 2-design alternating layered ansatz), the gradient variance with respect to the active
   `R_Y` angle `θ_{n-1}` is bounded above by `(((n - 2) Δx^2)⁻¹)^2 (3/8)^{n-2}`
   (`Papers.arxiv_2604_09957.variance_deriv_discretePhysicsLoss_last_ry_le`), decaying
   exponentially in `n` for any fixed `Δx > 0`
   (`Papers.arxiv_2604_09957.corollary_pde_bound_refuted_active_ry`) and even for the refining
   grid `Δx = 1/n` (`Papers.arxiv_2604_09957.corollary_pde_bound_refuted_active_ry_refining_grid`).
   Non-vacuity of the standing hypotheses is verified by
   `Papers.arxiv_2604_09957.corollary_standing_hyps_nonvacuous`.

3. **Parameter-space vs. output-space narrowing in Theorem 2 (`main.tex:189–201`,
   `arXiv:2604.09957`):**
   In `main.tex:199–201`, the proof sketch reasons about codimension-`N_c` constraints in output
   space `f ∈ [-1, 1]^n` and transfers the volume and dimension bounds to parameter space
   `P = [0, 2π)^{2nL}` via the implicit function theorem. Even though the `N_c = n - 2` linear
   constraints of `discretePhysicsLinearMap` are linearly independent with full row rank `n - 2`
   (`Papers.arxiv_2604_09957.discretePhysicsLinearMap_surjective`,
   `Papers.arxiv_2604_09957.discretePhysicsLinearMap_finrank_range`), the circuit map
   `φ ↦ f(φ)` has critical-point singularities where `rank(df)` drops: at depth `L = 1`, setting
   the single angle `θ_0 = π / 2` forces `f_k(φ) = 0` for all `k` simultaneously regardless of the
   remaining `2n - 1` angles. Thus `L_phys(φ) ≤ cos(θ_0)^2 / Δx^2`
   (`discretePhysicsLossParam_le_cos_sq`), yielding `Vol(P_ε) / Vol(P) ≥ (Δx / π) √ε`
   (`Papers.arxiv_2604_09957.sublevelSet_volume_ratio_ge`) and refuting `(ε / c_F)^{(n - 2)/2}`
   (`Papers.arxiv_2604_09957.theorem_2_volume_ratio_refuted`), while `dimH P_ε = 2n` for every
   `ε > 0` (`Papers.arxiv_2604_09957.theorem_2_dimH_sublevel_refuted`) and
   `dimH P_0 ≥ 2n - 1 > 2n - (n - 2)` even at `ε = 0`
   (`Papers.arxiv_2604_09957.theorem_2_dimH_zero_level_refuted`). Non-vacuity of all standing
   hypotheses is witnessed by `Papers.arxiv_2604_09957.theorem_2_standing_hyps_nonvacuous`. In
   contrast, the claimed codimension-`N_c` dimension and `(ε / c_A)^{N_c / 2}` volume-ratio bounds
   hold verbatim in *output space* `[-1, 1]^n` for every surjective linear residual operator
   (`output_zero_level_finrank`, `output_sublevel_volume_ratio_le`).

4. **Omitted covariance term in the Section 3.3 Combined Bound (`main.tex:207–212`,
   `arXiv:2604.09957`):**
   For a combined loss `L = L_data + λ L_PDE`, the exact gradient variance satisfies
   `Var[X + λ Y] = Var[X] + 2 λ Cov[X, Y] + λ^2 Var[Y]`
   (`Papers.arxiv_2604_09957.variance_combined_loss_identity`). Omitting the covariance
   cross-term allows anti-correlated gradients to cancel completely
   (`Papers.arxiv_2604_09957.combined_bound_covariance_cancellation`). On the paper's ansatz
   with `L_data = f_0` (`main.tex:255`) and `L_PDE = L_phys` (`eq:discrete_physics`), the combined
   gradient variance vanishes on dead `R_Z` angles
   (`Papers.arxiv_2604_09957.combined_bound_refuted_rz`) and decays exponentially on `θ_{n-1}`
   (`Papers.arxiv_2604_09957.combined_bound_refuted_active_ry`). No conditional derivation of
   Section 3.3 `eq:combined_bound` from the Section 3.1 Corollary (`eq:pde_bound`) and Section 3.2
   Theorem 2 (`thm:narrowing`) is included, as `eq:combined_bound` is itself directly disproved.

## Source & Attribution

- **Title:** *Mitigating Barren Plateaus in Variational Quantum Circuits through PDE-Constrained Loss Functions*
- **Author(s):** Prasad Nimantha Madusanka Ukwatta Hewage, Midhun Chakkravarthy, Ruvan Kumara Abeysekara
- **Copyright:** Copyright © 2026 Prasad Nimantha Madusanka Ukwatta Hewage, Midhun Chakkravarthy, Ruvan Kumara Abeysekara (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2604.09957 (`arXiv:2604.09957`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
