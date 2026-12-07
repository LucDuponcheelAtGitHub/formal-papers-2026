# Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Grégoire Lambrecht and Mathieu Laurière, *"Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories"* (`arXiv:2606.09302v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor notational and hypothesis discrepancies observed while formalizing Grégoire Lambrecht and Mathieu Laurière, *"Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories"* (`arXiv:2606.09302v2`, `body.tex`).

### 1. Missing Query Initialization Argument in Definition 5 (Section 2.2)

- **Source statement**: In Definition 5 (Section 2.2 of `arXiv:2606.09302v2`, `body.tex`), both local and global identifiability of the optimal control write `φ_γ(x̄₀, Σ₀) = F(γ₁, ψ_γ(ℐ))` for a map `F` that does not take the query initialization `(x̄₀, Σ₀)` as an input.
- **Note**: Because the costate component `(R⁻¹ Bᵀ r)(t)` of `φ_γ(x̄₀, Σ₀)` depends linearly on `x̄₀` (and `φ_γ(x̄₀¹, Σ₀¹) ≠ φ_γ(x̄₀², Σ₀²)` in general even for `i = 1, 2 ∈ {1, …, k}`), a function of `(γ₁, ψ_γ(ℐ))` alone cannot output `φ_γ(x̄₀, Σ₀)` simultaneously for distinct query initializations `(x̄₀, Σ₀)`.
- **Counterexample**: In `Papers/arxiv_2606_09302/Examples.lean`, `controlMap_depends_on_query_initialCondition` exhibits an admissible 2D parameter tuple `example2DQuerySensitivityParams` (`n = 2`, `T = 1`, `A = diag(1, 2)`, `B = I₂`, `σ = (1/5) I₂`, `R = I₂`, `Q = Q_T = Q̄ = 0`, `Q̄_T = I₂`) and two initial conditions `(e₁, I₂)` and `(e₂, [[1, 1/2], [1/2, 1]])` for which `(controlMap 1 example2DQuerySensitivityParams (example2DInit 0)).1 1 ≠ (controlMap 1 example2DQuerySensitivityParams (example2DInit 1)).1 1`.
- **Formalization**: `LocallyIdentifiableControl` and `GloballyIdentifiableControl` in `Papers/arxiv_2606_09302/Equilibrium.lean` pass the query initialization `(x̄₀, Σ₀)` as an explicit argument to `F : LQGDynamics n → ... → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ...`.

### 2. Symmetry Assumption on `K_T` in Theorem 8 (Appendix A)

- **Source statement**: Theorem 8 in Appendix A of `arXiv:2606.09302v2` (`body.tex`) assumes `K_T ∈ 𝕊^n_+` (the cone of symmetric positive-semidefinite matrices), whereas Theorem 4 (Section 3.2.2) applies it to `K_T = (1/2) R⁻¹ Bᵀ Q̄_T`.
- **Note**: Even when `R ∈ 𝕊^n_{++}` and `Q̄_T ∈ 𝕊^n_+` with `B = I_n`, the product `(1/2) R⁻¹ Bᵀ Q̄_T` is positive semidefinite as a quadratic form (`∀ x, 0 ≤ x ⬝ᵥ (K_T *ᵥ x)`) via similarity to `R^{-1/2} Q̄_T R^{-1/2}` and satisfies `det((1/2) R⁻¹ Bᵀ Q̄_T Z̃_T - I_n) ≠ 0` by similarity conjugation from `det((1/2) Q̄_T Z_T - I_n) ≠ 0`, but need not be symmetric when `R⁻¹` and `Q̄_T` do not commute.
- **Witness & Formalization**: `asymmetric_posSemidef_unit_witness` in `Papers/arxiv_2606_09302/RiccatiBVP.lean` verifies that `isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef` holds for asymmetric positive-semidefinite `C`, and `exists_linearBVP_of_forwardRiccati` / `linearBVP_decoupling_formula` require only `(K_T * W T - 1).det ≠ 0` without assuming symmetry of `K_T`.

## Source & Attribution

- **Title**: *Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories*
- **Author(s)**: Grégoire Lambrecht, Mathieu Laurière
- **Copyright**: Copyright © 2026 Grégoire Lambrecht, Mathieu Laurière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09302 (`arXiv:2606.09302v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All theoretical results in Sections 2–4 and Appendix A of `arXiv:2606.09302v2` (`body.tex`) are formalized in full generality for arbitrary finite state dimension `n` and trajectory count `k` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Forward-Backward Nash Equilibrium Well-Posedness (Section 2, Section 3.1 & Appendix A)**: Existence, uniqueness, `C¹` regularity, and positive-semidefiniteness/positive-definiteness of the backward matrix Riccati equation (`Theorem 1`), the covariance Lyapunov differential equation, and the coupled mean-costate two-point boundary value problem decoupled via a forward matrix Riccati equation (`Theorem 2`), together with linearity and invertibility of the initial-to-terminal mean map `x̄₀ ↦ x̄_T` (`Lemma 1`) and supporting Riccati comparison/decoupling theorems (`Theorems 7–8` in Appendix A).
- **Trajectory Invariance & Equivalence Classes (Section 3.2)**: Exact trajectory invariance under actuation normalization `(B, R) ↦ (I_n, (Bᵀ)⁻¹ R B⁻¹)` (`Theorem 3`), cost consistency from equal transformed controls (`Lemma 2`), invariance of both the control mapping `φ_γ` and trajectory mapping `ψ_γ` when `(Q̃, Q̃_T, Q̃̄, Q̃̄_T, 𝒜)` coincide (`Theorem 4`), positive scalar scaling invariance (`Remark 1`), and an explicit two-dimensional witness showing that `Q'` need not be positive semidefinite when only `𝒜` is matched (`Remark 2`).
- **Local and Global Control Identifiability & Constructive SDP Cost Recovery (Section 4)**: Covariance excitation class `Γ̂₁(ℐ)` (`Definition 8`), minimum trajectory count `k ≥ min(2, n)` (`Remark 3`), normal-equation identification of `P̃(t) = R⁻¹ Bᵀ P(t)` (`Lemma 3`) and local identifiability of the optimal control (`Theorem 5`), time-derivative excitation class `Γ̂₂` (`Definition 9`, `Remark 4`), identification of `(𝒜, Q̃, Q̃_T)` (`Lemma 4`, noting `Remark 5` that only covariance trajectories are used) and `(Q̃̄, Q̃̄_T)` (`Lemma 5`), constructive minimum-norm semidefinite programming recovery of consistent admissible cost tuples (`Theorem 6`), and global identifiability of the optimal control for arbitrary initializations in `ℝⁿ × 𝕊^n_+` (`Corollary 1`).
- **Analytical Two-Dimensional Witness (Section 5 scope)**: Section 5 of `arXiv:2606.09302v2` presents numerical discretization experiments; `Papers/arxiv_2606_09302/Examples.lean` provides an explicit two-dimensional (`n = 2`, `k = 2`, `T = 1`) analytical witness proving joint membership in `Γ̂₁(ℐ) ∩ Γ̂₂` with linearly independent initial means and instantiating the main identifiability and SDP cost-recovery theorems (`example2DParams_joint_identifiable`), while omitting the numerical simulation tables and plots.

## Module Organization

| Paper Reference (`arXiv:2606.09302v2`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2, Definition 1, Section 3.2.2, Remark 1 | `Papers/arxiv_2606_09302/Defs.lean` | `LoewnerGE`, `LQGDynamics`, `LQGCost`, `LQGCoefficients`, `admissibleParamSet`, `tildeOp`, `tildeQ`, `tildeQT`, `tildeQBar`, `tildeQTBar`, `conjDrift` |
| Section 2, Section 4.2–4.3 (Kronecker & normal equations) | `Papers/arxiv_2606_09302/Kronecker.lean` | `eq_kroneckerComm_iff_forall_mulVec_vec`, `lyapunovKronRow`, `stackedLyapunovKron`, `rank_lyapunovKronRow_le`, `rank_stackedLyapunovKron_fin_one_lt_sq`, `stackedTranspose`, `stackedLeftKron`, `inv_transpose_mul_self_mulVec_transpose_mulVec` |
| Section 2.1, Section 3.1 (linear & Lyapunov ODEs) | `Papers/arxiv_2606_09302/LinearODE.lean` | `exists_vec_linear_ode_Icc`, `exists_fundamentalMatrix_Icc`, `exists_lyapunov_ode_Icc`, `isSymm_of_lyapunov_ode`, `posSemidef_of_lyapunov_ode`, `posDef_of_lyapunov_ode` |
| Section 3.2.2 (Remark 2) & Section 4.3 (Theorem 6 SDP engine) | `Papers/arxiv_2606_09302/SDP.lean` | `exists_posDef_conjDrift_eq_not_admissibleCost`, `sdpConstraintMatrix`, `sdpFeasibleSet`, `existsUnique_sdpMinimizer`, `sdpMinimizer`, `sdpRecoveredCost_sdpMinimizer_mem_and_tilde_eq` |
| Appendix A, Theorem 7 | `Papers/arxiv_2606_09302/Riccati.lean` | `IsBackwardRiccatiSolOn`, `exists_backwardRiccati_Icc`, `eqOn_Icc_of_generalRiccati_terminal`, `IsBackwardRiccatiIntegralSolIic`, `eqOn_Iic_of_isBackwardRiccatiIntegralSolIic` |
| Appendix A, Theorem 8 | `Papers/arxiv_2606_09302/RiccatiBVP.lean` | `isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef`, `IsForwardRiccatiSolOn`, `IsLinearBVPSolOn`, `exists_linearBVP_of_forwardRiccati`, `linearBVP_decoupling_formula` |
| Section 2.1–2.2 (Definitions 2–7), Section 3.1 (Theorems 1–2, Lemma 1) | `Papers/arxiv_2606_09302/Equilibrium.lean` | `IsNashEquilibrium`, `existsUnique_riccatiP`, `riccatiP`, `existsUnique_sigmaTraj`, `existsUnique_meanCostateBVP`, `existsUnique_nashEquilibrium`, `trajectoryMap`, `controlMap`, `obsOperator`, `LocallyIdentifiableControl`, `GloballyIdentifiableControl`, `IdentifiableQuantity`, `ConsistentCost`, `terminalMeanLinEquiv`, `linearIndependent_terminalMean_of_linearIndependent` |
| Section 3.2 (Theorems 3–4, Lemma 2, Remark 1) | `Papers/arxiv_2606_09302/Invariance.lean` | `actuationNormalizedParams`, `trajectoryMap_actuationNormalizedParams_eqOn`, `consistentCost_of_controlMap_eqOn`, `tildeRiccati_hasDerivWithinAt`, `controlMap_eqOn_of_tilde_and_conjDrift_eq`, `consistentCost_of_tilde_and_conjDrift_eq`, `consistentCost_of_pos_smul` |
| Section 4.2–4.3 (Definitions 8–9, Remarks 3–5, Lemmas 3–5, Theorems 5–6, Corollary 1) | `Papers/arxiv_2606_09302/Identifiability.lean` | `obsCovMatrix`, `hatGamma1`, `two_le_card_of_nonempty_hatGamma1`, `tildeP_identifiable`, `locallyIdentifiableControl_of_mem_hatGamma1`, `tildePDerivAlg`, `hatGamma2`, `mem_hatGamma2_of_isUnit_tildePDerivAlg`, `conjDrift_tildeQ_tildeQT_identifiable`, `tildeQBar_tildeQTBar_identifiable`, `sdp_consistent_cost_recovery`, `globallyIdentifiableControl_of_mem_hatGamma1_inter_hatGamma2` |
| Section 5 (2D witness) & Definition 5 sharpness | `Papers/arxiv_2606_09302/Examples.lean` | `example2DParams`, `example2DInit`, `example2DParams_mem_hatGamma1`, `example2DParams_mem_hatGamma2`, `example2DParams_joint_identifiable`, `controlMap_depends_on_query_initialCondition` |
| Root export | `Papers/arxiv_2606_09302.lean` | Re-exports all modules in `Papers.arxiv_2606_09302` |
