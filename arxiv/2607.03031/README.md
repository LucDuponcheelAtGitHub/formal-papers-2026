# Formalization of *Quantitative rapid boundary stabilization via modal decomposition and its application to the Allen--Cahn equation* (`arXiv:2607.03031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, intermediate lemma, proposition, theorem, and corollary in Shengquan Xiang, Yu Xiao, and Can Zhang, *"Quantitative rapid boundary stabilization via modal decomposition and its application to the Allen--Cahn equation"* (`arXiv:2607.03031v1`), verified cleanly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. All project declarations live inside `namespace Papers.arxiv_2607_03031`.

## Source & Attribution

- **Title**: *Quantitative rapid boundary stabilization via modal decomposition and its application to the Allen--Cahn equation*
- **Author(s)**: Shengquan Xiang, Yu Xiao, Can Zhang
- **Copyright**: Copyright © 2026 Shengquan Xiang, Yu Xiao, Can Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03031 (`arXiv:2607.03031v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 12 core compiled statements (Theorem 1.1, Corollaries 1.3 and 1.4, Lemmas 2.1 and 3.1, Proposition 3.2, Lemmas A.1–A.4, Propositions C.1–C.2) plus Remark 4.1 in `quantitative-rapid-stabilization-s.tex` are formalized faithfully on canonical `UnitIntervalL2`, `UnitIntervalH1`, `UnitIntervalH10`, `TauCeti.PDE.dirichletSemigroupL2`, `TauCeti.PDE.dirichletLaplacianL2`, `EuclideanSpace`, and `Matrix` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, `sorry`s, or external theorem pillars.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2607_03031.lean` | Umbrella `public import` re-exporting all 16 leaves |
| `Papers/arxiv_2607_03031/Defs.lean` | State spaces `H`, `H¹`, compatibility `(H)`, Dirichlet eigenbasis, modal matrices `A₀`, `B₀`, Ackermann gain `K`, feedback `K_λ`, `closedLoopMatrix`, `lyapunovMatrix`, `frequencyLyapunov`, and mild/strong PDE solution predicates |
| `Papers/arxiv_2607_03031/MatrixInverses.lean` | Lagrange inverse of `Matrix.vandermonde`, Gautschi row-sum / `L2Operator` norm bound, Schechter inverse of Cauchy matrices, and SISO Ackermann pole-placement characteristic polynomial identity |
| `Papers/arxiv_2607_03031/LowFrequencyEstimates.lean` | Kalman rank condition, Lemma 3.1 (`closedLoopMatrix_mulVec_eigenvector`), Cauchy eigenvector matrix `S`, `‖K‖₂` and `‖e^{Ft}‖₂` estimates, Lyapunov equation, and Proposition 3.2, Eq. (3.14) (`exists_lyapunov_eigenvalue_bounds`) |
| `Papers/arxiv_2607_03031/LinearHeat.lean` | Appendix A, Lemma A.1: Duhamel well-posedness and energy bounds for `y_t - y_{xx} = f` with homogeneous Dirichlet boundary data |
| `Papers/arxiv_2607_03031/HeatMaxPrinciple.lean` | Appendix A, Lemma A.2: parabolic maximum principle for transposition mild solutions with inhomogeneous boundary data |
| `Papers/arxiv_2607_03031/WellPosednessL2.lean` | 1D Agmon inequality, cubic Nemytskii `L²` bounds, step contraction bounds, and `L²` mild-solution uniqueness |
| `Papers/arxiv_2607_03031/EnergyEstimate.lean` | Uniform `L^∞(H) ∩ L²(H¹₀)` a priori energy estimates and Gronwall bounds for bounded-control solutions |
| `Papers/arxiv_2607_03031/WellPosednessL2Existence.lean` | Appendix A, Lemmas A.3 and A.4: Picard fixed-point local existence, maximal continuation, and `H`-blow-up alternatives for Lipschitz feedbacks and `L^∞` controls |
| `Papers/arxiv_2607_03031/WellPosednessH1.lean` | `H¹` mild/strong solution regularity helpers, commutator identities, and cubic forcing estimates in `H¹(0, 1)` |
| `Papers/arxiv_2607_03031/WellPosednessH1Strong.lean` | Section 2, Lemma 2.1: strong `C([s, T_H); H¹) ∩ C¹((s, T_H); H)` well-posedness under compatibility `(H)` with `H¹` blow-up alternative |
| `Papers/arxiv_2607_03031/ModalODEs.lean` | Section 2 modal ODE identities along strong solutions and low-/high-frequency coupling bounds |
| `Papers/arxiv_2607_03031/RapidStabilization.lean` | Section 4 frequency Lyapunov dissipation, `H¹` global continuation, `L² → H¹` smoothing bootstrap, Theorem 1.1 (`exists_quantitative_rapid_stabilization`), and Remark 4.1 (`exists_quantitative_rapid_stabilization_rpow`) |
| `Papers/arxiv_2607_03031/NullControllability.lean` | Appendix B dyadic feedback schedule and Corollary 1.3 (`exists_null_controllability_with_cost`) |
| `Papers/arxiv_2607_03031/CutoffStabilization.lean` | Appendix C smooth cut-off `chiCutoff`, `cutoffOp`, uniform Lipschitz estimate, Eq. (C.2), and Proposition C.1 (`cutoffFeedback_quantitative_stabilization`) |
| `Papers/arxiv_2607_03031/PeriodicCutoffFlow.lean` | Appendix C `T`-periodic cut-off feedback `periodicCutoffFeedback`, Step 3 Substep 1 squeeze Cauchy limit at `t → T⁻`, global flow `periodicClosedLoopFlow`, and Proposition C.2 (`exists_periodicCutoff_null_control_one_period`) |
| `Papers/arxiv_2607_03031/FiniteTimeStabilization.lean` | Appendix C Step 3 Substeps 2–3 uniform one-period smallness, finite-time null controllability in `2T`, uniform stability, and Corollary 1.4 (`exists_finite_time_stabilization`) |

## Main Results

| Source Result (`quantitative-rapid-stabilization-s.tex`) | Lean Declaration (`Papers.arxiv_2607_03031`) |
| :--- | :--- |
| Theorem 1.1 (Section 1.2, quantitative rapid stabilization) | `exists_quantitative_rapid_stabilization` |
| Corollary 1.3 (Section 1.2, null controllability with cost) | `exists_null_controllability_with_cost` |
| Corollary 1.4 (Section 1.2, finite-time stabilization) | `exists_finite_time_stabilization`, `periodicClosedLoopFlow_finite_time_stabilization` |
| Lemma 2.1 (Section 2, strong `H¹` well-posedness) | `existsUnique_maximal_controlledStrongSolOn`, `existsUnique_maximal_controlledStrongSolOn_shiftedModalFeedbackLaw` |
| Lemma 3.1 (Section 3.3, closed-loop eigenvectors) | `closedLoopMatrix_mulVec_eigenvector` |
| Proposition 3.2, Eq. (3.14) (Section 3.3, Lyapunov eigenvalue bounds) | `exists_lyapunov_eigenvalue_bounds` |
| Remark 4.1 (Section 4, `λ^{p/(p+1)}` cost) | `exists_quantitative_rapid_stabilization_rpow` |
| Lemma A.1 (Appendix A, linear heat `L²` well-posedness) | `existsUnique_dirichletHeatMildSolOn`, `dirichletHeatMildSolOn_norm_bounds` |
| Lemma A.2 (Appendix A, parabolic maximum principle) | `nonneg_inhomogHeatTranspositionSolOn` |
| Lemma A.3 (Appendix A, Lipschitz-feedback mild well-posedness) | `existsUnique_local_shiftedMildSol_lipschitzFeedback`, `existsUnique_maximal_shiftedMildSol_lipschitzFeedback` |
| Lemma A.4 (Appendix A, bounded-control mild well-posedness) | `existsUnique_local_shiftedMildSol_boundedControl`, `existsUnique_maximal_shiftedMildSol_boundedControl` |
| Proposition C.1 (Appendix C, cut-off rapid stabilization) | `cutoffFeedback_quantitative_stabilization` |
| Proposition C.2 (Appendix C, periodic cut-off null controllability) | `exists_periodicCutoff_null_control_one_period`, `periodicClosedLoopFlow_propC1_and_propC2` |

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, corollaries, and Remark 4.1 in Shengquan Xiang, Yu Xiao, and Can Zhang, *"Quantitative rapid boundary stabilization via modal decomposition and its application to the Allen--Cahn equation"* (`quantitative-rapid-stabilization-s.tex`, `arXiv:2607.03031v1`) are formalized cleanly as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Proposition 3.2 and Eq. (3.14)**: In Section 3.3 of the source preprint, the quantitative eigenvalue bounds for the shifted Lyapunov matrix `P` are displayed as Eq. (3.14) inside Proposition 3.2 (the equation itself carries the LaTeX label in the source TeX, while the proposition header is unlabeled). The Lean theorem `Papers.arxiv_2607_03031.exists_lyapunov_eigenvalue_bounds` formalizes Proposition 3.2 and Eq. (3.14).
