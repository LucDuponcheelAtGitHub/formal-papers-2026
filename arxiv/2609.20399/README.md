# SIPHy: Sparse Identification of Port-Hamiltonian Systems from Noisy Data (`arXiv:2609.20399`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of Håkon Noren Myhr, Sølve Eidnes, and
J. Nathan Kutz, *SIPHy: Sparse identification of port-Hamiltonian systems from noisy data*
(`arXiv:2609.20399`).

## Formalization Notes

1. **Knot-index offset in Theorem 4.1 (Eq. (8) vs. Eq. (12))**:
   - **Source location**: Section 4.1 (Eq. (6), time-varying Hamiltonian system) and Section 4.2 (Theorem 4.1, Eq. (8), continuity constraint).
   - **Note**: In Section 4.1 (Eq. (6)), segment $k \in \{0, \dots, K-1\}$ is $[T_k, T_{k+1})$ with coefficient vector $\mathbf{a}^{(k)}$ and knots $0 = T_0 < T_1 < \dots < T_K = T$. In Section 4.2 (Eq. (7)), $\mathbf{z}_k := \mathbf{z}(T_k)$ and $\mathbf{C}_k$ is defined at knot $T_k$. However, Theorem 4.1 (Eq. (8)) writes $\mathbf{C}_k(\mathbf{a}^{(k+1)} - \mathbf{a}^{(k)}) = 0$ at knot $T_k$ (and its proof sets $\mathbf{a}^- := \mathbf{a}^{(k)}$ and $\mathbf{a}^+ := \mathbf{a}^{(k+1)}$), whereas $\mathbf{a}^{(k)}$ and $\mathbf{a}^{(k+1)}$ meet at $T_{k+1}$ rather than $T_k$ (and at $k = K - 1$ there is no $\mathbf{a}^{(K)}$). In Section 4.4 (Eq. (12)), the constraint at knot $T_k$ ($k \ge 1$) is written with the matching index $\mathbf{C}_k(\mathbf{a}^{(k)} - \mathbf{a}^{(k-1)}) = 0$.
   - **Counterexample**: `Papers.arxiv_2609_20399.counterexample_shifted_knot_index_not_differentiableAt` in [`Papers/arxiv_2609_20399/FlowSplineContinuity.lean`](Papers/arxiv_2609_20399/FlowSplineContinuity.lean) constructs a two-segment Hamiltonian trajectory on $[0, 2]$ ($d = 1$, $T_0 = 0, T_1 = 1, T_2 = 2$, $\Lambda(z) = z$, $\mathbf{a}^{(0)} = (1, 0)^\top$, $\mathbf{a}^{(1)} = (0, 0)^\top$) that satisfies $\mathbf{C}_1(\mathbf{a}^{(2)} - \mathbf{a}^{(1)}) = 0$ at $T_1 = 1$ with $\mathbf{a}^{(2)} = \mathbf{a}^{(1)}$ yet fails to be differentiable at $T_1 = 1$.
   - **Formalized statement**: `Papers.arxiv_2609_20399.hamiltonianFlowSpline_contDiffOn` (and `hamiltonianFlowSpline_contDiffOn_Ioo`) in [`Papers/arxiv_2609_20399/FlowSplineContinuity.lean`](Papers/arxiv_2609_20399/FlowSplineContinuity.lean) imposes $\mathbf{C}_{k+1}(\mathbf{a}^{(k+1)} - \mathbf{a}^{(k)}) = 0$ at each interior knot $T_{k+1}$ ($k + 1 < K$), proving $\mathbf{z} \in C^3([T_0, T_K], \mathbb{R}^n)$.

## Source & Attribution

- **Title**: *SIPHy: Sparse identification of port-Hamiltonian systems from noisy data*
- **Author(s)**: Håkon Noren Myhr, Sølve Eidnes, J. Nathan Kutz
- **Copyright**: Copyright © 2026 Håkon Noren Myhr, Sølve Eidnes, J. Nathan Kutz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20399 (`arXiv:2609.20399v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, propositions, theorems, remarks, and structural identities in Sections 3, 4, 5.1, 5.2, and Appendix C of `arXiv:2609.20399` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical numerical benchmarks, Python library calls (PySINDy, SciPy, Diffrax, Optuna), and experimental datasets (Section 5 tables and plots, Appendices A–B hyperparameter tuning protocols) are computational experiments rather than mathematical theorems and are out of scope.
- **Statement notes**: See `## Formalization Notes` for a knot-index offset note regarding Theorem 4.1 (Eq. (8) vs. Eq. (12)), together with a compiling two-segment counterexample and the index-aligned theorem.

## Module Structure

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_20399`) |
|:--- |:--- |:--- |
| Section 3.1 (Eq. (1)): Canonical port-Hamiltonian block form & energy balance | [`Papers/arxiv_2609_20399/PortHamiltonianRegression.lean`](Papers/arxiv_2609_20399/PortHamiltonianRegression.lean) | `canonicalJ`, `diagR`, `diagR_posSemidef_iff`, `phVectorField_canonical_inl`, `phVectorField_canonical_inr`, `dotProduct_gradH_phVectorField_canonical`, `H_le_H_of_canonical_input_eq_zero`, `H_eq_H_of_canonical_conservative` |
| Section 3.2 (Eq. (3)): Linear least-squares reformulation & multi-snapshot stacking | [`Papers/arxiv_2609_20399/PortHamiltonianRegression.lean`](Papers/arxiv_2609_20399/PortHamiltonianRegression.lean) | `siphyTheta`, `phVectorField_eq_siphyTheta_mulVec`, `siphyStackedTheta`, `siphyStackedYDot`, `sum_sq_sub_siphyTheta_eq_stacked`, `stacked_residual_eq_zero_of_ph` |
| Remark 3.1: Kronecker-product extension for linearly parametrized dissipation $\mathbf{R}(\mathbf{x})$ | [`Papers/arxiv_2609_20399/PortHamiltonianRegression.lean`](Papers/arxiv_2609_20399/PortHamiltonianRegression.lean) | `dampingBasisVec`, `linearDamping_mulVec_eq_kronecker` |
| Section 3.3 (Eq. (4), Algorithm 1): Convexity & passivity of bound-constrained STLSQ refit | [`Papers/arxiv_2609_20399/PortHamiltonianRegression.lean`](Papers/arxiv_2609_20399/PortHamiltonianRegression.lean) | `stlsqRidgeObj`, `nonnegDampingOrthant`, `convexOn_stlsqRidgeObj`, `diagR_posSemidef_of_mem_nonnegDampingOrthant`, `isMinOn_nonnegDampingOrthant_of_isMinOn_univ` |
| Section 4.1 (Eq. (5)): Restricted multi-index set $\mathcal{R}_p$ cardinality | [`Papers/arxiv_2609_20399/FlowSplineContinuity.lean`](Papers/arxiv_2609_20399/FlowSplineContinuity.lean) | `lowerMultiIndexSet`, `pureEvenMultiIndexSet`, `restrictedMultiIndexSet`, `card_simplexMultiIndexSet`, `card_restrictedMultiIndexSet` |
| Section 4.2 (Theorem 4.1): Linear continuity condition for global $C^3$ flow splines | [`Papers/arxiv_2609_20399/FlowSplineContinuity.lean`](Papers/arxiv_2609_20399/FlowSplineContinuity.lean) | `basisJac1`, `basisJac2`, `basisJac3`, `continuityMatrix`, `segment_contDiffOn_and_derivs`, `knot_gluing_contDiffOn`, `hamiltonianFlowSpline_contDiffOn_Ioo`, `hamiltonianFlowSpline_contDiffOn`, `counterexample_shifted_knot_index_not_differentiableAt` |
| Section 4.2 (Remark 4.2): SVD null-space parameterization of admissible coefficient updates | [`Papers/arxiv_2609_20399/FlowSplineContinuity.lean`](Papers/arxiv_2609_20399/FlowSplineContinuity.lean) | `trailingColIdx`, `trailingOrthogonalCols`, `continuityMatrix_mulVec_update_eq_zero`, `exists_svd_admissible_parameterization` |
| Section 4.3 (Theorem 4.3): Linear coercivity & boundedness of sublevel sets and trajectories | [`Papers/arxiv_2609_20399/PolynomialCoercivity.lean`](Papers/arxiv_2609_20399/PolynomialCoercivity.lean) | `evalMonomial`, `restrictedPolyHamiltonian`, `leadingEvenSum_ge_norm_pow`, `abs_lowerOrderSum_le`, `restrictedPolyHamiltonian_growth`, `restrictedPolyHamiltonian_tendsto_cobounded`, `restrictedPolyHamiltonian_isNormCoercive`, `isBounded_sublevel_restrictedPolyHamiltonian`, `isBounded_range_of_const_restrictedPolyHamiltonian`, `isBounded_range_of_conservative_phTrajectory` |
| Section 5.1 (Mass–spring chain with boundary actuation), Section 5.2 (Identification from experimental data), Appendix C (Eq. (13)) | [`Papers/arxiv_2609_20399/PortHamiltonianRegression.lean`](Papers/arxiv_2609_20399/PortHamiltonianRegression.lean) | `massSpringStiffness`, `dotProduct_massSpringStiffness_mulVec`, `massSpringStiffness_posSemidef`, `massSpringStiffness_posDef`, `isPortHamiltonian_massSpring`, `isPortHamiltonianTrajectoryOn_uniformScaling_iff`, `sampleMean`, `totalVariance`, `totalVariance_add_const`, `totalVariance_linearIsometryEquiv` |
