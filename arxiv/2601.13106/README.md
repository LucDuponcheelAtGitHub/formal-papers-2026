# Product-State Approximation Algorithms for the Transverse Field Ising Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Product-State Approximation Algorithms for the Transverse Field Ising Model* by Vincenzo Lipardi, David Mestel, and Georgios Stamoulis (`arXiv:2601.13106`). Every definition, algorithm, lemma, theorem, corollary, certified numerical approximation bound, and optimality gap in the compiled source (`main.tex`) is proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Product-State Approximation Algorithms for the Transverse Field Ising Model*
- **Author(s)**: Vincenzo Lipardi, David Mestel, Georgios Stamoulis
- **Copyright**: Copyright © 2026 Vincenzo Lipardi, David Mestel, Georgios Stamoulis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13106 (`arXiv:2601.13106v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2601_13106` and are re-exported by `Papers/arxiv_2601_13106.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2601_13106/Model.lean` | Single-qubit Bloch representation, `n`-qubit Pauli operators and product states, `TFIMInstance`, `H_TFIM' = H_Z + H_X`, affine shift equivalence to `H_TFIM`, variational optima (`tfimOpt`, `tfimOptZ`, `tfimOptProd`), Section 2 Remark 1. |
| `Papers/arxiv_2601_13106/SocSdp.lean` | Anticommutation trade-off (Lemma 1), SOC-SDP relaxation and Gram factorization (Definition 1), relaxation validity `OPT ≤ SDP` (Lemma 2), Grothendieck's identity (Lemma 3), and certified bounds `0.87856 < α_GW < 0.87857` (Definition 2). |
| `Papers/arxiv_2601_13106/Warmup.lean` | Cycle frustration (Section 2 Remark 2), MaxCut specialization with repaired sign and counterexample (Section 2 Remark 3), and the Section 3 warm-up `0.7154` two-candidate algorithm (Theorem 1). |
| `Papers/arxiv_2601_13106/NumericalBounds.lean` | Edge ratios `R_B`, `β` (Definition 3), `R_C`, `β(q)`, and certified rational bounds `0.71677 < β < 0.71678`, `0.8156 < β(0.6312)`, and `β(0.6313) < 0.81565`. |
| `Papers/arxiv_2601_13106/RoundingAB.lean` | Algorithms A and B (Lemmas 4–9, Theorems 2–3) and the two-candidate `0.786` combination `γ ∈ (0.78601, 0.78602)` (Theorem 4). |
| `Papers/arxiv_2601_13106/Interpolation.lean` | Section 6 Algorithm C (Lemmas 10–11), monotonicity and Lipschitz continuity of `β(q)`, unique root `q* ∈ (0.6312, 0.6313)` with `β(q*) ∈ (0.8156, 0.81565)` (Theorem 5), and minimax optimality `inf_p sup_q Q(p, q) = β(q*)`. |
| `Papers/arxiv_2601_13106/TriangleGap.lean` | Section 7 3-qubit triangle instance, full 8-eigenvalue orthogonal eigenbasis and `OPT = 18/5`, algebraic proof of `OPT_prod = 169/50` (Lemma 12), the `169/180` upper bound (Corollary 1), and a joint non-vacuity witness. |

## Upstream Reuse

The formalization reuses canonical definitions and theorems directly from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`, including:

- `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`
- `Matrix.PosSemidef.trace_mul_nonneg` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`)
- `Real.goemansWilliamsonConstant`, `Real.lt_goemansWilliamsonConstant`, `Real.goemansWilliamsonConstant_mul_le_arccos`, `Real.cos_bound_ten`, `Real.sin_bound_ten` (`CslibFrontier.Foundations.Analysis.SpecialFunctions.*`)
- `Cslib.Algorithms.Lean.MaxCut.hyperplaneSide`, `integral_hyperplaneSide_ne`, `measurableSet_hyperplaneSide_ne`, `integrable_ite_const`, `ProbabilityTheory.stdGaussian` (`CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`)
- `NormedSpace.isCompact_unitSphereFun`, `NormedSpace.exists_isMaxOn_unitSphereFun` (`CslibFrontier.Foundations.Analysis.Normed.UnitSphere`)
- `Matrix.IsHermitian.eigenvalues₀_add_le`, `Matrix.PosSemidef.sqrt_mul_transpose_sqrt` (`TauCeti.Analysis.Matrix.*`)

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_13106.*`) |
| :--- | :--- |
| Section 2.1 TFIM & `H_TFIM'` (`main.tex:134-193`) | `TFIMInstance`, `projZ`, `projX`, `hamiltonianTFIM`, `hamiltonianZ`, `hamiltonianX`, `hamiltonianTFIM'`, `hamiltonianTFIM'_eq_affine_shift`, `maxEigenvalue_hamiltonianTFIM'_eq`, `tfimOpt`, `tfimOptZ`, `tfimOptProd` |
| Section 2, Remark 1 (`main.tex:195-198`) | `projZ_isProjector_iff`, `projZ_posSemidef_iff` |
| Section 2, Remark 2 (`main.tex:201-204`) | `frustrated_walk_no_gauge` |
| Section 2, Remark 3 (`main.tex:206-208`) | `maxEigenvalue_antiferro_eq_maxCut` (repaired sign), `ferro_triangle_ne_maxCut` (counterexample to literal sign) |
| Section 3 Field & Ising Solutions (`main.tex:231-267`) | `fieldProductState`, `fieldProductState_lower_bound`, `isingRoundedState`, `isingRoundedState_expected_lower_bound`, `exists_isingProductState_lower_bound` |
| Section 3, Theorem 1 (`main.tex:268-323`) | `warmupRatio`, `warmupRatio_bounds`, `warmup_balancing_ineq`, `warmup_two_candidate_expected_approx`, `warmup_two_candidate_approx` |
| Section 4, Lemma 1 (`anticomm`, `main.tex:332-349`) | `anticomm_tradeoff` |
| Section 4, Definition 1 (`def:socsdp`, `main.tex:368-385`) | `SocSdpMatrixFeasible`, `SocSdpSolution`, `exists_socSdpSolution_of_matrixFeasible`, `sdpEdgeObj`, `sdpFieldObj`, `sdpObj`, `sdpOpt`, `exists_optimal_socSdpSolution` |
| Section 4, Lemma 2 (`sdpopt`, `main.tex:395-438`) | `densityMatrix_to_socSdpMatrixFeasible`, `densityMatrix_to_socSdpSolution`, `tfimOpt_le_sdpOpt` |
| Section 5, Algorithm A (`alg:A`, `main.tex:462-474`) | `algAState`, `isProductState_algAState` |
| Section 5, Lemma 3 (`grothendieck`, `main.tex:479-486`) | `grothendieckK`, `hyperplaneSign`, `grothendieck_identity` |
| Section 5, Definition 2 (`GW`, `main.tex:496-503`) | `ratioA`, `alphaGW`, `exists_isMinOn_ratioA`, `lt_alphaGW`, `alphaGW_lt` |
| Section 5, Lemma 4 (`alg_A_fields`, `main.tex:507-517`) | `algA_projX`, `algA_field_contribution` |
| Section 5, Lemma 5 (`alg_A_edges`, `main.tex:519-543`) | `algA_edge_contribution`, `algA_total_edge_contribution` |
| Section 5, Theorem 2 (`thm:A`, `main.tex:548-554`) | `algA_approx` |
| Section 5, Algorithm B (`alg:B`, `main.tex:563-578`) | `algBState`, `algBState_bloch_norm_sq`, `isProductState_algBState` |
| Section 5, Lemma 6 (`alg_B_fields`, `main.tex:584-597`) | `algB_projX`, `algB_field_contribution` |
| Section 5, Lemma 7 (`Bedges`, `main.tex:599-613`) | `algB_edge_expectation` |
| Section 5, Lemma 8 (`alpha_t`, `main.tex:617-624`) | `alpha_mul_ge_t_sq` |
| Section 5, Definition 3 (`beta`, `main.tex:626-634`) | `ratioB`, `betaConst`, `exists_isMinOn_ratioB`, `lt_betaConst`, `betaConst_lt` |
| Section 5, Lemma 9 (`alg_B_edges`, `main.tex:640-659`) | `algB_edge_contribution`, `algB_total_edge_contribution` |
| Section 5, Theorem 3 (`thm:B`, `main.tex:663-668`) | `algB_approx` |
| Section 5, Theorem 4 (`thm:A+B`, `main.tex:677-765`) | `gammaAB`, `gammaAB_bounds`, `two_candidate_balancing_ineq`, `two_candidate_rounding_expected_sdp`, `two_candidate_rounding_expected_approx`, `two_candidate_rounding_approx` |
| Section 6, Algorithm C (`alg:C`, `main.tex:774-786`) | `algCState`, `algCState_bloch_norm_sq`, `isProductState_algCState`, `algCState_zero`, `algCState_one` |
| Section 6, Lemma 10 (Field Lemma, `main.tex:792-808`) | `algC_projX`, `algC_field_contribution` |
| Section 6, Lemma 11 (Ising Lemma, `main.tex:812-847`) | `ratioC`, `betaParam`, `algC_edge_expectation`, `alphaC_mul_ge`, `algC_edge_contribution`, `algC_total_edge_contribution`, `algC_approx`, `betaParam_zero`, `betaParam_one` |
| Section 6, Theorem 5 (`interp-opt`, `main.tex:866-868`) | `existsUnique_interpRoot`, `qStar`, `qStar_bounds`, `betaParam_qStar_bounds`, `interp_opt_expected_sdp`, `interp_opt_expected_approx`, `interp_opt_approx` |
| Section 6, Minimax Optimality (`main.tex:870-876`) | `interpQ`, `minimax_no_advantage`, `minimax_delta_eq` |
| Section 7, Triangle Instance & Spectrum (`main.tex:918-934`) | `triangleInstance`, `triangleEigval`, `triangleEigvec`, `triangleEigvec_isEigenvector`, `triangle_opt_eq` |
| Section 7, Lemma 12 (`OPT_prod = 169/50`, `main.tex:938-1028`) | `triangle_bloch_bound`, `triangle_productState_le`, `triangleOptimalProductState`, `triangleOptimalKet`, `pureState_triangleOptimalKet_eq`, `expectVal_triangleOptimalProductState`, `triangle_optProd_eq` |
| Section 7, Corollary 1 (`169/180` gap, `main.tex:1029-1039`) | `triangle_optProd_div_opt`, `no_product_state_approx_exceeds_169_180` |
| Joint Non-Vacuity Witness | `nonvacuity_witness_triangle` |

## Formalization Notes

1. **Sign convention in Section 2, Remark 3 (`main.tex:206-208`, `arXiv:2601.13106`)**:
   Remark 3 states that when all $h_i = 0$ and all $J_{ij} = -1$, $\lambda_{\max}(H_{\mathrm{TFIM}'}) = \textsc{MaxCut}(G)$. Under Equation (2) (`main.tex:154`), $\Pi_{ij}^Z = \frac{1}{2}(\mathbb{I} - J_{ij} Z_i Z_j)$, so $J_{ij} = -1$ rewards aligned spins ($z_i = z_j$) rather than cut edges ($z_i \neq z_j$), whereas antiferromagnetic couplings $J_{ij} = +1$ yield $\textsc{MaxCut}(G)$. Both facts are formalized under standard Lean axioms: `Papers.arxiv_2601_13106.ferro_triangle_ne_maxCut` proves that on the unweighted triangle $K_3$ with $h = 0$ and $J_{ij} = -1$, $\lambda_{\max}(H_{\mathrm{TFIM}'}) = 3 \neq 2 = \textsc{MaxCut}(K_3)$, and `Papers.arxiv_2601_13106.maxEigenvalue_antiferro_eq_maxCut` proves the intended identity $\lambda_{\max}(H_{\mathrm{TFIM}'}) = \textsc{MaxCut}(G)$ for $h = 0$ and $J_{ij} = +1$.

2. **Section 7 prose terminology and algebraic completion (`main.tex:915-1017`, `arXiv:2601.13106`)**:
   The prose at `main.tex:63` and `main.tex:915` refers to the 3-qubit triangle instance as "purely ferromagnetic", while `main.tex:925` explicitly specifies $J_{01} = J_{12} = J_{02} = +1$ (defined as antiferromagnetic at `main.tex:152`) and all subsequent Section 7 formulas (`main.tex:929-1039`) use $J_{ij} = +1$. Our formalization `triangleInstance` follows the explicit specification $J_{ij} = +1$; conversely, `Papers.arxiv_2601_13106.triangle_ferro_ne_section6` confirms that taking $J_{ij} = -1$ yields $\mathrm{OPT}_{\mathrm{prod}} \ge 39/10 \neq 169/50$ and $\mathrm{OPT} \ge 39/10 \neq 18/5$. In addition, where the proof of Section 7, Lemma 12 (`main.tex:1016`) leaves the case with all $z_i \neq 0$ to numerical optimization, `Papers.arxiv_2601_13106.triangle_bloch_bound` and `Papers.arxiv_2601_13106.triangle_optProd_eq` establish $\mathrm{OPT}_{\mathrm{prod}} = 169/50$ via a fully algebraic stereographic parameterization and sum-of-squares certificate.
