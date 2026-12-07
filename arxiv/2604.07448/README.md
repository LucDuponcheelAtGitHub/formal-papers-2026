# Formalization of `arXiv:2604.07448`: When is randomization advantageous in quantum simulation?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When is randomization advantageous in quantum simulation?*
- **Author(s)**: Francesco Paganelli, Michele Grossi, Andrea Giachero, Thomas E. O'Brien, Oriel Kiss
- **Copyright**: Copyright © 2026 Francesco Paganelli, Michele Grossi, Andrea Giachero, Thomas E. O'Brien, Oriel Kiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07448 (`arXiv:2604.07448v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all theoretical results, constructions, and supporting mathematical
identities in Paganelli, Grossi, Giachero, O'Brien, and Kiss (`arXiv:2604.07448`) inside
`namespace Papers.arxiv_2604_07448`, proved unconditionally under standard Lean axioms.

Specifically, the formalization covers:

1. **LCU Block-Encoding and Error Propagation** (`LCU.lean`): exact block-encoding recovery of
   $H/\lambda$ from Prepare and Select oracles (`Section 2.3`), Theorem 1 (`theo:MainLCUPropagation`
   and `theo:LCUPropagationUnitary`) for both Prepare (`≤ 2 ε_prep`) and Select (`≤ ε_sel`, with
   exact equality for unitary Prepare) oracle perturbations, combined perturbations, contraction
   necessity, and asymptotic sharpness of the constant `2`.
2. **QSVT Phase Operators and Error Amplification** (`QSVT.lean`): closed-form evaluation and
   unitarity of projector-controlled phases $\Pi_\phi = e^{i\phi(2\Pi - I)}$ (`Section 2.3`),
   the Appendix C $\mathrm{C}_\Pi\mathrm{NOT}$ circuit decomposition, degree-$d$ alternating QSVT
   sequences, Theorem 2 (`theo:QSVTPropagation` and `theo:MainQSVTPropagation`) proved exactly by
   telescoping induction (for both fixed and per-step varying oracles), composed LCU–QSVT bounds,
   and asymptotic sharpness of the linear factor $d$.
3. **SparSto Estimator and Coefficient Variance Proxy** (`SparSto.lean`): the independent Bernoulli
   Hamiltonian estimator $\hat{H}$, expected term count $\mu = \sum_j p_j$, variance vector
   $\vec{u}$ (`eq:u`), scalar proxy $\mathrm{Var}_{\mathrm{coeff}}[\hat{H}] := \|\vec{u}\|_1$,
   minimality at deterministic Trotterization, Cauchy–Schwarz optimality, deterministic/sampled
   partition formulas (`Section 2.2.2`), Theorem 3 (`theo:MainEstimatorVariance` and
   `theo:EstimatorVariance`: unbiasedness, exact second moment, exact operator variance, involutory
   equality, general norm bound, exact scalar variance identity, state-vector $L^2$/$L^1$ error
   bounds, and Sparse QSVT scaling `eq:sparse_qsvt_total_error`), plus joint non-vacuity and
   sharpness witnesses.
4. **Product Formulas, qDRIFT, Pauli Strings, and Coefficient Distributions** (`Models.lean`):
   unitarity, time-symmetry, and commuting exactness of first- and second-order Trotter formulas
   (`Section 2.1`), qDRIFT sampling distribution and unbiasedness (`Section 2.2.1`), $N$-qubit
   Pauli strings (exact counting formula $\sum_{j=1}^k \binom{N}{j} 3^j$ in `Section 4` and the
   even-anticommuting-site commutation criterion in `Section 5.2`), and unit normalization of the
   Pareto type-II (Lomax) and lognormal probability densities (`Section 4` and `Appendix B`).

The numerical benchmarks, empirical fits, and gate-count plots in Section 5 and Appendix B
(Figures 1–6 and Table I) are computational experiments and are outside the scope of formal
theorem proving.

## Module Structure & Theorem Map

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_07448` | Module |
| :--- | :--- | :--- |
| §2 (`L183–189`) | `hamiltonian`, `l1Norm`, `norm_hamiltonian_le_l1Norm` | `LCU.lean` |
| §2.3 (`L374–396`) | `selectOracle`, `selectOracle_eq_sum_kronecker`, `lcuBlockEncoding`, `lcuBlockEncoding_topLeftBlock` | `LCU.lean` |
| Theorem 1 (`theo:MainLCUPropagation`, `L458–479`; `theo:LCUPropagationUnitary`, `L767–799`) | `lcu_prepare_error_bound_cstar`, `lcu_prepare_error_bound`, `lcu_prepare_error_bound_of_norm_le_one`, `lcu_select_error_bound`, `lcu_select_error_eq`, `lcu_combined_error_bound`, `lcu_prepare_error_bound_asymptotically_sharp`, `lcu_prepare_error_bound_fails_without_contraction`, `lcu_nonvacuity_witness` | `LCU.lean` |
| §2.3 (`eq:ProjectorControlledPhases`, `L329–333`) | `projectorPhase`, `projectorPhase_eq`, `projectorPhase_mem_unitary` | `QSVT.lean` |
| Appendix C (`L942–947`) | `rzGate`, `cPiNot`, `cPiNot_conj_rz`, `cPiNot_conj_rz_topLeftBlock` | `QSVT.lean` |
| Theorem 2 (`theo:QSVTPropagation`, `L801–815`; `theo:MainQSVTPropagation`, `L483–500`) | `qsvtSequenceVarying`, `qsvtSequence`, `qsvt_error_amplification_varying`, `qsvt_error_amplification`, `qsvt_total_error_bound`, `qsvt_projected_total_error_bound`, `qsvt_lcu_prepare_error_bound`, `qsvt_lcu_select_error_bound`, `qsvt_error_amplification_asymptotically_sharp`, `qsvt_error_amplification_fails_without_contraction`, `qsvt_nonvacuity_witness` | `QSVT.lean` |
| §2.2.2 (`L273–321`, `eq:u`) | `sparstoEstimator`, `expectedTermCount`, `sparstoUVector`, `coeffVarianceProxy`, `coeffVarianceProxy_eq_zero_iff`, `coeffVarianceProxy_ge_cauchy_schwarz`, `coeffVarianceProxy_partition` | `SparSto.lean` |
| Theorem 3 (`theo:MainEstimatorVariance`, `L506–547`; `theo:EstimatorVariance`, `L819–851`) | `sparsto_expected_term_count`, `sparsto_expectation_eq`, `sparsto_second_moment_eq`, `sparsto_second_moment_sub_sq_eq`, `sparsto_operator_variance_eq`, `sparsto_operator_variance_eq_smul_one_of_sq_eq_one`, `norm_sparsto_operator_variance_eq_of_sq_eq_one`, `norm_sparsto_operator_variance_le`, `sparsto_scalar_coeff_variance_eq`, `sparsto_l1Norm_estimator_error_le`, `sparsto_state_l2_error_eq`, `sparsto_state_l2_error_le`, `sparsto_state_l1_error_le`, `sparse_qsvt_total_error_bound`, `sparsto_operator_variance_ne_coeffVarianceProxy_smul_one`, `sparsto_nonvacuity_witness` | `SparSto.lean` |
| §2.1 (`eq:Trotter1`, `L206–217`) | `timeEvolution`, `trotterFirstOrder`, `trotterSecondOrder`, `trotterSecondOrder_time_symmetric`, `trotterFirstOrder_pow_eq_timeEvolution_of_commute`, `trotterSecondOrder_pow_eq_timeEvolution_of_commute` | `Models.lean` |
| §2.2.1 (`L234–253`) | `qdriftProb`, `sum_qdriftProb_eq_one`, `qdrift_generator_unbiased`, `qdrift_step_mem_unitary` | `Models.lean` |
| §4 (`L556–573`) & §5.2 (`L713`) | `PauliOp`, `pauliMatrix`, `pauliStringMatrix`, `pauliWeight`, `anticommutingCount`, `card_pauliStrings_weight_le`, `pauliStringMatrix_commute_iff_even_anticommuting` | `Models.lean` |
| §4 (`L580–593`) & App. B (`L899–905`) | `paretoIIPDF`, `logNormalPDF`, `integral_paretoIIPDF_eq_one`, `integral_logNormalPDF_eq_one` | `Models.lean` |

## Formalization Notes

1. **Operator variance identity in Appendix A (`theo:EstimatorVariance`, `main.tex:845–847`, `arXiv:2604.07448`)**:
   In the proof of Theorem 3 in Appendix A, subtracting $H^2$ from
   $\mathbb{E}[\hat{H}^2] = \sum_i (c_i^2 / p_i) H_i^2 + \sum_{i \ne j} c_i c_j H_i H_j$ yields
   $$\mathbb{E}[(\hat{H} - H)^2] = \mathbb{E}[\hat{H}^2] - H^2 = \sum_{i=1}^L c_i^2 \left(\frac{1}{p_i} - 1\right) H_i^2.$$
   The display at `main.tex:845–847` omits the factor $H_i^2$. That omission is exact (as a scalar
   multiple of the identity operator, $\mathrm{Var}_{\mathrm{coeff}}[\hat{H}] \cdot I$) whenever
   every term is involutory ($H_i^2 = I$), which holds for Pauli strings and Hermitian unitaries
   used throughout Sections 2.1, 2.3, and 4
   (`Papers.arxiv_2604_07448.sparsto_operator_variance_eq_smul_one_of_sq_eq_one`). Under the
   more general standing Section 2 normalization $\|H_i\| \le 1$, equality to
   $\mathrm{Var}_{\mathrm{coeff}}[\hat{H}] \cdot I$ does not hold in general — verified by the
   concrete counterexample
   `Papers.arxiv_2604_07448.sparsto_operator_variance_ne_coeffVarianceProxy_smul_one` with
   $H_0 = \frac{1}{2} I$ — while the operator-norm upper bound
   $\|\mathbb{E}[\hat{H}^2] - H^2\| \le \mathrm{Var}_{\mathrm{coeff}}[\hat{H}]$
   (`Papers.arxiv_2604_07448.norm_sparsto_operator_variance_le`) and the exact scalar variance
   identity $\mathrm{Var}[\sum_j (c_j/p_j)\xi_j] = \mathrm{Var}_{\mathrm{coeff}}[\hat{H}]$
   (`Papers.arxiv_2604_07448.sparsto_scalar_coeff_variance_eq`) hold unconditionally.
2. **Unitarity/contractivity of approximate oracles in Theorems 1 and 2 (`main.tex:458–500,767–815`, `arXiv:2604.07448`)**:
   Both linear bounds ($\|W - \tilde{W}\| \le 2\varepsilon_{\mathrm{prep}}$ and
   $\|U_{\vec{\phi}}(U_A) - U_{\vec{\phi}}(\tilde{U}_A)\| \le d\,\varepsilon_{\mathrm{BE}}$) rely
   on the approximate circuit implementations $\tilde{V}$ and $\tilde{U}_A$ being unitary (or
   more generally contractive, $\|\tilde{V}\| \le 1$, $\|\tilde{U}_A\| \le 1$), matching the
   circuit model described in Section 3.2 and the Appendix A label `theo:LCUPropagationUnitary`.
   The necessity of this contraction assumption is recorded in
   `Papers.arxiv_2604_07448.lcu_prepare_error_bound_fails_without_contraction` and
   `Papers.arxiv_2604_07448.qsvt_error_amplification_fails_without_contraction`. Furthermore,
   whereas the Appendix A proof of Theorem 2 (`main.tex:814`) appeals to a first-order expansion
   in $\Delta U$, `Papers.arxiv_2604_07448.qsvt_error_amplification` establishes the bound
   exactly for all $\varepsilon_{\mathrm{BE}} \ge 0$ via telescoping induction.
3. **Matrix-product notation for the $\mathrm{C}_\Pi\mathrm{NOT}$ decomposition (`main.tex:942–947`, `arXiv:2604.07448`)**:
   In Appendix C, the projector-controlled phase decomposition is written with $\otimes$ symbols
   between factors; mathematically, the standard Gilyén et al. circuit is the operator product
   $(\mathrm{C}_\Pi\mathrm{NOT})(R_z(2\phi) \otimes I)(\mathrm{C}_\Pi\mathrm{NOT})$ whose
   $|0\rangle\langle 0|$ ancilla block equals $\Pi_\phi = e^{i\phi(2\Pi - I)}$
   (`Papers.arxiv_2604_07448.cPiNot_conj_rz_topLeftBlock`).
