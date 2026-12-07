# How AI settled the complexity of the oldest SGD algorithm (`arXiv:2606.29593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of **`arXiv:2606.29593v1`**:
* Michał Dereziński and Xiaoyu Dong, *"How AI settled the complexity of the oldest SGD algorithm"*, `arXiv:2606.29593v1` (2026).

All definitions, lemmas, propositions, theorems, and corollaries are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_29593`.

## Source & Attribution

- **Title**: *How AI settled the complexity of the oldest SGD algorithm*
- **Author(s)**: Michał Dereziński, Xiaoyu Dong
- **Copyright**: Copyright © 2026 Michał Dereziński, Xiaoyu Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29593 (`arXiv:2606.29593v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Overview & Scope

The paper establishes the optimal iteration-independent convergence rate of the Randomized Kaczmarz (RK) method and noiseless constant-stepsize Stochastic Gradient Descent (SGD) via a sharp operator-to-operator drift bound for products of random positive contractions:

1. **Symmetric Positive Markov Operator & Main Operator Bound (Section 3.1, Theorem 3.1)**:
   For any distribution $\mu$ supported on symmetric positive contractions $0 \preceq B \preceq I_n$ in $\mathcal{S}_n \subseteq \mathbb{R}^{n \times n}$ (`IsPositiveContraction`), the linear operator $\Phi(X) = \mathbb{E}_{B \sim \mu}[B X B]$ (`markovOp`) preserves symmetric and positive semidefinite matrices and satisfies
   $$\|\Phi^T(X) - \Phi^{T+1}(X)\|_{\mathrm{op}} \le \frac{3}{T+1} \|X\|_{\mathrm{op}} \quad \text{for all } X \in \mathcal{S}_n \text{ and } T \ge 0,$$
   and consequently $\|\Phi^T - \Phi^{T+1}\|_{\mathrm{op} \to \mathrm{op}} \le \frac{3}{T+1}$ (`norm_iterate_markovOp_sub_succ_le`, `opToOpNorm_iterate_markovOp_sub_succ_le`).
2. **Deterministic Pathwise Leave-One-Out Bound & Complex-Analytic Interpolation (Section 3.2 & Appendix A)**:
   Using the descending full product $W = B_{T+1} \cdots B_1$ (`prefixProd`) and leave-one-out products $O_t = B_{T+1} \cdots B_{t+1} B_{t-1} \cdots B_1$ (`leaveOneOutProd`), the identity
   $$\sum_{t=1}^{T+1} \bigl(O_t X O_t^\top - W X W^\top\bigr) = W X \Bigl(\sum_{t=1}^{T+1} A_t\Bigr)^\top + \Bigl(\sum_{t=1}^{T+1} A_t\Bigr) X W^\top + \sum_{t=1}^{T+1} A_t X A_t^\top$$
   (`sum_leaveOneOut_conj_sub_eq_decomposition`, Equation (3)) splits the leave-one-out drift into first-order terms with $A_t = O_t - W$ (`firstOrderDiff`) and a second-order quadratic term.
   - **Lemma 3.4 & Appendix A**: By complex-analytic interpolation $E_t(z) = B_t + z(I_n - B_t)$ on the closed unit disk (`complexInterpFactor`, `complexInterpProd`) together with the Cauchy integral derivative estimate on the unit circle (Lemmas A.1–A.3), the first-order sum satisfies $\|\sum_{t=1}^{T+1} A_t\|_{\mathrm{op}} \le 1$ (`norm_sum_firstOrderDiff_le_one`).
   - **Lemma 3.5**: Since $0 \preceq B_t \preceq I_n$ implies $(I_n - B_t)^2 \preceq I_n - B_t^2$, the second-order sum telescopes in Loewner order to $\sum_{t=1}^{T+1} A_t A_t^\top \preceq I_n - W W^\top \preceq I_n$ (`sum_firstOrderDiff_mul_transpose_le_one_sub`, `norm_sum_firstOrderDiff_mul_transpose_le_one`).
   - **Lemma 3.3**: Combining Equation (3), Lemma 3.4, and Lemma 3.5 yields the deterministic pathwise inequality $\|\sum_{t=1}^{T+1} (O_t X O_t^\top - W X W^\top)\|_{\mathrm{op}} \le 3 \|X\|_{\mathrm{op}}$ for all $X \in \mathcal{S}_n$ (`deterministic_leaveOneOut_bound`), whose expectation under i.i.d. sampling (Lemmas 3.1–3.2) proves Theorem 3.1.
3. **Randomized Kaczmarz, Uniform Kaczmarz, and Noiseless Least Squares SGD (Sections 1, 2, and 3)**:
   - **Theorem 1.1 & Corollary 3.2**: For any linear system $Ax = b$ (`A *ᵥ xStar = b`) with nonzero rows (in particular for any invertible square matrix $A$), the Randomized Kaczmarz method starting from $x^{(0)} = 0$ (`kaczmarzStep`, `kaczmarzLastIterate`) satisfies
     $$\mathbb{E}\bigl[\|A(x^{(T)} - x^*)\|^2\bigr] \le \frac{3 \|A\|_{\mathrm{F}}^2}{T+1} \|x^*\|^2$$
     (`kaczmarz_expected_error_le`, `kaczmarz_expected_error_le_eps`, `kaczmarz_expected_error_le_of_isUnit`), answering Question 2.2 (`exists_universal_kaczmarz_constant`) with constant $C = 3$.
   - **Uniform Kaczmarz**: Sampling rows uniformly from $\{1, \dots, m\}$ yields $\mathbb{E}[\|A(x^{(T)} - x^*)\|^2] \le \frac{3 m}{T+1} \|A\|_{\mathrm{op}}^2 \|x^*\|^2 \le \frac{3 m}{T} \|A\|_{\mathrm{op}}^2 \|x^*\|^2$ (`uniform_kaczmarz_expected_error_le`, `uniform_kaczmarz_expected_error_le_div_T`).
   - **Corollary 3.3 (Noiseless Least Squares SGD)**: For the population risk $\mathcal{R}(\theta) = \frac{1}{2} \mathbb{E}_{(X,Y)}[(\langle \theta, X \rangle - Y)^2]$ with $\langle \theta^*, X \rangle = Y$ almost surely and step size $\gamma = 1/R$, the fourth-moment condition $\mathbb{E}[\|X\|^2 X X^\top] \preceq R \cdot \mathbb{E}[X X^\top]$ (`0 ≤ R`, $\mathbb{E}[\|X\|^4] < \infty$) implies the mean-contraction inequality $\mathbb{E}[B^2] \preceq \mathbb{E}[B]$ (`sgd_integral_contraction_sq_le`) for $B = I_d - \frac{1}{R} X X^\top$ (`sgdContractionMatrix`) and the one-step Loewner drift inequality $\mathbb{E}[X X^\top] \preceq R (I_d - \Phi(I_d))$ (`sgd_markovOp_one_le_of_fourth_moment`) without requiring pointwise positive contraction $0 \preceq B \preceq I_d$. Using the discrete Parseval expansion over $(T+2)$-nd roots of unity (`DiscreteParseval.lean`) and the mean-contraction Markov operator drift bound $\|\Phi^T(I_d) - \Phi^{T+1}(I_d)\|_{\mathrm{op}} \le \frac{2}{T+1}$ (`MeanContractionBound.lean`, `norm_iterate_markovOp_le_of_le_smul_one_sub_of_mean`), constant-stepsize SGD satisfies $\mathbb{E}[\mathcal{R}(\theta^{(T)})] \le \frac{R \|\theta^*\|^2}{T+1} \le \frac{3 R \|\theta^*\|^2}{T+1}$ (`noiseless_sgd_expected_risk_le_sharp`, `noiseless_sgd_expected_risk_le`), verified on both the two-point law `twoPointCovariate` (where $B$ fails pointwise positive contraction) and the $2 \times 2$ system `exampleMatrix2x2`.
   - **Section 2 Human-AI Reduction & Discrete Summation Inequality**: Formalizes the scalar warm-up bounds (Section 2.1), Proposition 2.3 (`initial_human_reduction_kaczmarz_bound`, `exists_kaczmarz_rate_of_satisfiesSummationBound`), and Proposition 2.4 (`satisfiesSummationBound_three_quarters_300` for $\alpha = 3/4, K = 300$, plus `initial_ai_three_quarters_kaczmarz_bound`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Primary Declarations |
| :--- | :--- | :--- |
| Section 3 Notation (Loewner order, positive contractions, $\|\cdot\|_{\mathrm{op}\to\mathrm{op}}$, ordered products $W_T, O_t$) | `Papers/arxiv_2606_29593/MatrixPrelims.lean` | `IsPositiveContraction`, `opToOpNorm`, `prefixProd`, `suffixProd`, `leaveOneOutProd` |
| Appendix A.1 (Lemmas A.1, A.2, A.3: Cauchy estimate, matrix product rule, unit-disk interpolation) | `Papers/arxiv_2606_29593/MatrixPrelims.lean` | `cauchy_estimate_iteratedDeriv`, `cauchy_estimate_deriv`, `cauchy_estimate_deriv_unit_circle`, `hasDerivAt_matrix_mul`, `hasDerivAt_prefixProd`, `l2_opNorm_le_of_forall_unit_inner_le`, `norm_complex_interp_le_one` |
| Section 3.2 & Appendix A.2 (Equation (3), Lemma 3.4, Lemma 3.5, Lemma 3.3) | `Papers/arxiv_2606_29593/DeterministicBound.lean` | `firstOrderDiff`, `sum_leaveOneOut_conj_sub_eq_decomposition`, `complexInterpProd`, `norm_sum_firstOrderDiff_le_one`, `sum_firstOrderDiff_mul_transpose_le_one_sub`, `norm_sum_firstOrderDiff_quad_le`, `deterministic_leaveOneOut_bound` |
| Section 2.1 & Section 2.2 (Scalar motivation, Equation (2), Proposition 2.4) | `Papers/arxiv_2606_29593/SummationBound.lean` | `scalar_pow_sub_pow_succ_le`, `scalarLeaveOneOutDiff`, `abs_sum_scalarLeaveOneOutDiff_le_one`, `sum_scalarLeaveOneOutDiff_sq_le_one`, `SatisfiesSummationBound`, `alpha_le_one_of_satisfiesSummationBound`, `satisfiesSummationBound_three_quarters_300` |
| Section 3.1 (Markov operator $\Phi$, Lemma 3.1, Lemma 3.2, Theorem 3.1) | `Papers/arxiv_2606_29593/MainResult.lean` | `markovOp`, `iidMeasure`, `iidProdMatrix`, `iidLeaveOneOutMatrix`, `iterate_markovOp_eq_integral_iidProdMatrix`, `leaveOneOut_identity`, `norm_iterate_markovOp_sub_succ_le`, `opToOpNorm_iterate_markovOp_sub_succ_le` |
| Discrete Parseval Expansion for Complex Interpolated Products | `Papers/arxiv_2606_29593/DiscreteParseval.lean` | `complexifyMatrix_le_iff`, `integral_nonneg_of_forall_complex`, `interpCoeff`, `complexInterpProd_eq_sum_interpCoeff`, `rootOfUnity`, `sum_complexInterpProd_mul_conjTranspose_rootOfUnity`, `prefixProd_sq_add_sum_firstOrderDiff_sq_le_avg_rootOfUnity` |
| Mean-Contraction Markov Operator Drift Bound ($\mathbb{E}[B^2] \preceq \mathbb{E}[B]$) | `Papers/arxiv_2606_29593/MeanContractionBound.lean` | `iterate_markovOp_eq_integral_iidProdMatrix_of_int2`, `leaveOneOut_identity_of_int2`, `integral_complexInterpProd_mul_conjTranspose_le_one`, `integral_prefixProd_mul_sum_firstOrderDiff_add_le_one`, `integral_sum_firstOrderDiff_mul_transpose_le_of_mean`, `norm_iterate_markovOp_one_sub_succ_le_of_mean`, `norm_iterate_markovOp_le_of_le_smul_one_sub_of_mean` |
| Sections 1, 2.1, 2.2, 3 (Definition 2.1, Question 2.2, Proposition 2.3, Prompt 2.5, Theorem 1.1, Corollary 3.2, Uniform Kaczmarz) | `Papers/arxiv_2606_29593/KaczmarzAndSgd.lean` | `kaczmarzStep`, `kaczmarzLastIterate`, `kaczmarzRowMeasure`, `kaczmarzMarkovOp`, `kaczmarz_stochastic_gradient_eq`, `kaczmarz_expected_sq_error_eq`, `initial_human_reduction_kaczmarz_bound`, `exists_kaczmarz_rate_of_satisfiesSummationBound`, `initial_ai_three_quarters_kaczmarz_bound`, `kaczmarz_expected_error_le`, `kaczmarz_expected_error_le_eps`, `kaczmarz_expected_error_le_of_isUnit`, `exists_universal_kaczmarz_constant`, `uniform_kaczmarz_expected_error_le`, `uniform_kaczmarz_expected_error_le_div_T`, `exampleMatrix2x2_opToOpNorm_le`, `exampleMatrix2x2_kaczmarz_error_le`, `exampleMatrix3x2_kaczmarz_error_le` |
| Section 3.1 (Corollary 3.3: Noiseless Least Squares SGD under Fourth-Moment Condition) | `Papers/arxiv_2606_29593/NoiselessSgd.lean` | `leastSquaresRisk`, `sgdStep`, `sgdIterateFrom`, `sgdLastIterate`, `sgdContractionMatrix`, `leastSquaresRisk_eq_quadraticForm`, `sgd_integral_contraction_sq_le`, `sgd_markovOp_one_le_of_fourth_moment`, `noiseless_sgd_expected_risk_le_sharp`, `noiseless_sgd_expected_risk_le`, `twoPointCovariate_noiseless_sgd_risk_le`, `exampleMatrix2x2_sgd_risk_le` |
