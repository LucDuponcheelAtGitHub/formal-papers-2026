# Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for Model Reduction, and Algorithmic Solutions (`arXiv:2607.19507`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the $\mathcal{H}_2$ system theory, output and model-reduction error bounds, first-order necessary $\mathcal{H}_2$ optimality conditions, Petrov–Galerkin projection characterization, and BQO-TSIA convergence optimality theorem for bilinear systems with quadratic outputs (BQO) from Sections 1–5 of `arXiv:2607.19507v1`.

## Formalization Notes

The notes below record minor algebraic discrepancies observed in intermediate displayed expressions in `H2bqo_arxiv.tex` (`arXiv:2607.19507v1`), together with their amended statements and compiling counterexamples in `Papers/arxiv-2607.19507/`. None of the main theorems of the paper are affected.

### 1. Transpose placement in the intermediate gradient $\nabla_{\widehat{P}} \mathfrak{L}$ (Section 5.1, `H2bqo_arxiv.tex:818`)

- **Source location**: `H2bqo_arxiv.tex`, line 818 (proof of Theorem 5.1).
- **Note**: In the intermediate gradient calculation for the Lagrangian $\mathfrak{L}$, the printed display writes
  $$\nabla_{\widehat{P}} \mathfrak{L} = \widehat{C}^T \widehat{C} + 2 \sum_{j=1}^p \widehat{M}_j \widehat{P} \widehat{M}_j + \Lambda_1^T \widehat{A} + \widehat{A}^T \Lambda_1^T + \sum_{k=1}^m \widehat{N}_k^T \Lambda_1^T \widehat{N}_k,$$
  placing a transpose on $\Lambda_1$ in all three linear terms. Since $\operatorname{tr}(\Lambda_1^T (\widehat{A}\widehat{P} + \widehat{P}\widehat{A}^T + \sum_{k=1}^m \widehat{N}_k \widehat{P} \widehat{N}_k^T)) = \operatorname{tr}((\widehat{A}^T \Lambda_1 + \Lambda_1 \widehat{A} + \sum_{k=1}^m \widehat{N}_k^T \Lambda_1 \widehat{N}_k)^T \widehat{P})$, the exact Frobenius gradient with respect to $\widehat{P}$ has $\Lambda_1$ rather than $\Lambda_1^T$ in the three linear terms. Once $\Lambda_1 = \Lambda_1^T = \Psi$ is substituted on line 821, both expressions coincide.
- **Counterexample & adjusted formulation (`Lagrange.lean`)**:
  - Counterexample: `gradient_h2Lagrange_Phat_asymmetric_counterexample` exhibits a $2 \times 2$ realization with $\widehat{A} = \operatorname{diag}(1, 2)$, $\widehat{C} = 0$, $\widehat{N}_k = 0$, $\widehat{M}_j = 0$, and asymmetric multiplier $\Lambda_1 = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$, where $\nabla_{\widehat{P}} \mathfrak{L} = \bigl[\begin{smallmatrix} 0 & 3 \\ 0 & 0 \end{smallmatrix}\bigr] \neq \bigl[\begin{smallmatrix} 0 & 0 \\ 3 & 0 \end{smallmatrix}\bigr] = \Lambda_1^T \widehat{A} + \widehat{A}^T \Lambda_1^T$.
  - Adjusted formulation: `hasGradientAt_h2Lagrange_Phat` and `gradient_h2Lagrange_Phat` establish the exact identity
    $$\nabla_{\widehat{P}} \mathfrak{L} = \widehat{C}^T \widehat{C} + 2 \sum_{j=1}^p \widehat{M}_j \widehat{P} \widehat{M}_j + \widehat{A}^T \Lambda_1 + \Lambda_1 \widehat{A} + \sum_{k=1}^m \widehat{N}_k^T \Lambda_1 \widehat{N}_k$$
    for all $\Lambda_1 \in \mathbb{R}^{r \times r}$.

### 2. Typographical exponent in Section 6 narrative expansion of $\eta^{(j)}$ (`H2bqo_arxiv.tex:991`)

- **Source location**: `H2bqo_arxiv.tex`, line 991 (Section 6, Numerical Experiments).
- **Note**: In the narrative expansion of the relative squared $\mathcal{H}_2$ error $\eta^{(j)} = \frac{\|\mathcal{S} - \widehat{\mathcal{S}}^{(j)}\|_{\mathcal{H}_2}^2}{\|\mathcal{S}\|_{\mathcal{H}_2}^2}$, the cross term in the numerator is printed as $-2\langle \mathcal{S}, \widehat{\mathcal{S}}^{(j)} \rangle_{\mathcal{H}_2}^2$ instead of $-2\langle \mathcal{S}, \widehat{\mathcal{S}}^{(j)} \rangle_{\mathcal{H}_2}$ (whereas the tail quantity $\tau^{(j)} = \|\widehat{\mathcal{S}}^{(j)}\|_{\mathcal{H}_2}^2 - 2\langle \mathcal{S}, \widehat{\mathcal{S}}^{(j)} \rangle_{\mathcal{H}_2}$ on line 995 is written without the exponent).
- **Adjusted formulation (`H2Norm.lean`)**: `h2NormSq_err_eq_bilin` proves the exact identity $\|\mathcal{S} - \widehat{\mathcal{S}}\|_{\mathcal{H}_2}^2 = \|\mathcal{S}\|_{\mathcal{H}_2}^2 - 2\langle \mathcal{S}, \widehat{\mathcal{S}} \rangle_{\mathcal{H}_2} + \|\widehat{\mathcal{S}}\|_{\mathcal{H}_2}^2$.

## Source & Attribution

- **Title**: *Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for Model Reduction, and Algorithmic Solutions*
- **Author(s)**: Heike Faßbender, Serkan Gugercin, Till Peters
- **Copyright**: Copyright © 2026 Heike Faßbender, Serkan Gugercin, Till Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19507v1 (`arXiv:2607.19507v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, and corollaries are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Covered mathematical content**: Sections 1–5 of `arXiv:2607.19507`, including BQO realizations, Kronecker and trace gradient identities (Section 2), generalized bilinear Lyapunov and Sylvester equations, error-system Lyapunov equations, and reachability Gramian series convergence (Section 3), Volterra kernels and the $\mathcal{H}_2$ inner product and norm (Section 4.1), linear and quadratic output bounds and $\mathcal{H}_2$ error bounds (Section 4.2), and first-order necessary $\mathcal{H}_2$ optimality conditions, Petrov–Galerkin projection characterization, and the BQO-TSIA convergence optimality theorem (Section 5).
- **Explicit hypotheses & non-theorem boundaries**:
  - The standing Section 1 assumption that each quadratic output matrix $M_j$ is symmetric (`(S.M j).IsSymm`) and the Section 4.2 square-integrability hypothesis $u \in L^2([0,\infty), \mathbb{R}^m)$ (`IsL2Input u`) are passed explicitly to the theorems that use them.
  - Section 6 reports MATLAB numerical experiments and runtime tables on a nonlinear RC circuit and a discretized 2D heat equation, which contain no theoretical theorems and are outside the scope of this formalization.
- **Discrepancies noted**: See `## Formalization Notes` for two minor algebraic print typos in intermediate displayed formulas in Sections 5.1 and 6 (`H2bqo_arxiv.tex:818` and `H2bqo_arxiv.tex:991`) and their adjusted formulations.

## Module Map

Root entry point: [`Papers/arxiv-2607.19507.lean`](Papers/arxiv_2607_19507/) (namespace `Papers.arxiv_2607_19507`).

- [`Basic.lean`](Papers/arxiv_2607_19507/Basic.lean): BQO state-space realizations (`BqoRealization`), block matrices (`Nmat`, `NTmat`, `Mmat`, `Mfrak`), error systems (`BqoRealization.err`), state-space similarity transformations (`BqoRealization.similarityTransform`), Petrov–Galerkin projections (`BqoRealization.petrovGalerkin`), Kronecker product lemmas (Proposition 2.1, Corollary 2.2), Frobenius matrix-trace gradients (Proposition 2.3), Sylvester adjoint trace duality (Lemma 3.5), spectral operator norm, matrix exponential, and Hurwitz exponential decay (`IsExpDecay`).
- [`Sylvester.lean`](Papers/arxiv_2607_19507/Sylvester.lean): generalized bilinear Sylvester operator (`biquadSylvOp`), Banach contraction solver (`biquadSylvSolve`), canonical Gramians (`reachGramian`, `obsLyapSol`, `crossReachGramian`, `crossObsSylvSol`), uniqueness theorems (Theorem 3.1, Corollary 3.2, Theorem 3.3), and block error-system Lyapunov equations (Corollary 3.4).
- [`Reachability.lean`](Papers/arxiv_2607_19507/Reachability.lean): recursive reachability mappings $\bar{P}_i$ (`reachMap`), multi-integral Gramian and cross-reachability terms $P_i, X_i$ (`reachGramianTerm`, `crossReachTerm`), Sylvester recursions, and infinite-series convergence (`tsum_reachGramianTerm_eq`, `tsum_crossReachTerm_eq`, `tendsto_crossReachPartialSum`).
- [`H2Norm.lean`](Papers/arxiv_2607_19507/H2Norm.lean): linear and quadratic Volterra kernels (`voltLinearKernel`, `voltQuadKernel`), $\mathcal{H}_2$ inner product and norm (`h2Inner`, `h2NormSq`, Definition 4.1), explicit trace formulas (Theorem 4.2), error-system $\mathcal{H}_2$ distance (Corollary 4.3), and bilinear ($M_j = 0$) and LQO ($N_k = 0$) specializations.
- [`FundamentalFlow.lean`](Papers/arxiv_2607_19507/FundamentalFlow.lean): $L^2([0,\infty), \mathbb{R}^m)$ input spaces (`IsL2Input`, `l2InputNormSq`, `l2TensorNormSq`), active-input projection $u^0$ (`zeroInactiveInput`), Carathéodory state trajectory $x(t)$ (`bqoState`), quadratic output $y(t)$ (`bqoOutput`), fundamental solution matrix $\Phi_u(t, s)$ (`bqoFundMat`), and Duhamel variation-of-constants representation (`bqoState_eq_integral_bqoFundMat`).
- [`LyapunovFlow.lean`](Papers/arxiv_2607_19507/LyapunovFlow.lean): Lyapunov matrix flow $\bar{Z}(t, Z_0)$ (`lyapFlow`), Duhamel positive-semidefiniteness preservation (`posSemidef_lyapFlow`), finite-horizon reachability Gramian $P_t$ (`finiteReachGramian`), identity $P - P_t = \bar{Z}(t, P)$ (`sub_finiteReachGramian_eq_lyapFlow`), and deterministic fundamental-solution Loewner bound (`posSemidef_fundMat_loewner_bound`).
- [`OutputBounds.lean`](Papers/arxiv_2607_19507/OutputBounds.lean): linear-output bilinear norm bound (`bilinear_linearOutput_norm_le`, Theorem 4.4), BQO quadratic-output supremum bound (`bqoOutput_norm_le`, Theorem 4.5), $\mathcal{H}_2$-norm squared output bound (`bqoOutput_norm_sq_le_h2NormSq`, Theorem 4.6), and model-reduction output error bound (`bqoOutput_err_norm_sq_le_h2NormSq`, Corollary 4.7).
- [`Lagrange.lean`](Papers/arxiv_2607_19507/Lagrange.lean): adjoint generalized Lyapunov and Sylvester solutions $\Psi, \Pi$ (`optAdjLyapSol`, `optAdjSylvSol`), first-order necessary $\mathcal{H}_2$ optimality conditions (`H2OptimalityConditions`), and the constrained Lagrangian $\mathfrak{L}$ with all seven Frobenius matrix gradients (`h2Lagrange`).
- [`Optimality.lean`](Papers/arxiv_2607_19507/Optimality.lean): KKT stationarity theorem (`h2OptimalityConditions_of_lagrange_stationary`) and unconstrained local-minimizer $\mathcal{H}_2$ optimality theorem (`h2OptimalityConditions_of_isLocalMin`, Theorem 5.1).
- [`Tsia.lean`](Papers/arxiv_2607_19507/Tsia.lean): Petrov–Galerkin projection realization of $\mathcal{H}_2$-optimal reduced systems (`petrovGalerkin_eq_of_isLocalMin`, Theorem 5.2), projection-only realization (`h2ProjReducedRealization`), formal BQO-TSIA step and trajectory predicates (`IsBqoTsiaStep`, `bqoTsiaDirectStep`, `IsBqoTsiaTrajectory`, Algorithm 1), and the BQO-TSIA convergence optimality theorem (`h2OptimalityConditions_of_bqoTsia_converged`).

## Theorem Correspondence

| Source statement (`H2bqo_arxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2607_19507` |
|:--- |:--- |
| Section 1 BQO system & Petrov–Galerkin projection | `BqoRealization`, `BqoRealization.Nmat`, `BqoRealization.Mmat`, `BqoRealization.Mfrak`, `BqoRealization.err`, `BqoRealization.petrovGalerkin`, `bqoState`, `bqoOutput` |
| Proposition 2.1 | `mul_one_kronecker_mul` |
| Corollary 2.2 | `trace_Mfrak_kronecker_MhatFrak_of_isSymm` |
| Section 2 transposed block matrix $\mathcal{N}_T$ | `BqoRealization.NTmat` |
| Proposition 2.3 | `hasGradientAt_trace_mul_transpose`, `gradient_trace_mul_transpose`, `hasGradientAt_trace_mul_mul_transpose`, `gradient_trace_mul_mul_transpose` |
| Theorem 3.1 (full Lyapunov equations) | `reachGramian`, `obsLyapSol`, `existsUnique_reachGramian_and_obsLyapSol`, `tsum_reachGramianTerm_eq` |
| Corollary 3.2 (reduced Lyapunov equations) | `existsUnique_reachGramian_and_obsLyapSol` (instantiated on `Shat`) |
| Theorem 3.3 (cross-Sylvester equations & recursions) | `crossReachGramian`, `crossObsSylvSol`, `existsUnique_sylv_E_F`, `crossReachTerm_sylv_zero`, `crossReachTerm_sylv_succ`, `crossReachPartialSum_sylv`, `tsum_crossReachTerm_eq`, `tendsto_crossReachPartialSum` |
| Corollary 3.4 (error-system Lyapunov equations) | `existsUnique_err_lyap`, `reachGramian_err`, `obsLyapSol_err` |
| Lemma 3.5 (Sylvester adjoint trace duality) | `trace_transpose_mul_eq_of_biquadSylv`, `trace_adjoint_of_existsUnique_sylv` |
| Definition 4.1 (Volterra kernels & $\mathcal{H}_2$ inner product/norm) | `voltLinearKernel`, `voltQuadKernel`, `h2Inner`, `h2NormSq` |
| Theorem 4.2 ($\mathcal{H}_2$ inner product & norm trace formulas) | `h2Inner_eq_trace`, `h2Inner_eq_neg_trace_obs`, `h2NormSq_eq_trace`, `h2NormSq_eq_trace_obs` |
| Corollary 4.3 ($\mathcal{H}_2$ error norm formulas) | `h2NormSq_err_eq`, `h2NormSq_err_eq_obs`, `h2NormSq_err_eq_bilin` |
| Theorem 4.4 (bilinear linear-output bound) | `bilinear_linearOutput_norm_le`, `linearOutput_norm_le` |
| Theorem 4.5 (BQO quadratic-output supremum bound) | `bqoOutput_norm_le` |
| Theorem 4.6 ($\mathcal{H}_2$-norm squared output bound) | `bqoOutput_norm_sq_le_h2NormSq` |
| Corollary 4.7 (model-reduction output error bound) | `bqoOutput_err_norm_sq_le_h2NormSq` |
| Theorem 5.1 (first-order $\mathcal{H}_2$ optimality conditions) | `optAdjLyapSol`, `optAdjSylvSol`, `H2OptimalityConditions`, `h2OptimalityConditions_of_lagrange_stationary`, `h2OptimalityConditions_of_isLocalMin` |
| Theorem 5.2 (Petrov–Galerkin projection realization) | `petrovGalerkin_eq_of_h2OptimalityConditions`, `petrovGalerkin_eq_of_isLocalMin`, `h2ProjReducedRealization`, `h2ProjReducedRealization_eq_similarityTransform` |
| Algorithm 1 (BQO-TSIA) & Theorem 5.3 (convergence optimality) | `IsBqoTsiaStep`, `bqoTsiaDirectStep`, `IsBqoTsiaTrajectory`, `h2OptimalityConditions_of_bqoTsia_converged`, `h2OptimalityConditions_of_bqoTsia_fixedPoint`, `h2OptimalityConditions_of_bqoTsia_trajectory_converged` |
