# Revealing dynamics of non-autonomous complex systems from data (`arXiv:2605.13878v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, and Wei Chen, *"Revealing dynamics of non-autonomous complex systems from data"* (`arXiv:2605.13878v1`, `3paper.tex`), together with the corresponding compiling counterexamples and corrected theorems in `Papers/arxiv-2605.13878/`.

---

### 1. Transposed Exponents in the Cusp Bifurcation Curve (`3paper.tex`, Section "Inferring dynamics of synthetic systems", line 92)

- **Source statement (`arXiv:2605.13878v1`, `3paper.tex:92`)**: For the cusp bifurcation normal form
  $$\dot{x} = \phi_1 + \phi_2 x - x^3,$$
  the source text states that cusp bifurcations occur along the bifurcation curve
  $$\{(\phi_1, \phi_2) : 4\phi_2^2 - 27\phi_1^3 = 0\}.$$
- **Note**: Eliminating $x$ from the equilibrium equation $f(x) = \phi_1 + \phi_2 x - x^3 = 0$ and the fold/degeneracy condition $f'(x) = \phi_2 - 3x^2 = 0$ yields $x^2 = \phi_2 / 3$ and $\phi_1 = -2x^3$, whence $27\phi_1^2 = 108 x^6 = 4\phi_2^3$, i.e.,
  $$4\phi_2^3 - 27\phi_1^2 = 0.$$
  In `3paper.tex:92`, the exponents of $\phi_1$ and $\phi_2$ are transposed ($4\phi_2^2 - 27\phi_1^3 = 0$). For example, at $(\phi_1, \phi_2) = (-2, 3)$, $f(x) = -2 + 3x - x^3 = -(x - 1)^2 (x + 2)$ has a degenerate equilibrium at $x = 1$, satisfying $4\phi_2^3 - 27\phi_1^2 = 108 - 108 = 0$, whereas $4\phi_2^2 - 27\phi_1^3 = 36 - (-216) = 252 \neq 0$.
- **Formalization (`Papers/arxiv-2605.13878/DynamicalSystems.lean`)**:
  - **Counterexample**: `Papers.arxiv_2605_13878.counterexample_paperCuspCurveVariant` proves that $(\phi_1, \phi_2) = (-2, 3)$ and $x_0 = 1$ satisfy `cuspRhs (-2) 3 1 = 0` and `cuspDeriv 3 1 = 0` while `paperCuspCurveVariant (-2) 3 ≠ 0`.
  - **Formalization**: `Papers.arxiv_2605_13878.cuspDiscriminant_eq_zero_iff_exists_degenerate` proves `4 * φ₂ ^ 3 - 27 * φ₁ ^ 2 = 0 ↔ ∃ x₀ : ℝ, cuspRhs φ₁ φ₂ x₀ = 0 ∧ cuspDeriv φ₂ x₀ = 0`.

---

### 2. Omitted $\Delta\nu \neq 0$ Non-Degeneracy Condition in the Equivalence Theorem (`3paper.tex`, Section "Equivalence theorem for basis functions", lines 228–233)

- **Source statement (`arXiv:2605.13878v1`, `3paper.tex:228-233`)**: The theorem is stated as holding *"For all $\nu_1, \Delta\nu \in \mathbb{R}$"*, asserting that
  $$\operatorname{span}\{\psi_i(\bm{x}, \bm{\Phi})\}_{i=1}^P = \operatorname{span}\{\psi_j(\bm{x}, \nu)\}_{j=1}^Q, \qquad \operatorname{Col}(\Theta_{\bm{\Phi}}) = \operatorname{Col}(\Theta_{\nu}),$$
  and $\dim(\operatorname{span}\{\psi_j(\bm{x}, \nu)\}_{j=1}^Q) = \dim(\operatorname{Col}(\Theta_{\nu})) = Q$.
- **Note**: The inverse affine reparameterization $\nu \mapsto \frac{\Delta\phi_j}{\Delta\nu}(\nu - \nu_1) + \phi_{j,1}$ (`3paper.tex:204`, Eq. (3)) divides by $\Delta\nu$. When $\Delta\nu = 0$, the auxiliary driving sequence is constant ($\nu_i = \nu_1$ for all $i$), so every monomial containing $\nu$ collapses to a scalar multiple of a pure state monomial. Consequently, $\dim(\operatorname{span}\{\psi_j(\bm{x}, \nu)\}_{j=1}^Q) \le \binom{z + k}{k} < \binom{z + 1 + k}{k} = Q$, and when at least one forcing increment $\Delta\phi_{j_0} \neq 0$, the multi-parameter basis span strictly contains the single-parameter basis span.
- **Formalization (`Papers/arxiv-2605.13878/BasisEquivalence.lean`)**:
  - **Counterexample**: `Papers.arxiv_2605_13878.counterexample_zero_delta_nu` exhibits an explicit system ($d = z = n = k = 1$, $T = 3$, $g_0(x) = x_0$, $\phi_{0,1} = 0$, $\Delta\phi_0 = 1$, $\nu_1 = 0$, $\Delta\nu = 0$, $s = (1, 1)$) satisfying all hypotheses except $\Delta\nu \neq 0$, and proves that both $\operatorname{span}\{\psi_i(\bm{x}, \bm{\Phi})\} = \operatorname{span}\{\psi_j(\bm{x}, \nu)\}$ and $\dim(\operatorname{Col}(\Theta_\nu)) = \binom{1 + 1 + 1}{1} = 3$ fail.
  - **Formalization**: `Papers.arxiv_2605_13878.equivalence_theorem_basis_functions` establishes all four conclusions (equality of function spans, equality of feature-matrix column spaces, trajectory-span dimensions equal to $\binom{z + 1 + k}{k}$, and feature-matrix column rank equal to $\binom{z + 1 + k}{k}$ when $\Theta_\nu$ has injective column action) under the explicit non-degeneracy hypothesis `(hΔν : Δν ≠ 0)`.

---

### 3. Additional Hypothesis Clarifications in the Equivalence Theorem and Governing Equation Equivalence (`3paper.tex`, Section "Equivalence theorem for basis functions", lines 197, 202–207, 228–246)

In addition to `Δν ≠ 0`, the formalization of `equivalence_theorem_basis_functions`, `sampled_inferred_equation_eq`, and `governing_equation_equiv` makes three implicit assumptions explicit:

1. **Algebraic independence up to degree $k$ (`IsAlgIndepUpToDegree g k`) instead of linear independence of $g_1, \dots, g_z$ (`3paper.tex:197, 228-233`)**:
   - **Note**: The source text states that $g_1, \dots, g_z$ are linearly independent functions and concludes that $\dim(\operatorname{span}\{\psi_j(\bm{x}, \nu)\}_{j=1}^Q) = Q = \binom{z + 1 + k}{k}$. Linear independence of $g_1, \dots, g_z$ alone does not rule out polynomial relations of degree $\le k$ among them (for instance, $g_1(x) = x$ and $g_2(x) = x^2$ are linearly independent, yet $g_1^2 - g_2 = 0$ collapses the dimension for $k \ge 2$).
   - **Formalization**: `equivalence_theorem_basis_functions`, `sampled_inferred_equation_eq`, and `governing_equation_equiv` assume `IsAlgIndepUpToDegree g k` (injectivity of polynomial evaluation on `MvPolynomial.restrictTotalDegree (Fin z) ℝ k`), ensuring that the $Q$ monomials in $(g_1, \dots, g_z, \nu)$ are linearly independent as functions when $\Delta\nu \neq 0$.

2. **Non-constant forcing component (`∃ j₀ : Fin n, ΔΦ j₀ ≠ 0`) (`3paper.tex:202-207, 228-233`)**:
   - **Note**: The source proof of the reverse span inclusion uses a forcing component $\phi_1$ as a proxy for $\nu$, implicitly assuming $\Delta\phi_1 \neq 0$ (more generally, $\Delta\phi_{j_0} \neq 0$ for some $j_0$) so that the inverse affine map (`backwardPolyHom`) is well-defined. When $\Delta\bm{\Phi} = \bm{0}$ and $\Delta\nu \neq 0$, $\bm{\Phi}$ is constant while $\nu$ varies, so the single-parameter span strictly contains the multi-parameter span.
   - **Formalization**: `equivalence_theorem_basis_functions`, `sampled_inferred_equation_eq`, and `governing_equation_equiv` require `(hj₀ : ∃ j₀ : Fin n, ΔΦ j₀ ≠ 0)`.

3. **Full column rank of $\Theta_\nu$ (`Function.Injective Θ_ν.mulVec`) for $\dim(\operatorname{Col}(\Theta_\nu)) = Q$ and `governing_equation_equiv` (`3paper.tex:228-246`)**:
   - **Note**: Linear independence of the basis functions $\{\psi_j(\bm{x}, \nu)\}_{j=1}^Q$ does not by itself guarantee that the $T \times Q$ sampled feature matrix $\Theta_\nu$ has rank $Q$ (for example, if $T < Q$ or if the sample points lie on a low-degree algebraic hypersurface). Without full column rank of $\Theta_\nu$, normal-equation solutions $\mathbf{A}_\nu$ and $\mathbf{A}_{\bm{\Phi}}$ still produce identical sampled predictions $\Theta_\nu \mathbf{A}_\nu = \Theta_{\bm{\Phi}} \mathbf{A}_{\bm{\Phi}}$ (`sampled_inferred_equation_eq`), but need not satisfy $\mathbf{A}_\nu = M^\top \mathbf{A}_{\bm{\Phi}}$ or agree as functions off the sample points.
   - **Formalization**: In `equivalence_theorem_basis_functions`, the fourth conjunct $\dim(\operatorname{Col}(\Theta_\nu)) = Q$ is conditioned on `(hfull : Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec)`, and `governing_equation_equiv` likewise assumes `hfull` to deduce $\mathbf{A}_\nu = M^\top \mathbf{A}_{\bm{\Phi}}$ and $\Psi_\nu \mathbf{A}_\nu = \Psi_{\bm{\Phi}} \mathbf{A}_{\bm{\Phi}}$. Joint satisfiability of all hypotheses (including `hfull`) is witnessed by `joint_nonvacuity_cusp_inference` in `Papers/arxiv_2605_13878/LeastSquaresAndMetrics.lean`.

## Source & Attribution

- **Title**: *Revealing dynamics of non-autonomous complex systems from data*
- **Author(s)**: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei Chen
- **Copyright**: Copyright © 2026 Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13878 (`arXiv:2605.13878v1`); arXiv nlin.CD (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical definition, construction, equation, proposition, and theorem in Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, and Wei Chen, *"Revealing dynamics of non-autonomous complex systems from data"* (`arXiv:2605.13878v1`, `3paper.tex`).

- **Axiom profile**: All theorems and lemmas are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope boundary**: All mathematical definitions, algebraic and linear-algebraic identities, the Equivalence Theorem for Basis Functions, least-squares equation-discovery equivalences, dynamical-system properties, and evaluation/model-selection criteria are formalized in Lean 4. Empirical trajectory simulations, numerical optimization runs, and experimental benchmark plots in Sections III–IV of `3paper.tex` are outside the scope of formal deductive proof.
- **Discrepancies documented in `## Formalization Notes`**: Two minor mathematical misstatements in `arXiv:2605.13878v1` (`3paper.tex:92` and `3paper.tex:228-233`) are proved false via compiling counterexamples and proved in corrected form; see `## Formalization Notes`.

## Module Map

| Module | Source Correspondence (`3paper.tex`) | Main Declarations (`Papers.arxiv_2605_13878.*`) |
|:--- |:--- |:--- |
| [`Papers/arxiv-2605.13878.lean`](Papers/arxiv_2605_13878/) | Root export module | Re-exports all five formalization modules |
| [`DrivingReparam.lean`](Papers/arxiv_2605_13878/DrivingReparam.lean) | Sections II & Methods (`3paper.tex:60-78, 195-210`, Eqs. (1)–(3)) | `IsBinarySignSequence`, `cumSignSum`, `stepTrajectory`, `forcingTrajectory`, `auxDrivingTrajectory`, `affineReparam`, `stepRatio_eq`, `cumRatio_eq`, `forcing_eq_affineReparam_auxDriving`, `auxDriving_eq_affineReparam_forcing` |
| [`DynamicalSystems.lean`](Papers/arxiv_2605_13878/DynamicalSystems.lean) | Synthetic & Network Systems (`3paper.tex:88-98, 175-185`) | `networkVectorField`, `homogeneousNetworkVectorField`, `sum_homogeneousNetworkVectorField_eq_sum_self`, `cuspRhs`, `cuspDiscriminant`, `cuspDiscriminant_eq_zero_iff_exists_degenerate`, `cusp_equilibrium_unique_of_nonpos`, `counterexample_paperCuspCurveVariant`, `kuramotoRhs`, `corotatingFreq`, `kuramotoRhs_add_const`, `sum_kuramotoRhs_corotating_eq_zero` |
| [`BasisLibrary.lean`](Papers/arxiv_2605_13878/BasisLibrary.lean) | Basis Library Construction (`3paper.tex:66-76, 195-225`, Eqs. (4)–(6)) | `MultiParamMonom`, `SingleParamMonom`, `card_multiParamMonom`, `card_singleParamMonom`, `multiParamBasisFn`, `singleParamBasisFn`, `multiParamTrajFn`, `singleParamTrajFn`, `forwardCoeffMatrix`, `backwardCoeffMatrix`, `multiParamTrajFn_eq_sum_singleParamTrajFn`, `singleParamTrajFn_eq_sum_multiParamTrajFn`, `multiParamFeatureMatrix`, `singleParamFeatureMatrix` |
| [`BasisEquivalence.lean`](Papers/arxiv_2605_13878/BasisEquivalence.lean) | Equivalence Theorem for Basis Functions (`3paper.tex:226-235`, Eqs. (4)–(8)) | `IsAlgIndepUpToDegree`, `equivalence_theorem_basis_functions`, `counterexample_zero_delta_nu` |
| [`LeastSquaresAndMetrics.lean`](Papers/arxiv_2605_13878/LeastSquaresAndMetrics.lean) | Least-Squares Regression, Grid Search & Metrics (`3paper.tex:237-285`) | `IsNormalEquationSol`, `sampled_inferred_equation_eq`, `governing_equation_equiv`, `ridgeRegMatrix`, `ridgePinvEst`, `ridgeRegMatrix_isUnit_and_pinv_eq_inv`, `ridgePinvEst_eq_inv_mul`, `ridgePinvEst_isNormalEquationSol`, `gridInitCandidates`, `gridStepCandidates`, `pinvNormalizedError`, `aicCriterion`, `epsAicCriterion`, `smape`, `ned`, `joint_nonvacuity_cusp_inference` |
