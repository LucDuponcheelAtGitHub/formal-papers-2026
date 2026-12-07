# Formalization of *A Finite Data Based Regularization in a Normed Linear Space Setting* (`arXiv:2609.11960`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: M. Thamban Nair
- **Title**: *A Finite Data Based Regularization in a Normed Linear Space Setting*
- **Source**: `FDR.tex` (`arXiv:2609.11960v1`; license record in `SOURCE_LICENSE.txt`; note that `arxiv_metadata.json` is absent in the staged source, so no specific `vN` version suffix is recorded)
- **Umbrella module**: [`Papers.arxiv_2609_11960`](Papers/arxiv_2609_11960/)
- **Namespace**: `Papers.arxiv_2609_11960`
- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

- **Dimension typos in source prose**: Lines 504, 510, and 606 of `FDR.tex` print $\mathbb{R}^n$ for the $k$-tuples $\mathbf{u}, \mathbf{v}, \tilde{\mathbf{v}} \in \mathbb{R}^k$ associated with the $k \times k$ Gram system; the formalization uses the exact index type `Fin k`.
- **Direct Cauchy–Schwarz in Theorem 6.3**: The proof text on lines 671–672 combines the triangle inequality with the noise-free bound of Theorem 6.1 and the perturbation bound of Section 6.2, which bounds $\|f^\dagger - \tilde{f}_\lambda\|_\mathcal{X}$ by $(\sum_{j=1}^k \|h_j\|_\mathcal{X}^2)^{1/2}(\|\mathbf{u}^\dagger - \mathbf{u}_\lambda\|_{\mathbb{R}^k} + \|\mathbf{u}_\lambda - \tilde{\mathbf{u}}_\lambda\|_{\mathbb{R}^k})$. The inequality for $\|f^\dagger - \tilde{f}_\lambda\|_{\mathcal{X}}$ in Theorem 6.3 itself is true directly by applying Cauchy–Schwarz to $f^\dagger - \tilde{f}_\lambda = \sum_{j=1}^k (\alpha_j - \tilde{\gamma}_j) h_j$, which is the proof formalized in `Papers.arxiv_2609_11960.norm_generalizedSol_sub_noisyRegSol_le`.
- **Hilbert-space Tikhonov identification in Remark 6.4**: Lines 684–686 identify $\{\psi_1, \dots, \psi_k\}$ with an orthonormal basis of $\mathcal{X}_0$; in `Papers.arxiv_2609_11960.regSol_hilbert_tikhonov_eq` and `Papers.arxiv_2609_11960.regSol_eq_tikhonovOp_of_riesz`, this Riesz identification is stated explicitly as `∀ j, ψ j = InnerProductSpace.toDual ℝ X (h j)`.

The notes below record the compiled-source statement discrepancies encountered while formalizing M. Thamban Nair, *A Finite Data Based Regularization in a Normed Linear Space Setting* (`FDR.tex`, `arXiv:2609.11960`; note that `arxiv_metadata.json` is absent in the staged source).

---

### 1. Section 1: Numerator of the Lagrange–Urysohn Basis Functions (`FDR.tex`, lines 177–181)

#### Source Statement
In Section 1 (*Introduction*), for a compact subset $\Omega \subseteq \mathbb{R}^d$ and distinct training points $x_1, \dots, x_n \in \Omega$, the text sets $E_j = \{x_i : i = 1, \dots, n;\, i \ne j\}$ and defines
$$f_j(x) = \frac{d(x, x_j)}{d(x, x_j) + \mathrm{dist}(x, E_j)}, \quad x \in \Omega,$$
stating that each $f_j$ is continuous on $\Omega$ with $f_j(x_j) = 1$ and $f_j(x_i) = 0$ for $i \ne j$, so that $f(x) = \sum_{j=1}^n \xi_j f_j(x)$ satisfies $f(x_j) = \xi_j$.

#### Note
With $d(x, x_j)$ in the numerator (instead of $\mathrm{dist}(x, E_j)$), the Kronecker delta conditions are inverted whenever $n \ge 2$ and the nodes are distinct:
- At $x = x_j$, $d(x_j, x_j) = 0$ while $\mathrm{dist}(x_j, E_j) > 0$, so $f_j(x_j) = 0 \ne 1$.
- At $x = x_i$ ($i \ne j$), $\mathrm{dist}(x_i, E_j) = 0$ while $d(x_i, x_j) > 0$, so $f_j(x_i) = 1 \ne 0$.
- Consequently $\sum_{j=1}^n \xi_j f_j(x_i) = \sum_{j \ne i} \xi_j$, which generally disagrees with $\xi_i$.
- In addition, when $n = 1$, $E_0 = \emptyset$ and $\mathrm{dist}(x, \emptyset)$ is not finite (under Mathlib's convention `Metric.infDist x ∅ = 0`, the denominator vanishes at $x_0$).

#### Lean Counterexample
Defined and verified in [`InterpolationAndExamples.lean`](Papers/arxiv_2609_11960/InterpolationAndExamples.lean):
- `Papers.arxiv_2609_11960.literalInterpolantTerm`: literal transcription of the displayed formula.
- `Papers.arxiv_2609_11960.literalInterpolantTerm_finTwo_unitIcc`: on the compact domain $\Omega = [0, 1] \subseteq \mathbb{R}$ with distinct nodes $x = (0, 1)$ and target vector $\xi = (1, 0)$, proves
  $$f_0(0) = 0 \ne 1, \qquad f_0(1) = 1 \ne 0, \qquad \sum_{j=0}^{1} \xi_j f_j(0) = 0 \ne 1 = \xi_0.$$

#### Amended Statement
For $n \ge 2$ with distinct nodes, placing $\mathrm{dist}(x, E_j)$ in the numerator yields
$$f_j(x) = \frac{\mathrm{dist}(x, E_j)}{d(x, x_j) + \mathrm{dist}(x, E_j)},$$
and for $n = 1$ the unique basis function is the constant function $1$. Formalized with full continuity, nonnegativity, Kronecker-delta, and compact Euclidean interpolation proofs in:
- `Papers.arxiv_2609_11960.lagrangeUrysohnDenom_pos`
- `Papers.arxiv_2609_11960.lagrangeUrysohnTerm`, `Papers.arxiv_2609_11960.lagrangeUrysohnTerm_apply_self`, `Papers.arxiv_2609_11960.lagrangeUrysohnTerm_apply_ne`
- `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant`, `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant_apply_node`, `Papers.arxiv_2609_11960.lagrangeUrysohnInterpolant_compact_euclidean`

---

### 2. Section 4, Remark 4.4: Orthogonal Subspace Alignment for Moore–Penrose Agreement (`FDR.tex`, lines 487–489)

#### Source Statement
Following Theorem 4.3 in Section 4 (*Identification of a unique least-square solution*), the concluding remark (Remark 4.4, lines 487–489) states:
> It is to be observed that if $\mathcal{X}$ is a Hilbert space, then $f^\dagger$ obtained in Theorem 4.3 is nothing but $\Phi^\dagger(\xi)$, where $\Phi^\dagger : \mathbb{R}^n \to \mathcal{X}$ is the generalized (Moore-Penrose) inverse of $\Phi$.

#### Note
In Section 4 (`lines 424–433`), $\mathcal{X}_0 = \mathrm{span}\{h_1, \dots, h_k\}$ is constructed from an arbitrary biorthogonal tuple $h_1, \dots, h_k \in \mathcal{X}$ satisfying $\psi_i(h_j) = \delta_{ij}$ for a basis $\psi_1, \dots, \psi_k$ of $\mathrm{span}\{\varphi_1, \dots, \varphi_n\}$. Any such tuple yields a direct-sum decomposition $\mathcal{X} = N(\Phi) \oplus \mathcal{X}_0$ and a unique least-squares normal-equation solution $f^\dagger \in \mathcal{X}_0$, even though $\mathcal{X}_0$ need not equal $N(\Phi)^\perp$ when $\mathcal{X}$ is a Hilbert space. Because the Moore–Penrose pseudoinverse $\Phi^\dagger(\xi)$ is characterized as the unique least-squares solution belonging to $N(\Phi)^\perp$, an oblique choice $\mathcal{X}_0 \ne N(\Phi)^\perp$ yields $f^\dagger \ne \Phi^\dagger(\xi)$.

#### Lean Counterexample
Verified in [`Witnesses.lean`](Papers/arxiv_2609_11960/Witnesses.lean):
- `Papers.arxiv_2609_11960.not_generalizedSol_eq_moorePenrose_oblique_finTwo`: on the real Hilbert space $\mathcal{X} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), with $n = k = 1$, $\varphi_0 = \psi_0 = \langle e_0, \cdot \rangle$, positive weight $w = (1)$, target $\xi = (1)$, and oblique biorthogonal vector $h_0 = (1, 1)$, all standing and local hypotheses of Theorems 4.2 and 4.3 hold ($\psi_0(h_0) = 1$, $\mathrm{span}\{\psi_0\} = \mathrm{span}\{\varphi_0\}$), yet $\mathrm{span}\{h_0\} \ne N(\Phi)^\perp$ and
  $$f^\dagger = (1, 1) \ne (1, 0) = \Phi^\dagger(\xi).$$

#### Amended Statement
Assuming the orthogonal subspace-alignment condition $\mathcal{X}_0 = \mathrm{span}\{h_1, \dots, h_k\} = N(\Phi)^\perp$, the generalized solution $f^\dagger$ equals $\Phi^\dagger(\xi)$ for every $\xi$; moreover, in any complete real inner product space, a biorthogonal tuple $h$ with $\mathrm{span}\{h_1, \dots, h_k\} = N(\Phi)^\perp$ always exists for any linearly independent spanning $\psi$. Formalized in [`SubspaceDecomposition.lean`](Papers/arxiv_2609_11960/SubspaceDecomposition.lean):
- `Papers.arxiv_2609_11960.generalizedSol_eq_moorePenrose`
- `Papers.arxiv_2609_11960.exists_biorthogonal_span_eq_orthogonal_ker`

## Source & Attribution

- **Title**: *A Finite Data Based Regularization in a Normed Linear Space Setting*
- **Author(s)**: M. Thamban Nair
- **Copyright**: Copyright © 2026 M. Thamban Nair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11960 (`arXiv:2609.11960`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, examples, theorems, propositions, lemmas, corollaries, and technical remarks across Sections 1–6 (`lines 143–702`) of `FDR.tex` directly on canonical Lean/Mathlib spaces (`NormedAddCommGroup`, `NormedSpace ℝ`, `StrongDual ℝ`, `InnerProductSpace ℝ`, `Lp`, `C(↥Ω, ℝ)`, `RKHS`, `EuclideanSpace ℝ`, and `Matrix`), without finite-dimensionality restrictions on the domain space $\mathcal{X}$.

Informal prose commentary in `FDR.tex`—specifically Remark 1.1 (`lines 206–212`) comparing exact least-squares fitting with regression over probability measures, Remarks 6.5–6.6 (`lines 689–697`) discussing literature order-optimality and fixed-$n$ dependence, and Section 7 (`lines 699–702`) concluding remarks—is narrative exposition and is not formalized as theorem statements. Two statement discrepancies identified in the compiled LaTeX source are documented in `## Formalization Notes` with compiling Lean counterexamples and amended statements.

### Mathematical Pipeline

1. **Concrete Function-Space Settings (Sections 1–2)**:
   - Continuous Lagrange–Urysohn interpolation on compact $\Omega \subseteq \mathbb{R}^d$ and continuity/norm-1 evaluation functionals `ContinuousMap.evalCLM`.
   - Reproducing kernel Hilbert space (RKHS) point-evaluation representers $k_x$ and reproducing kernel symmetry.
   - Continuous-kernel integral operators $K : \mathcal{X} \to C(\Omega, \mathbb{R})$ on subspaces $\mathcal{X} \subseteq L^p(\Omega)$ ($1 \le p \le \infty$) with $L^2(\Omega)$ Riesz representers $k_{x_i}$, general pullbacks $\varphi_i = \psi_i \circ K$, and subset integral functionals $\varphi_i(f) = \int_{\Omega_i} f(x)\,dx$.
2. **Dual Surjectivity, Adjoints, and Least-Squares Normal Equations (Section 3)**:
   - Surjectivity of evaluation maps onto $\mathbb{K}^m$ / $\mathbb{R}^n$ iff linear independence of functionals, and existence of biorthogonal primal tuples (over arbitrary, possibly infinite-dimensional vector and normed spaces).
   - Arbitrary and positive-weight inner product structures on $\mathbb{R}^n$ (`InnerEuclideanSpace`, `WeightedEuclideanSpace`), the continuous dual adjoint $\Phi^* : \mathbb{R}^n \to \mathcal{X}^*$, weighted coordinate expansions, $N(\Phi^*) = R(\Phi)^\perp$ and $N(\Phi^*\Phi) = N(\Phi)$, and the normed-space least-squares / normal-equation equivalence $\Phi^*\Phi(f) = \Phi^*(\xi)$.
3. **Subspace Decomposition & Unique Generalized Solution (Section 4)**:
   - Extraction of a linearly independent spanning dual tuple $\psi_1, \dots, \psi_k$ ($k \le n$) and biorthogonal primal vectors $h_1, \dots, h_k \in \mathcal{X}$.
   - Continuous projection $Q(f) = \sum_{i=1}^k \psi_i(f) h_i$ realizing $\mathcal{X} = N(\Phi) \oplus \mathcal{X}_0$ ($\mathcal{X}_0 = \mathrm{span}\{h_1, \dots, h_k\}$), the splitting norm $\|f\|_0 = \|f - Q(f)\| + \|Q(f)\|$, and existence and uniqueness of the minimal splitting-norm generalized solution $f^\dagger \in \mathcal{X}_0$.
   - Hilbert-space identification $f^\dagger = \Phi^\dagger(\xi)$ under the subspace alignment hypothesis $\mathcal{X}_0 = N(\Phi)^\perp$ (along with guaranteed existence of an orthogonally aligned biorthogonal tuple $h$).
4. **Matrix Reduction and Tikhonov Regularization Estimates (Sections 5–6)**:
   - Equivalence of $f_0 = \sum_{j=1}^k \alpha_j h_j$ solving the normal equation with the $k \times k$ Gram system $\mathbf{A}\mathbf{u} = \mathbf{v}$, where $a_{\ell j} = \sum_{i=1}^n w_i \varphi_i(h_j)\varphi_i(h_\ell)$; symmetry, positive definiteness, and invertibility of $\mathbf{A}$; unique exact coefficients $\mathbf{u}^\dagger$ and source-condition vector $\mathbf{w} = \mathbf{A}^{-1}\mathbf{u}^\dagger$.
   - Regularized Gram system $(\mathbf{A} + \lambda \mathbf{I})\mathbf{u}_\lambda = \mathbf{v}$ ($\lambda > 0$), $O(\lambda)$ noise-free error bounds, operator-level Tikhonov bridge $\mathbf{B}^* \mathbf{B} = \mathbf{A}$ for the weighted design operator $\mathbf{B}$, noisy-data bounds, $O(\delta^{2/3})$ order-optimal convergence under $\|\xi - \tilde{\xi}\|_w \le \delta$ and $\lambda_\delta = \delta^{2/3}$, and dual / Hilbert Tikhonov normal equations.
5. **Intended-Domain Witnesses & Counterexamples**:
   - Concrete infinite-dimensional non-Hilbert Banach witness on $C([0, 1], \mathbb{R})$ (not finite-dimensional, violating parallelogram law) executing the full Sections 3–6 pipeline with $n = 3, k = 2$, non-surjective $\Phi$, non-diagonal $2 \times 2$ Gram matrix, and noisy $\delta^{2/3}$ estimates.
   - Infinite-dimensional $L^2(\Omega)$ witnesses connecting Examples 2.1–2.3 (`subsetIntegralFunctional`, `continuousKernelEvalFunctional`, `composedFunctional`) through Sections 3–6, Moore–Penrose agreement, and Hilbert Tikhonov identification.

## Module & Source Correspondence

| Lean Module | Source Section (`FDR.tex`) | Main Declarations (`Papers.arxiv_2609_11960.*`) |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_11960`](Papers/arxiv_2609_11960/) | Umbrella (Sections 1–6) | Re-exports all 8 submodules |
| [`InterpolationAndExamples.lean`](Papers/arxiv_2609_11960/InterpolationAndExamples.lean) | Sec. 1 (`lines 176–189`), Sec. 2 Ex. 2.1–2.3 (`lines 221–253`) | `literalInterpolantTerm`, `literalInterpolantTerm_finTwo_unitIcc`, `lagrangeUrysohnTerm`, `lagrangeUrysohnInterpolant`, `compactSubset_evalCLM_norm`, `rkhsEval_existsUnique_representer`, `continuousKernelIntegralCLM`, `continuousKernelEvalFunctional`, `composedFunctional`, `subsetIntegralFunctional`, `euclidean_finTwo_nonvacuity_witness` |
| [`DualSurjectivity.lean`](Papers/arxiv_2609_11960/DualSurjectivity.lean) | Sec. 3, Sec. 4 | `surjective_evalMap_iff_linearIndependent`, `exists_biorthogonal_of_linearIndependent`, `phiEvalMap`, `surjective_phiEvalMap_iff_linearIndependent`, `linearIndependent_of_biorthogonal`, `existsUnique_span_eval_eq`, `exists_linearIndependent_span_eq` |
| [`WeightedInnerSpace.lean`](Papers/arxiv_2609_11960/WeightedInnerSpace.lean) | Sec. 3 (`lines 257–258, 285–298, 326–328`) | `InnerEuclideanSpace`, `weightedInnerCore`, `WeightedEuclideanSpace`, `weightedNorm_eq_sqrt`, `weightedEuclideanEquiv`, `stdInnerCore`, `phiOp`, `ker_phiOp_eq_iInf_ker`, `phiOp_surjective_iff`, `isCompl_range_phiOp_orthogonal` |
| [`DualAdjointAndLeastSquares.lean`](Papers/arxiv_2609_11960/DualAdjointAndLeastSquares.lean) | Sec. 3 | `phiAdjoint`, `opNorm_phiAdjoint_le`, `normalDualOp`, `phiAdjoint_weighted_eq`, `normalDualOp_weighted_eq`, `ker_phiAdjoint_eq_orthogonal_range`, `ker_normalDualOp_eq_ker_phiOp`, `forall_norm_sub_le_iff_normal_eq`, `isGLB_norm_sub_phiOp_iff_normal_eq`, `exists_isLeastSquares_phiOp` |
| [`SubspaceDecomposition.lean`](Papers/arxiv_2609_11960/SubspaceDecomposition.lean) | Sec. 4 (Thms. 4.2–4.3, Rem. 4.4 `lines 487–489`) | `projQ`, `isIdempotentElem_projQ`, `ker_projQ_eq_ker_phiOp`, `isCompl_ker_phiOp_span`, `range_phiOp_eq_image_span`, `splittingNorm`, `generalizedSol`, `existsUnique_min_splittingNorm_normal_eq`, `generalizedSol_eq_moorePenrose`, `exists_biorthogonal_span_eq_orthogonal_ker` |
| [`MatrixReduction.lean`](Papers/arxiv_2609_11960/MatrixReduction.lean) | Sec. 5, Sec. 6.2 (`lines 615–630`) | `designMatrix`, `gramMatrix`, `rhsVec`, `gramMatrix_eq_transpose_mul_diagonal_mul`, `sum_smul_eq_generalizedSol_iff_gramMatrix_mulVec`, `gramMatrix_posDef`, `isUnit_gramMatrix`, `exactCoeff`, `sourceCoeff`, `sum_exactCoeff_smul_eq_generalizedSol` |
| [`RegularizationEstimates.lean`](Papers/arxiv_2609_11960/RegularizationEstimates.lean) | Sec. 6 (Thms. 6.1, 6.3, Rem. 6.4) | `dampedGramMatrix`, `dampedGramMatrix_posDef`, `regCoeff`, `regSol`, `designOp`, `designOp_tikhonovOp_eq_regCoeff`, `norm_exactCoeff_sub_regCoeff_le`, `norm_generalizedSol_sub_regSol_le`, `isBigO_generalizedSol_sub_regSol`, `norm_exactCoeff_sub_noisyRegCoeff_rpow`, `norm_generalizedSol_sub_noisyRegSol_rpow`, `regSol_dual_tikhonov_eq`, `regSol_eq_tikhonovOp_of_riesz` |
| [`Witnesses.lean`](Papers/arxiv_2609_11960/Witnesses.lean) | Sections 1–6 witnesses & Sec. 4 Rem. 4.4 counterexample (`lines 487–489`) | `not_finiteDimensional_continuousMap_unitIcc`, `unitIcc_continuousMap_not_parallelogram`, `unitIcc_continuousMap_full_pipeline_witness`, `not_finiteDimensional_lp_unitClosedBall`, `subsetIntegralFunctional_two_linearIndependent_witness`, `subsetIntegralFunctional_two_orthonormal_tikhonov_witness`, `continuousKernelEvalFunctional_two_pipeline_witness`, `not_generalizedSol_eq_moorePenrose_oblique_finTwo` |
