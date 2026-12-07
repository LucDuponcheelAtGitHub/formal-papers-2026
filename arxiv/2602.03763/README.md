# Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes* by Mathias Hudoba de Badyn and Tyler Summers (`arXiv:2602.03763v1`; 2025 IEEE 64th Conference on Decision and Control (CDC), pp. 5276–5281).

## Scope

- **Formalized version**: `arXiv:2602.03763v1` (compiled `initial.tex`).
- **Coverage**: All compiled mathematical definitions, propositions, lemmas, theorems, and corollaries in Sections II–IV (Theorems 1, 4, 5, 6; Corollaries 2, 7; Lemma 3; Propositions 8, 9), the low-dimensional examples of Section II.C.1–2, and the Vietoris–Rips complex definition of Section V are formalized on canonical `AbstractSimplicialComplex`, `RealizationCell`, `IsPositiveSimplicialWeight`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.hermitianPseudoInverse`, and `NormedSpace.exp` carriers. The randomized 30-point numerical SDP solver experiment in Section V (Figs. 1–4) is empirical and is not re-executed inside Lean.
- **Repairs and counterexamples**: Several compiled statements in `arXiv:2602.03763v1` require sharpened hypotheses or corrected parameterizations/operators (in particular Theorem 4 Parts 2–3, Theorem 6, Corollary 7, and Propositions 8–9). Each discrepancy is documented in [Formalization Notes](#formalization-notes), with compiling Lean counterexamples on genuine finite simplicial complexes and strictly positive weights in `ExamplesAndErrata.lean` for the well-typed false statements (Items 1, 2, and 5) and direct repairs for the ill-typed operator/degree/sign typos (Items 3 and 4).

## Section-to-Module Map

| Paper section / statement | Module | Key declarations (`namespace Papers.arxiv_2602_03763`) |
| --- | --- | --- |
| Sec. II.B, Thm. 1 (Wu 2018 Thm. 5.11) | `Defs.lean` | `incidenceMatrix`, `coboundaryMatrix`, `weightedBoundaryMatrix`, `weightedInner_coboundaryMatrix_left`, `eq_weightedBoundaryMatrix_of_isAdjoint` |
| Sec. II.B–C, Cor. 2 (`cor:lap`) | `Defs.lean` | `downLaplacian`, `upLaplacian`, `hodgeLaplacianMatrix`, `downLaplacian_succ_eq`, `upLaplacian_eq`, `symmHodgeLaplacian`, `symmHodgeLaplacian_mulVec_eq_hodgeLaplacian` |
| Sec. II.C.1–2 (2-simplex & edge consensus) | `ExamplesAndErrata.lean`, `HodgeFlows.lean` | `hodgeLaplacianMatrix_twoDim_formulas`, `hodgeLaplacianMatrix_oneDim_formulas`, `weightedConsensus_iff_hodgeFlow_zero` |
| Sec. III, Lem. 3 (Wu 2018 Prop. 2.6) | `Defs.lean` | `weightedBoundaryMatrix_mul_succ`, `coboundaryMatrix_succ_mul`, `upLaplacian_mul_downLaplacian`, `downLaplacian_mul_upLaplacian` |
| Sec. III, Thm. 4 (`thr:1`, Parts 1–4) | `SpectralHodge.lean` | `weightedInner_eq_zero_of_down_up_eigenvector`, `downLaplacian_coboundary_eigenvector`, `coboundary_ne_zero_of_up_eigenvector`, `hodge_eigenvector_decomp`, `hodge_eigenvector_either_or_of_disjoint_spectrum`, `hodge_nonzero_eigenvalue_iff` |
| Sec. III, Thm. 5 (`thm:hodge_decomp`) | `SpectralHodge.lean` | `mem_ker_hodgeLaplacian_zero_iff`, `mem_ker_hodgeLaplacian_succ_iff`, `existsUnique_weightedHodgeDecomposition_zero`, `existsUnique_weightedHodgeDecomposition_succ` |
| Sec. III, Thm. 6 (`thm:num_hodge_decomp`, repaired) | `SpectralHodge.lean` | `weightedHodgeDecomposition_tfae`, `weightedHodgeDecomposition_zero_tfae`, `exists_leastSquares_hodgeDecomposition` |
| Sec. IV.A, eq. `Hodgeflows` & Cor. 7 (repaired) | `HodgeFlows.lean` | `hodgeFlowMatrix`, `hodgeFlow`, `hasDerivAt_hodgeFlow`, `eq_hodgeFlow_of_hasDerivAt`, `hodgeFlow_harmonic`, `hodgeFlow_decomposition_succ`, `weightedNormSq_hodgeFlow_antitone` |
| Sec. IV.B, kernel regularization & Schur LMI | `MatrixSpectralSDP.lean` | `IsOrthonormalKernelBasis`, `posDef_add_kernelProj`, `hermitianPseudoInverse_eq_inv_sub_kernelProj`, `trace_hermitianPseudoInverse_eq_sub_card`, `trace_hermitianPseudoInverse_eq_sum_filter_inv_eigenvalues`, `posSemidef_fromBlocks_add_kernelProj_iff`, `isLeast_trace_sdp_of_posDef`, `minNonzeroEigenvalue`, `isGreatest_mineig_sdp_of_posSemidef` |
| Sec. IV.B, Prop. 8 (`sdp-traceinv`, repaired) | `SpectralOptimization.lean` | `paramSymmHodgeLaplacian`, `paramSymmHodgeLaplacian_eq_symmHodgeLaplacian`, `ker_paramSymmHodgeLaplacian_eq`, `convexOn_tracePseudoInverse_paramSymmHodge`, `sdp_tracePseudoInverse_equiv`, `sdp_tracePseudoInverse_upper_equiv` |
| Sec. IV.B, Prop. 9 (`sdp-mineig`, repaired) | `SpectralOptimization.lean` | `concaveOn_minNonzeroEigenvalue_paramSymmHodge`, `sdp_minNonzeroEigenvalue_equiv`, `sdp_minNonzeroEigenvalue_upper_equiv` |
| Sec. V, Vietoris–Rips complex, non-vacuity & errata | `ExamplesAndErrata.lean` | `closedVietorisRipsComplex`, `closedVietorisRipsComplex_eq_vietorisRipsComplex_of_no_eq_dist`, `diamondComplex_joint_nonvacuity`, `erratum_*` |

## Source & Attribution

- **Title**: *Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes*
- **Author(s)**: Mathias Hudoba de Badyn, Tyler Summers
- **Copyright**: Copyright © 2026 Mathias Hudoba de Badyn, Tyler Summers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03763 (`arXiv:2602.03763v1`); DOI: https://doi.org/10.1109/CDC57313.2025.11312795; 2025 IEEE 64th Conference on Decision and Control (CDC), 5276-5281
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below refer to the compiled source `initial.tex` of `arXiv:2602.03763v1` (*Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes*, Mathias Hudoba de Badyn and Tyler Summers). Every well-typed false statement (Items 1, 2, and 5) is accompanied by a compiling Lean 4 counterexample on genuine `AbstractSimplicialComplex` carriers with strictly positive simplicial weights in `Papers/arxiv_2602_03763/ExamplesAndErrata.lean`, while ill-typed operator/degree/sign typos (Items 3 and 4) are repaired directly; each item is paired with its sharp repaired theorem in the corresponding module.

### 1. Theorem 4, Part 2 (`thr:1`, `initial.tex` line 293): missing nonzero-eigenvalue hypothesis

- **Source statement (`arXiv:2602.03763v1`, Theorem 4(2))**: "If $v$ is an eigenvector of $L_{k-1}^u$, then $B_k^T v$ is an eigenvector of $L_k^d$ with the same eigenvalue."
- **Discrepancy**: The algebraic identity $L_k^d (B_k^T v) = B_k^T (L_{k-1}^u v) = \lambda (B_k^T v)$ holds for all $\lambda$, but when $\lambda = 0$ one can have $B_k^T v = 0$, in which case $B_k^T v$ is the zero vector rather than an eigenvector.
- **Compiling counterexample**: `Papers.arxiv_2602_03763.erratum_thm4_part2_zero_eigenvalue` (`ExamplesAndErrata.lean`) on the 1-simplex $K_2$ (`edgeComplex`) with unit weights and $v = (1, 1) \neq 0$, where $L_0^u v = 0$ and $B_1^T v = 0$.
- **Repaired theorem**: `downLaplacian_coboundary_eigenvector` and `coboundary_ne_zero_of_up_eigenvector` (`SpectralHodge.lean`) prove both the eigenvalue equation for all $\lambda$ and non-vanishing $B_k^T v \neq 0$ whenever $\lambda \neq 0$ and $v \neq 0$.

### 2. Theorem 4, Part 3 (`thr:1`, `initial.tex` line 294): shared nonzero eigenvalues of $L_k^d$ and $L_k^u$

- **Source statement (`arXiv:2602.03763v1`, Theorem 4(3))**: "The eigenvectors associated with the nonzero eigenvalues $\lambda$ of $L_k$ are either the eigenvectors of $L_k^d$ or $L_k^u$."
- **Discrepancy**: Because $L_k^d L_k^u = L_k^u L_k^d = 0$, every $\lambda$-eigenvector $x$ of $L_k$ ($\lambda \neq 0$) decomposes uniquely as $x = x_d + x_u$ with $L_k^d x_d = \lambda x_d$ and $L_k^u x_u = \lambda x_u$. However, when $\lambda$ is simultaneously a nonzero eigenvalue of both $L_k^d$ and $L_k^u$, any linear combination $x_d + x_u$ with both $x_d \neq 0$ and $x_u \neq 0$ is a $\lambda$-eigenvector of $L_k$ that is an eigenvector of neither $L_k^d$ nor $L_k^u$.
- **Compiling counterexample**: `Papers.arxiv_2602_03763.erratum_thm4_part3_shared_eigenvalue` (`ExamplesAndErrata.lean`) on the filled 2-simplex $\Delta_2$ (`triangleComplex`) with unit weights in degree $k = 1$, where $L_1 = 3 I_3$ and the standard basis vector $x = e_{01}$ satisfies $L_1 x = 3 x$ while $L_1^d x$ and $L_1^u x$ are not scalar multiples of $x$.
- **Repaired theorems**: `hodge_eigenvector_decomp` (unique splitting $x = x_d + x_u$ for every $\lambda \neq 0$) and `hodge_eigenvector_either_or_of_disjoint_spectrum` (the "either/or" dichotomy whenever $\lambda$ is not shared by both $L_k^d$ and $L_k^u$) in `SpectralHodge.lean`.

### 3. Theorem 6 (`thm:num_hodge_decomp`, `initial.tex` lines 327–371): degree-index and operator typos in the numerical Hodge decomposition

- **Source statement (`arXiv:2602.03763v1`, Theorem 6, equations at lines 338, 344, 347, and proof at lines 356–361)**:
  - Line 338 (`eq:lap1`, repeated at line 361 `eq:int1`) writes $L_k^u \alpha = W_{k-1}^{-1} B_k W_k s^k$ with degree index $k$ on $L^u$ instead of $k-1$. Since $\alpha = s^{k-1} \in C_{k-1}$ and $W_{k-1}^{-1} B_k W_k s^k = \partial_k s^k \in C_{k-1}$, the normal equation must use $L_{k-1}^u = \partial_k \partial_k^\dagger = W_{k-1}^{-1} B_k W_k B_k^T : C_{k-1} \to C_{k-1}$, whereas $L_k^u$ acts on $C_k$. (Equation `eq:lap2` at line 339, $L_{k+1}^d \beta = B_{k+1}^T s^k$, has the correct degree and operator.)
  - Line 344 (`eq:ls1`) writes $\min_\alpha \|\partial_1 \alpha - s^k\|_{W_k}^2$ using the fixed degree-1 boundary operator $\partial_1$ instead of the $k$-coboundary operator $\partial_k^\dagger = B_k^T : C_{k-1} \to C_k$ (and the proof at line 356 writes $\partial_k \partial_k^T$ in place of $\partial_k \partial_k^\dagger$).
  - Line 347 (`eq:ls2`) writes $\min_\beta \|\partial_2^T \beta - s^k\|_{W_k}^2$ using the fixed degree-2 transpose $\partial_2^T$ instead of the weighted boundary operator $\partial_{k+1} = W_k^{-1} B_{k+1} W_{k+1} : C_{k+1} \to C_k$ (and line 357 writes $\partial_{k+1}^T$ in place of $\partial_{k+1}^\dagger = B_{k+1}^T$).
- **Repaired theorems**: `weightedHodgeDecomposition_tfae`, `weightedHodgeDecomposition_zero_tfae`, and `exists_leastSquares_hodgeDecomposition` (`SpectralHodge.lean`) prove exact equivalence among (1) the weighted Hodge decomposition $s^k = B_k^T \alpha + s_H + \partial_{k+1} \beta$ with $s_H \in \ker(L_k)$, (2) the normal equations $L_{k-1}^u \alpha = \partial_k s^k$ and $L_{k+1}^d \beta = B_{k+1}^T s^k$, and (3) the $W_k$-norm least-squares problems $\min_\alpha \|B_k^T \alpha - s^k\|_{W_k}^2$ and $\min_\beta \|\partial_{k+1} \beta - s^k\|_{W_k}^2$.

### 4. Corollary 7 (`initial.tex` lines 466–473): signs, operators, and type dimensions in Hodge flow decomposition

- **Source statement (`arXiv:2602.03763v1`, Corollary 7, equation at line 470)**: Writes $\dot{x}^k(t) = L_k^d x^{k-1}(t) + L_{k+1}^u x^{k+1}(t)$ for $x^{k-1}(t) \in C_{k-1}$ and $x^{k+1}(t) \in C_{k+1}$.
- **Discrepancy**: In addition to omitting the minus signs from $\dot{x}^k = -L_k x^k$, the matrices $L_k^d$ (size $N_k \times N_k$) and $L_{k+1}^u$ (size $N_{k+1} \times N_{k+1}$) do not act on $C_{k-1}$ and $C_{k+1}$ into $C_k$. Applying $-L_k$ to a Hodge decomposition $x^k(t) = B_k^T \alpha(t) + x_H + \partial_{k+1} \beta(t)$ yields
  $$\dot{x}^k(t) = -L_k^d (B_k^T \alpha(t)) - L_k^u (\partial_{k+1} \beta(t)) = -B_k^T (L_{k-1}^u \alpha(t)) - \partial_{k+1} (L_{k+1}^d \beta(t)),$$
  where $\alpha(t) = e^{-t L_{k-1}^u} \alpha_0$ and $\beta(t) = e^{-t L_{k+1}^d} \beta_0$.
- **Repaired theorem**: `hodgeFlow_decomposition_succ` (`HodgeFlows.lean`).

### 5. Propositions 8 and 9 (`sdp-traceinv`, `sdp-mineig`, `initial.tex` lines 485–525): non-symmetry of $L_k$ and non-convexity/non-concavity in lower weights $w_{k-1}$

- **Source statements (`arXiv:2602.03763v1`, Propositions 8 and 9)**: State that for $L_k = B_k^T W_{k-1}^{-1} B_k W_k + W_k^{-1} B_{k+1} W_{k+1} B_{k+1}^T$ with fixed $W_k$ and variable lower/upper weights $w_{k-1}, w_{k+1}$: (a) $L_k$ is treated as symmetric in the LMIs and pseudoinverse formula $L_k^+ = (L_k + K K^T)^{-1} - K K^T$; (b) $L_k$ is stated to be linear in $w_{k-1}$ and $w_{k+1}$ (line 506); (c) $\operatorname{tr}(L_k^+)$ is stated to be jointly convex in $(w_{k-1}, w_{k+1})$ and formulable as an SDP (`sdp-traceinv`); (d) $\lambda_{\min}^+(L_k)$ is stated to be jointly concave in $(w_{k-1}, w_{k+1})$ and formulable as an SDP (`sdp-mineig`).
- **Discrepancies**:
  1. **Non-symmetry of $L_k$ when $W_k$ is not a scalar multiple of $I$**: $L_k$ is self-adjoint in the $W_k$-inner product, not the Euclidean inner product; the symmetric positive semidefinite matrix sharing the spectrum of $L_k$ is the similarity conjugate $\tilde{L}_k = W_k^{1/2} L_k W_k^{-1/2}$.
     - **Compiling counterexample**: `Papers.arxiv_2602_03763.erratum_hodgeLaplacian_not_symmetric` (`ExamplesAndErrata.lean`) on `edgeComplex` at $k = 0$ with strictly positive weights $w_0 = (1, 2)$, $w_1 = (1)$, where $L_0 \neq L_0^T$.
  2. **Inverse dependence on $w_{k-1}$ destroys convexity of $\operatorname{tr}(L_k^+)$ in $w_{k-1}$**: Because $L_k^d$ contains $W_{k-1}^{-1}$, $\tilde{L}_k$ is linear in the **inverse lower weights** $u = w_{k-1}^{-1}$ and **upper weights** $v = w_{k+1}$, not in $w_{k-1}$. On $K_2$ (`edgeComplex`) at $k = 1$ with fixed $W_1 = I_1$ and simplex lower weights $w_0 = (a, 1 - a)$ ($a \in (0, 1)$), $L_1(a) = (a^{-1} + (1 - a)^{-1})$ is $1 \times 1$ symmetric positive definite with $\operatorname{tr}(L_1(a)^+) = a(1 - a)$, which is strictly **concave** in $a$ and violates Jensen's inequality:
     $$\operatorname{tr}(L_1(1/2)^+) = \tfrac{1}{4} > \tfrac{3}{16} = \tfrac{1}{2}\operatorname{tr}(L_1(1/4)^+) + \tfrac{1}{2}\operatorname{tr}(L_1(3/4)^+).$$
     - **Compiling counterexample**: `Papers.arxiv_2602_03763.erratum_prop8_tracePseudoInverse_not_convex_in_lower_weights` (`ExamplesAndErrata.lean`).
  3. **Inverse dependence on $w_{k-1}$ destroys concavity and boundedness of $\lambda_{\min}^+(L_k)$ in $w_{k-1}$**: On the same complex with $W_1 = I_1$ and $w_0 = (a, 1 - a)$, $\lambda_{\min}^+(L_1(a)) = a^{-1} + (1 - a)^{-1}$, which is strictly **convex** in $a$ ($\lambda_{\min}^+(L_1(1/2)) = 4 < \frac{16}{3} = \frac{1}{2}\lambda_{\min}^+(L_1(1/4)) + \frac{1}{2}\lambda_{\min}^+(L_1(3/4))$) and unbounded above as $a \to 0^+$.
     - **Compiling counterexample**: `Papers.arxiv_2602_03763.erratum_prop9_minNonzeroEigenvalue_not_concave_and_unbounded` (`ExamplesAndErrata.lean`).
- **Repaired theorems**: In `SpectralOptimization.lean`, `paramSymmHodgeLaplacian` targets positive degrees $k = n + 1 \ge 1$ (where both lower weights $w_{k-1}$ and upper weights $w_{k+1}$ appear) and defines the symmetrically conjugated Laplacian $\tilde{L}_k(u, v) = W_k^{-1/2} B_{k+1} \operatorname{diag}(v) B_{k+1}^T W_k^{-1/2} + W_k^{1/2} B_k^T \operatorname{diag}(u) B_k W_k^{1/2}$ parameterized by inverse lower weights $u = w_{k-1}^{-1}$ and upper weights $v = w_{k+1}$. When the fixed middle weights satisfy $w_{\mathrm{mid}} > 0$, `paramSymmHodgeLaplacian` coincides with `symmHodgeLaplacian` (`paramSymmHodgeLaplacian_eq_symmHodgeLaplacian`), and for fixed $W_k = I$ and $W_{k-1} = I$ (as in the numerical experiments of Section V) it reduces identically to $L_k$ in $v = w_{k+1}$. On this carrier, we prove joint convexity/concavity and exact global SDP equivalence in `convexOn_tracePseudoInverse_paramSymmHodge`, `sdp_tracePseudoInverse_equiv`, `sdp_tracePseudoInverse_upper_equiv`, `concaveOn_minNonzeroEigenvalue_paramSymmHodge`, `sdp_minNonzeroEigenvalue_equiv`, and `sdp_minNonzeroEigenvalue_upper_equiv`.
