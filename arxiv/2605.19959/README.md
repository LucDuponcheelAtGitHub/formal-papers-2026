# Learning Orthonormal Bases for Function Spaces (`arXiv:2605.19959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hamidreza Kamkari, Mohammad Sina Nabizadeh, and Justin Solomon, *Learning Orthonormal Bases for Function Spaces* (`arXiv:2605.19959v1`, 2026). All formal mathematical statements and proofs are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing Hamidreza Kamkari, Mohammad Sina Nabizadeh, and Justin Solomon, *Learning Orthonormal Bases for Function Spaces* (`arXiv:2605.19959v1`). Every item corresponds directly to compiled LaTeX source in the source archive, includes a compiling formal counterexample on the paper's canonical carriers, and is accompanied by a proved adjusted formulation.

---

### 1. Joint Spacetime Continuity in Lemma 3 (`appendix/existence_proof.tex`, lines 26–28)

- **Compiled source claim**: In `appendix/existence_proof.tex` (Appendix A, lines 26–28), Lemma 3 states that for every $Q \in \mathcal{SO}(\mathrm{fin})$, there exist continuous maps $\alpha, \beta : [0, T] \times \Omega \to \mathbb{R}$ such that the solution $Q(T)$ of the rank-2 Lie ODE Eq. (17) satisfies $Q(T) = Q$.
- **Note**: Continuous spacetime functions $\alpha, \beta \in C([0, T] \times \Omega, \mathbb{R})$ generate time-dependent rank-2 kernels whose flow preserves the subspace of $L^2(\Omega, \mu)$ classes admitting continuous representatives when applied to continuous inputs. Because $\mathcal{SO}(\mathrm{fin})$ only requires trivial action on $V^\perp$ for some finite-dimensional subspace $V \subset L^2(\Omega, \mu)$, $V$ may contain discontinuous $L^2$ elements (such as step functions), which cannot be reached by jointly continuous spacetime controls.
- **Formal counterexample**: `Papers.arxiv_2605_19959.exists_mem_soFin_not_continuous_spacetime_reachable` in [`RankTwoReachability.lean`](Papers/arxiv_2605_19959/RankTwoReachability.lean) constructs an explicit $Q \in \mathcal{SO}(\mathrm{fin})$ on $\Omega = [0, 1]$ (with Lebesgue probability measure) that rotates the constant function $1$ to the Haar step function $\mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$, and proves that no $T \in \mathbb{R}$ and no $\alpha, \beta \in C(\mathbb{R} \times [0, 1], \mathbb{R})$ satisfy `lieOdeFlow ... T = Q`.
- **Formalization**:
  1. Using continuous curves $\alpha, \beta : \mathbb{R} \to H$ in the Hilbert space $H$, every $Q \in \mathcal{SO}(\mathrm{fin})$ is reached exactly at any $T > 0$ (`Papers.arxiv_2605_19959.soFin_subset_rankTwoReachableSet`).
  2. On $L^2(\Omega, \mu)$ with $\Omega$ compact, exact reachability by jointly continuous spacetime controls $\alpha, \beta \in C(\mathbb{R} \times \Omega, \mathbb{R})$ holds whenever the active finite-dimensional subspace $V$ consists of continuous representatives (`Papers.arxiv_2605_19959.exists_continuous_spacetime_flow_eq_of_mem_soFin_continuous_subspace`).
  3. On compact normal $\Omega$ with weakly regular finite Borel measure $\mu$, jointly continuous spacetime flows remain dense in $\mathcal{SO}(HS)$ under the Hilbert–Schmidt norm (`Papers.arxiv_2605_19959.dense_continuous_spacetime_rankTwoFlow_in_soHS_l2`), so Theorem 1 holds in full even for continuous spacetime MLPs (`Papers.arxiv_2605_19959.dense_ann_rankTwoFlow_in_soHS_l2`).

---

### 2. Hilbert–Schmidt Norm of $\exp(K)$ in the Proof of Lemma 4 (`appendix/existence_proof.tex`, Eqs. 30–31, lines 97–98)

- **Compiled source claim**: In `appendix/existence_proof.tex` (Appendix A, Eqs. 30–31, lines 97–98), the convergence $\lim_{n \to \infty} \|Q_n - Q\|_{HS} = 0$ is deduced from $\|\exp(K)[\exp(K_n - K) - I]\|_{HS} \le \|\exp(K)\|_{HS} \cdot \|\exp(\lim_{n\to\infty} K_n - K) - I\|_{HS}$.
- **Note**: On an infinite-dimensional separable Hilbert space $H$, an orthogonal operator $U \in \mathcal{SO}(HS)$ satisfies $\|U \varphi_n\|^2 = 1$ for every orthonormal basis vector $\varphi_n$, so $\|U\|_{HS}^2 = \sum_{n=1}^\infty 1 = \infty$. In particular, $\|\exp(K)\|_{HS}$ is never finite on infinite-dimensional separable $H$.
- **Formal counterexample**: `Papers.arxiv_2605_19959.not_isHilbertSchmidt_of_mem_soHS` in [`UniversalApproximation.lean`](Papers/arxiv_2605_19959/UniversalApproximation.lean) proves that for any $\mathbb{N}$-indexed Hilbert basis $\varphi$ of $H$, no $Q \in \mathcal{SO}(HS)$ is Hilbert–Schmidt.
- **Formalization**: Replacing $\|\exp(K)\|_{HS}$ with the bounded operator norm $\|\exp(K)\|_{\mathrm{op}} = 1$ via the two-sided Hilbert–Schmidt ideal inequality $\|A B\|_{HS} \le \|A\|_{\mathrm{op}}\,\|B\|_{HS}$ yields `Papers.arxiv_2605_19959.hilbertSchmidtNorm_mul_exp_sub_one_le`, proving $\|\exp(K_n) - \exp(K)\|_{HS} \le \|K_n - K\|_{HS} \exp(\|K_n - K\|_{\mathrm{op}}) \to 0$ (`Papers.arxiv_2605_19959.dense_soFin_in_soHS_hilbertSchmidt`).

---

### 3. Existence of a Maximizer in $\mathcal{SO}(HS)$ for Theorem 2 (`neurips_sections/theory2.tex`, lines 11–21; `appendix/diagonalization-theory.tex`, line 13)

- **Compiled source claim**: Theorem 2 (Eq. 7 in `neurips_sections/theory2.tex`, lines 11–21) writes the variational objective as $\max_{Q \in \mathcal{SO}(HS)} \sum_{i=1}^\infty p(i) \langle Q \varphi_i, A Q \varphi_i \rangle$ and considers an optimizer $Q^{\mathrm{opt}} \in \mathcal{SO}(HS)$, while `appendix/diagonalization-theory.tex` (line 13) asserts that the upper bound $\sum_{i=1}^\infty p(i) \lambda_i$ is achieved when $\Phi \in \mathcal{SO}(HS)$ diagonalizes $A$.
- **Note**: While the variational supremum over $\mathcal{SO}(HS)$ always equals $\sum_i p(i) \lambda_i$, a maximizer $Q^{\mathrm{opt}}$ need not belong to $\mathcal{SO}(HS)$ (or even to the full unitary group when $\ker A \neq \{0\}$ and $\operatorname{rank} A = \infty$). In particular, if $A$ is diagonalized only by an orthogonal change of basis whose difference from the identity is not Hilbert–Schmidt, then $\mathcal{SO}(HS)$ attains the supremum only asymptotically, not at an interior maximizer.
- **Formal counterexample**: `Papers.arxiv_2605_19959.exists_traceClass_pos_no_soHS_maximizer` in [`VariationalDiagonalization.lean`](Papers/arxiv_2605_19959/VariationalDiagonalization.lean) constructs, on any separable real Hilbert space with Hilbert basis $\{\varphi_i\}_{i \in \mathbb{N}}$, the positive trace-class operator $A = \sum_{i=0}^\infty 2^{-(i+1)} \psi_i \otimes \psi_i$ whose eigenvectors are pairwise $\pi/4$-rotations $\psi_{2k} = (\varphi_{2k} + \varphi_{2k+1})/\sqrt{2}$, $\psi_{2k+1} = (-\varphi_{2k} + \varphi_{2k+1})/\sqrt{2}$, and proves that every $Q \in \mathcal{SO}(HS)$ admits $Q' \in \mathcal{SO}(HS)$ with strictly greater objective value.
- **Formalization**:
  1. `Papers.arxiv_2605_19959.sSup_variationalDiagObjective_eq` proves unconditionally that the supremum over $\mathcal{SO}(HS)$ equals $\sum_{i=0}^\infty p(i) \lambda_i$.
  2. `Papers.arxiv_2605_19959.exists_soFin_maximizing_seq_variationalDiagObjective` constructs an explicit maximizing sequence $Q_n \in \mathcal{SO}(\mathrm{fin}) \subseteq \mathcal{SO}(HS)$ converging to the supremum and aligning $\varphi_0, \dots, \varphi_n$ with eigenvectors of $A$.
  3. `Papers.arxiv_2605_19959.exists_unitary_maximizer_variationalDiagObjective` establishes the exact unitary attainment criterion ($\ker A = \{0\}$ or $\operatorname{rank} A < \infty$) together with eigenvector rigidity for every unitary maximizer.
  4. `Papers.arxiv_2605_19959.variational_diagonalization_eigenvectors` proves the conditional eigenvector rigidity statement of Theorem 2 whenever a maximizer $Q^{\mathrm{opt}} \in \mathcal{SO}(HS)$ exists, and `Papers.arxiv_2605_19959.exists_nontrivial_soHS_maximizer_witness` proves this hypothesis is non-vacuously inhabited for non-identity $Q^{\mathrm{opt}} \in \mathcal{SO}(HS)$.

---

### 4. Placement of the Square in Algorithm 1 (`appendix/diagonalization-theory.tex`, line 41)

- **Compiled source claim**: In `appendix/diagonalization-theory.tex` (Algorithm 1, line 41), the Monte-Carlo quadrature estimator of $\langle X - \nu_\psi, Q_\theta \varphi_i \rangle^2$ from Eq. (9) and Appendix B Eq. (35) (`appendix/diagonalization-theory.tex`, line 24) is written as
  $$\mathcal{J}_{\mathrm{PCA}} \leftarrow \frac{1}{|\hat{\Omega}|} \sum_{\omega \in \hat{\Omega}} \langle X(\omega) - \nu_\psi(\omega), (Q_\theta \varphi_i)(\omega) \rangle^2.$$
- **Note**: Taking the quadrature average outside the square computes $\frac{1}{D} \sum_{j=1}^D \bigl((X_j - \nu_j)\, q_j\bigr)^2$ rather than the squared quadrature inner product $\bigl(\frac{1}{D} \sum_{j=1}^D (X_j - \nu_j)\, q_j\bigr)^2$. On scalar-valued $L^2(\Omega, \mu)$ functions, the literal line-41 formula measures pointwise correlation energy rather than the squared projection $\langle X - \nu, Q_\theta \varphi_i \rangle^2$.
- **Formal counterexample**: `Papers.arxiv_2605_19959.exists_algPcaLine41Obj_ne_quadratureObj` in [`VariationalApplications.lean`](Papers/arxiv_2605_19959/VariationalApplications.lean) evaluates both formulas on $D = 2$ uniform quadrature points with $\nu = (0, 0)$, $X = (1, -1)$, and $q = (1, 1)$, proving `algPcaQuadratureObj ν X q = 0` whereas `algPcaLine41Obj ν X q = 1 ≠ 0`.
- **Formalization**: Moving the square outside the quadrature sum defines `Papers.arxiv_2605_19959.algPcaQuadratureObj`, which satisfies the Cauchy–Schwarz variance bound `Papers.arxiv_2605_19959.algPcaQuadratureObj_le_mul` matching the continuous objective `Papers.arxiv_2605_19959.variationalDiagObjective_covOp`.

## Source & Attribution

- **Title**: *Learning Orthonormal Bases for Function Spaces*
- **Author(s)**: Hamidreza Kamkari, Mohammad Sina Nabizadeh, Justin Solomon
- **Copyright**: Copyright © 2026 Hamidreza Kamkari, Mohammad Sina Nabizadeh, Justin Solomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19959 (`arXiv:2605.19959v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across the root umbrella [`Papers.arxiv_2605_19959`](Papers/arxiv_2605_19959/).
- **Covered mathematical content**:
  - Hilbert–Schmidt skew-adjoint operators, integral-kernel adjoint/antisymmetry identities, Hilbert–Schmidt vs trace-class equivalence, time-ordered Lie ODE flows (`lieOdeFlow`), the Hilbert–Schmidt orthogonal group $\mathcal{SO}(HS)$ (Definition 1), finite-like orthogonal operators $\mathcal{SO}(\mathrm{fin})$ (Definition 2), and rank-2 reachable flows $\mathcal{Q}_T$.
  - Givens plane-rotation factorization of $SO(n)$ and $\mathcal{SO}(\mathrm{fin})$, continuous bump-control stitching, Lemma 3 (reachability of $\mathcal{SO}(\mathrm{fin})$), Lemma 4 (density of $\mathcal{SO}(\mathrm{fin})$ in $\mathcal{SO}(HS)$), Theorem 1 (density of $\mathcal{Q}_T$ in $\mathcal{SO}(HS)$), unitary Duhamel Hilbert–Schmidt stability, jointly continuous spacetime flow density on $L^2(\Omega, \mu)$, neural-network universal approximation on compact domains (Hornik / Leshno–Lin–Pinkus–Schocken and Cybenko), and the rank-$r$ generator parameterization $K_\theta(t) = U_\theta^\dagger(t)(M_\theta(t) - M_\theta(t)^\top)U_\theta(t)$.
  - Trace-class spectral decomposition, finite-prefix orthogonal alignment, infinite-dimensional von Neumann / Abel trace inequality, variational supremum characterization, Theorem 2 (conditional eigenvector rigidity when a maximizer in $\mathcal{SO}(HS)$ exists, together with an unconditional maximizing sequence in $\mathcal{SO}(\mathrm{fin})$, the exact $\ker A = \{0\} \vee \mathrm{rank}(A) < \infty$ unitary attainment criterion, and non-vacuity / non-attainment witnesses).
  - Variational operator applications and discrete algorithms: functional PCA (`covOp`), mean-centering decoupling, Algorithm 1, Neural Tangent Kernel (`ntkOp`) trace and gradient-norm identities, Algorithm 2, Koopman operator (`koopmanOp`) and discrete energy conservation, Cayley vs Forward/Backward Euler norm analysis (including exact singular-vector factors), Woodbury matrix inversion, Algorithm 3, multichannel $H_C = L^2(\Omega, \mathbb{R}^C)$, summability of the isotropic power-law prior, and unbiasedness and $O(1/N_\tau)$ variance scaling of the stratified-with-tail estimator.
- **Unformalized empirical boundary**: Neural network training runs, dataset benchmarks (synthetic 1D signals, MNIST SIREN Zoo, CelebA, Two-Moons NTK, Taylor–Green vortex rollouts), GPU timings, and plotting figures in `neurips_sections/experiments.tex` and `appendix/experimental-details.tex` (§§D.2–D.4) are empirical evaluations outside the scope of this formalization.
- **Formalization notes**: Four statement discrepancies in `arXiv:2605.19959v1` are documented with compiling formal counterexamples and adjusted formulations in `## Formalization Notes`.

---

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_19959/Defs.lean) | Skew-adjoint / rank-2 generators, integral kernels, HS-trace characterization, Lie ODE flow, `soHS`, `soFin`, `rankTwoReachableSet`, `variationalDiagObjective` | `math_setup.tex`, `theory1.tex`, `theory2.tex`, `existence_proof.tex` |
| [`GivensFactorization.lean`](Papers/arxiv_2605_19959/GivensFactorization.lean) | Coordinate-plane Givens decomposition of $SO(n)$ and `soFin H` | `existence_proof.tex` (Eqs. 18–19, lines 35–41) |
| [`RankTwoReachability.lean`](Papers/arxiv_2605_19959/RankTwoReachability.lean) | Bump-control stitching, Lemma 3 (`soFin_subset_rankTwoReachableSet`), continuous-subspace spacetime reachability, Haar counterexample | `existence_proof.tex` (Lemma 3) |
| [`UniversalApproximation.lean`](Papers/arxiv_2605_19959/UniversalApproximation.lean) | HS affine structure (`exp K - 1`), `not_isHilbertSchmidt_of_mem_soHS`, Lemma 4, Theorem 1, Duhamel HS bound, continuous spacetime kernel density | `theory1.tex` (Theorem 1), `existence_proof.tex` (Lemma 4) |
| [`SpectralAlignment.lean`](Papers/arxiv_2605_19959/SpectralAlignment.lean) | Compactness and spectral decomposition of positive trace-class operators, finite-prefix `soFin H` orthogonal alignment | `diagonalization-theory.tex` (§B.1) |
| [`VariationalDiagonalization.lean`](Papers/arxiv_2605_19959/VariationalDiagonalization.lean) | Infinite-dim trace bound, `sSup`, Theorem 2 (`variational_diagonalization_eigenvectors`), unitary criterion, `soFin` maximizing sequence, witness & counterexample | `theory2.tex` (Theorem 2), `diagonalization-theory.tex` (§B.1) |
| [`VariationalApplications.lean`](Papers/arxiv_2605_19959/VariationalApplications.lean) | Functional PCA (`covOp`), mean-centering decoupling, Algorithm 1 (+ line 41 counterexample), NTK (`ntkOp`), Algorithm 2, Koopman operator | `theory2.tex` (§5), `diagonalization-theory.tex` (§§B.2–B.3, Algs. 1–2) |
| [`CayleyIntegration.lean`](Papers/arxiv_2605_19959/CayleyIntegration.lean) | Cayley vs Forward/Backward Euler, Woodbury identity, Algorithm 3, multichannel $H_C$, isotropic power-law prior, stratified-with-tail estimator | `implementation.tex`, `lie-integration.tex` (Alg. 3), `experimental-details.tex` (§D.1) |
| [`NeuralApproximation.lean`](Papers/arxiv_2605_19959/NeuralApproximation.lean) | MLP rank-2 flow density (`dense_ann_rankTwoFlow_in_soHS_l2`, sigmoid Cybenko specialization), `[0, 1]` witness, continuous rank-`r` generator `lowRankSkewOp` | `theory1.tex` (Eq. 6, lines 26–28), `implementation.tex` (Eq. 13), `existence_proof.tex` (line 105) |

---

## Source-to-Lean Correspondence

| Compiled Source Item | Key Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Integral-kernel adjoint & skew-adjointness (`math_setup.tex` Eq. 1) | `integralKernel_adjoint_eq`, `isSkewAdjoint_of_antisymm_kernel`, `rankTwoSkewOp_l2_ae_eq` | — |
| HS vs trace-class (`math_setup.tex` Eq. 2) | `isHilbertSchmidt_iff_adjoint_comp_mem_traceClass`, `sq_hilbertSchmidtNorm_eq_operatorTrace` | — |
| Lie ODE & orthogonality (`math_setup.tex` Eqs. 3–4, Def. 1) | `lieOdeFlow`, `hasDerivAt_adjoint_mul_lieOdeFlow`, `soHS`, `mem_soHS_iff_exists_ode` | — |
| Rank-2 parameterization & $\mathcal{Q}_T$ (`theory1.tex` Eqs. 5–6) | `rankTwoSkewOp`, `rankTwoSkewKernel`, `rankTwoReachableSet`, `annSpacetimeContMap` | — |
| Theorem 1 (`theory1.tex`) | `dense_rankTwoReachableSet_in_soHS_hilbertSchmidt`, `dense_continuous_spacetime_rankTwoFlow_in_soHS_l2` | — |
| MLP corollary (`theory1.tex` lines 26–28; `existence_proof.tex` line 105) | `dense_ann_rankTwoFlow_in_soHS_l2`, `dense_sigmoid_ann_rankTwoFlow_in_soHS_l2`, `exists_sigmoid_ann_rankTwoFlow_witness_unitInterval` | Non-polynomial UAT & Cybenko |
| $\mathcal{SO}(\mathrm{fin})$ & Lemma 3 (`existence_proof.tex` Def. 2, lines 26–72) | `soFin`, `exists_prod_exp_rankTwoSkewOp_of_mem_soFin`, `soFin_subset_rankTwoReachableSet`, `exists_continuous_spacetime_flow_eq_of_mem_soFin_continuous_subspace` | See `## Formalization Notes` §1 |
| Lemma 4 (`existence_proof.tex` lines 75–101) | `dense_soFin_in_soHS_hilbertSchmidt`, `hilbertSchmidtNorm_mul_exp_sub_one_le`, `not_isHilbertSchmidt_of_mem_soHS` | See `## Formalization Notes` §2 |
| Theorem 2 (`theory2.tex`, Eq. 7) | `variationalDiagObjective`, `sSup_variationalDiagObjective_eq`, `variational_diagonalization_eigenvectors`, `exists_unitary_maximizer_variationalDiagObjective`, `exists_soFin_maximizing_seq_variationalDiagObjective` | See `## Formalization Notes` §3 |
| Functional PCA & Alg. 1 (`theory2.tex` Eq. 9; `diagonalization-theory.tex` Alg. 1) | `covOp`, `covOp_mem_traceClass`, `operatorTrace_covOp`, `expected_sq_dist_eq_mean_plus_centered`, `algPcaMeanLoss`, `algPcaQuadratureObj`, `algPcaQuadratureObj_le_mul` | See `## Formalization Notes` §4 |
| NTK & Alg. 2 (`diagonalization-theory.tex` §B.3, Eqs. 37–42, Alg. 2) | `ntkOp`, `ntkOp_mem_traceClass`, `operatorTrace_ntkOp`, `inner_ntkOp_eq_norm_sq_expectation`, `algNtkBatchGrad`, `algNtkObj_eq_double_sum` | — |
| Koopman operator (`theory2.tex` Eq. 10) | `koopmanOp`, `norm_koopmanOp`, `inner_koopmanOp`, `koopmanOp_eq_of_basis_eq`, `norm_iterate_of_mem_soHS` | — |
| Cayley step, rank-$r$ $K_\theta(t)$, Woodbury (`implementation.tex` Eqs. 12–14) | `cayleyStep_mem_orthogonalGroup`, `lowRankSkewOp`, `isSkewAdjoint_lowRankSkewOp`, `finrank_range_lowRankSkewOp_le`, `woodbury_one_sub_half_lowRank` | — |
| Cayley Alg. 3, Euler solvers & multichannel $H_C$ (`lie-integration.tex` Alg. 3, Eq. 43, §C.2) | `algChangeOfBasisCayleyQuadStep_quad_inner`, `forwardEuler_norm_of_singularVec`, `backwardEuler_norm_of_singularVec`, `l2_multichannel_inner_eq_sum` | — |
| Isotropic power-law prior & stratified estimator (`experimental-details.tex` Eqs. 46–47) | `powerLawWeight`, `summable_powerLawWeight`, `tsum_isotropicPowerLawPrior_eq_one`, `unbiased_stratified_tail_estimator`, `stratifiedTailEstimator_uncorrelated_mean_and_variance` | — |
