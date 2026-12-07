# Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems with Uncertain Forward Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Toluwani Okunola, Mirjeta Pasha, Misha E. Kilmer, James G. Nagy, and Eric de Sturler
* **Source**: `arXiv:2605.06336v1` (`arxiv.tex`)
* **Umbrella module**: `Papers.arxiv_2605_06336` (`namespace Papers.arxiv_2605_06336`)

## Formalization Notes

In addition to the two mathematical statement adjustments detailed below, several standard standing
invariants used implicitly in the paper are stated explicitly in theorem signatures:

* **Majorant weight square bound in Lemma A.1 (`Majorization.lean`)**: In the proof of Lemma A.1,
  the bound $(( \boldsymbol{\Psi}\mathbf{u}^{(k)} )_j^2 + \varepsilon^2)^{-1/2} \le \varepsilon^{-1}$
  applies to each diagonal entry of $(\mathbf{P}_\varepsilon^{(k)})^2$ rather than
  $\mathbf{P}_\varepsilon^{(k)}$ itself; the resulting spectral-norm bound
  $C_{\mathbf{H}}^2 + (\lambda / \varepsilon) C_{\boldsymbol{\Psi}}^2$ is unaffected.
* **Subspace containment and nonzero gradient in Lemma A.2 (`Majorization.lean`, `Convergence.lean`)**:
  Comparing the subspace minimizer $\mathbf{u}^{(k+1)}$ over
  $S_k = \mathrm{range}[\mathbf{V}^{(k)}, \mathbf{r}^{(k)}]$ against the Cauchy line-search point
  $\mathbf{u}^{(k)} - \alpha^* \mathbf{r}^{(k)}$ uses $\mathbf{u}^{(k)} \in S_k$ (maintained
  algorithmically by `Compress`, proved in `compressStep_mem_colSubspace`). Moreover, forming the
  exact line-search step size $\alpha^*$ requires $\mathbf{r}^{(k)} \ne \mathbf{0}$, under which
  $(\mathbf{r}^{(k)})^\top \mathbf{Q}^{(k)} \mathbf{r}^{(k)} > 0$ holds unconditionally for
  $\lambda \ge 0$ (`inner_linearObjectiveGrad_majorantHessian_pos_of_ne_zero`).
* **Trial-segment ball radius in Lemma A.6 and Theorem 4.1 (`ParameterStep.lean`, `Convergence.lean`)**:
  Because Armijo backtracking tests trial points $\mathbf{p}^{(k)} + \bar{\alpha}\beta^j \mathbf{d}^{(k)}$
  that may step outside $\overline{B}(0, R_p)$ by at most
  $\delta_{\max} = \bar{\alpha}\gamma_{\min}^{-1} G_{\max}$, `uniformAlphaMin_pos_and_le_armijoStepParam`
  automatically transfers Assumption A.2 to the widened ball $\overline{B}(0, R_p + \delta_{\max})$
  via `hasBoundedOnBall_add_radius` without requiring any extra assumption from the caller.
* **Invertibility of $\mathbf{M}_\lambda(\mathbf{p})$ in Section 4.2 (`VarPro.lean`)**: Closed-form
  inversion of $\mathbf{M}_\lambda(\mathbf{p}) = \mathbf{H}(\mathbf{p})^\top \mathbf{H}(\mathbf{p}) +
  \lambda \hat{\boldsymbol{\Psi}}^\top \hat{\boldsymbol{\Psi}}$ uses positive definiteness of
  $\mathbf{M}_\lambda(\mathbf{p})$, proved for $\lambda > 0$ and $\varepsilon \ne 0$ under the
  standard Tikhonov trivial-joint-kernel condition
  $\ker(\mathbf{H}(\mathbf{p})) \cap \ker(\boldsymbol{\Psi}) = \{\mathbf{0}\}$ in
  `varProNormalMat_majorant_posDef`.
* **Reverse optical-flow matrix orientation in Section 7.2.2 (`DynamicOperators.lean`)**: To stack
  $\bar{\mathbf{M}}(\mathbf{s}^{(k)}) \in \mathbb{R}^{(n_t - 1)n_s \times n_t n_s}$ vertically above
  $\bar{\mathbf{M}}'(\mathbf{s}'^{(k)})^\top$ in the combined optical-flow regularizer of Section 7.2.2,
  the reverse-flow matrix is represented as a column-bidiagonal matrix `motionReverseColMatrix` of shape
  $n_t n_s \times (n_t - 1)n_s$ so its transpose has matching column dimension $n_t n_s$.

The notes below record two mathematical statement discrepancies encountered while formalizing
`arxiv.tex` (`arXiv:2605.06336v1`, Toluwani Okunola, Mirjeta Pasha, Misha E. Kilmer, James G. Nagy,
and Eric de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems with
Uncertain Forward Operators*), together with Lean counterexamples and amended theorems.

---

### 1. Section 3.1: Unsmoothed vs. $\varepsilon$-Smoothed Objective in Quadratic Majorant Tangency

* **Source location (`arXiv:2605.06336`)**: Section 3.1, quadratic majorant definition and
  properties (i)–(iii), lines 242–266 of `arxiv.tex`.
* **Description**: Section 3.1 introduces the diagonal reweighting matrix
  $\mathbf{P}_\varepsilon^{(k)} = \mathrm{diag}(((\boldsymbol{\Psi}\mathbf{u}^{(k)})_j^2 +
  \varepsilon^2)^{-1/4})$ and states that the quadratic model
  $$\mathcal{Q}(\mathbf{u} \mid \mathbf{u}^{(k)}) = \frac{1}{2}\|\mathbf{H}\mathbf{u} - \mathbf{b}\|_2^2 + \frac{\lambda}{2}\|\mathbf{P}_\varepsilon^{(k)}\boldsymbol{\Psi}\mathbf{u}\|_2^2 + c$$
  satisfies simultaneously (i) tangency $\mathcal{Q}(\mathbf{u}^{(k)} \mid \mathbf{u}^{(k)}) =
  \mathcal{J}(\mathbf{u}^{(k)})$, (ii) gradient matching $\nabla_{\mathbf{u}}\mathcal{Q} =
  \nabla_{\mathbf{u}}\mathcal{J}$, and (iii) global majorization
  $\mathcal{J}(\mathbf{u}) \le \mathcal{Q}(\mathbf{u} \mid \mathbf{u}^{(k)})$ for all $\mathbf{u}$,
  where $\mathcal{J}(\mathbf{u}) = \frac{1}{2}\|\mathbf{H}\mathbf{u} - \mathbf{b}\|_2^2 +
  \lambda\|\boldsymbol{\Psi}\mathbf{u}\|_1$ denotes the unsmoothed $\ell_1$ objective from Section 1.
  At $\mathbf{u}^{(k)} = \mathbf{0}$ with $\varepsilon > 0$ and $\lambda > 0$, the smooth quadratic
  $\mathcal{Q}(\cdot \mid \mathbf{0})$ has zero slope at the origin whereas
  $\lambda\|\boldsymbol{\Psi}\mathbf{u}\|_1$ has a nonsmooth corner of slope $\lambda > 0$, so no
  additive constant $c \in \mathbb{R}$ can satisfy both tangency (i) and global majorization (iii)
  for the unsmoothed objective $\mathcal{J}$. As written explicitly later in the paper (Section 4,
  Appendix A.1, and Algorithm S1 in Appendix B.1), properties (i)–(iii) hold for the
  $\varepsilon$-smoothed objective
  $\mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}) = \frac{1}{2}\|\mathbf{H}\mathbf{u} - \mathbf{b}\|_2^2 +
  \lambda \sum_{j=1}^d \sqrt{(\boldsymbol{\Psi}\mathbf{u})_j^2 + \varepsilon^2}$.
* **Counterexample in Lean**: `Papers.arxiv_2605_06336.not_exists_const_tangency_and_majorant_unsmoothed`
  (`Papers/arxiv_2605_06336/Majorization.lean`) proves that for $m = n = d = 1$, $\mathbf{H} = [1]$,
  $\boldsymbol{\Psi} = [1]$, $\mathbf{b} = \mathbf{0}$, $\lambda = 1$, $\varepsilon = 1$, and
  $\mathbf{u}^{(k)} = \mathbf{0}$, there exists no $c \in \mathbb{R}$ satisfying both tangency at
  $\mathbf{u}^{(k)}$ and majorization of $\mathcal{J}$ at $u = 1/2$.
* **Amended statements in Lean**:
  * Properties (i), (ii), and (iii) for the $\varepsilon$-smoothed objective
    `Papers.arxiv_2605_06336.linearObjective`: `Papers.arxiv_2605_06336.quadraticMajorant_self`,
    `Papers.arxiv_2605_06336.gradient_quadraticMajorant_self`, and
    `Papers.arxiv_2605_06336.linearObjective_le_quadraticMajorant` (`Majorization.lean`).
  * Global upper bound (iii) alone for the unsmoothed objective `Papers.arxiv_2605_06336.unsmoothedLinearObjective`
    using the smoothed majorant constant `majorantConst`:
    `Papers.arxiv_2605_06336.unsmoothedLinearObjective_le_quadraticMajorant` (`Majorization.lean`).

---

### 2. Appendix A, Lemma A.3: Lipschitz Constant and Ball Domain of $\nabla_{\mathbf{p}} \mathcal{J}_{\mathrm{data}}$

* **Source location (`arXiv:2605.06336`)**: Appendix A.3, Lemma A.3, lines 1864–1908 of `arxiv.tex`.
* **Description**: Under Assumptions A.1 and A.2, Lemma A.3 states that for any fixed
  $\|\mathbf{u}\|_2 \le R_u$ and all $\mathbf{p}_1, \mathbf{p}_2 \in \mathbb{R}^{n_p}$,
  $$\|\nabla_{\mathbf{p}}\mathcal{J}_{\mathrm{data}}(\mathbf{u}, \mathbf{p}_1) - \nabla_{\mathbf{p}}\mathcal{J}_{\mathrm{data}}(\mathbf{u}, \mathbf{p}_2)\|_2 \le L_{\mathbf{p}}\|\mathbf{p}_1 - \mathbf{p}_2\|_2$$
  with
  $$L_{\mathbf{p}} = C_H R_u^2 + C_{HH} R_u (C_{\mathbf{H}} R_u + C_{\mathbf{b}}).$$
  Three adjustments are needed in the proof (lines 1882–1906):
  1. **Squared first-derivative constant $C_H^2$**: In Term 2 (lines 1898–1903),
     $\|\mathbf{d}_i(\mathbf{p}_2)\|_2 = \|(\partial_{p_i}\mathbf{H}(\mathbf{p}_2))\mathbf{u}\|_2 \le C_H R_u$
     multiplies $\|\mathbf{r}(\mathbf{p}_1) - \mathbf{r}(\mathbf{p}_2)\|_2 \le \sqrt{n_p}\, C_H R_u \|\mathbf{p}_1 - \mathbf{p}_2\|_2$,
     producing $C_H^2 R_u^2$ rather than $C_H R_u^2$ (whenever $C_H > 1$, $C_H < C_H^2$).
  2. **Parameter dimension factor $n_p$**: Assumption A.1 bounds each coordinate partial derivative
     $\|\partial_{p_i}\mathbf{H}(\mathbf{p})\|_2 \le C_H$ and
     $\|\partial_{p_i p_j}^2 \mathbf{H}(\mathbf{p})\|_2 \le C_{HH}$ for $i, j \in \{1, \ldots, n_p\}$.
     Applying the mean value theorem along $\mathbf{p}_1 - \mathbf{p}_2 \in \mathbb{R}^{n_p}$ incurs
     a factor $\sqrt{n_p}$, and assembling the $n_p$ gradient components in the Euclidean norm incurs
     a second factor $\sqrt{n_p}$, yielding an overall factor of $n_p$.
  3. **Restriction to closed balls**: Assumption A.2 bounds $\|\mathbf{H}(\mathbf{p})\|_2 \le C_{\mathbf{H}}$
     only on $\|\mathbf{p}\|_2 \le R_p$, whereas $\|\mathbf{H}(\mathbf{p})\|_2$ can grow linearly at
     infinity under Assumption A.1 alone (e.g., $\mathbf{H}(p) = [p + \sin p]$), making
     $\nabla_{\mathbf{p}}\mathcal{J}_{\mathrm{data}}$ non-Lipschitz on $\mathbb{R}^{n_p}$ globally
     while remaining Lipschitz on every bounded ball $\overline{B}(\mathbf{0}, R)$.
* **Counterexamples in Lean** (`Papers/arxiv_2605_06336/ParameterStep.lean`, each satisfying
  Assumptions A.1 and A.2 with positive constants):
  1. `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_unsquared_CH` ($m = n = n_p = 1$,
     $\mathbf{H}(p) = [200\sin(p_0 / 100)]$, $C_H = 2$ on $\overline{B}(0, 1)$).
  2. `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_missing_dim` ($m = n = 1$, $n_p = 2$,
     $C_H = 1$, $\mathbf{H}(\mathbf{p}) = [100\sin((p_0 + p_1)/100)]$ on $\overline{B}(\mathbf{0}, 1)$,
     violating even the $C_H^2$-corrected formula when $n_p$ is omitted).
  3. `Papers.arxiv_2605_06336.exists_counterexample_lipschitzGrad_global` ($m = n = n_p = 1$,
     $\mathbf{H}(p) = [p_0 + \sin p_0]$, violating global Lipschitz continuity for every
     $L \in \mathbb{R}$).
* **Amended statements in Lean**:
  * `Papers.arxiv_2605_06336.norm_paramMisfitGrad_sub_le_on_closedBall` (`ParameterStep.lean`) proves that on
    $\overline{B}(\mathbf{0}, R_p)$, $\nabla_{\mathbf{p}}\mathcal{J}_{\mathrm{data}}(\mathbf{u}, \cdot)$
    is Lipschitz with constant
    $$L_{\mathbf{p}} = n_p \left(C_H^2 R_u^2 + C_{HH} R_u (C_{\mathbf{H}} R_u + C_{\mathbf{b}})\right).$$
  * `Papers.arxiv_2605_06336.hasBoundedOnBall_add_radius` (`ParameterStep.lean`) extends Assumption A.2 from
    $\overline{B}(\mathbf{0}, R_p)$ to any widened trial ball $\overline{B}(\mathbf{0}, R_p + \delta)$
    with operator bound $C_{\mathbf{H}} + \sqrt{n_p}\, C_H \delta$, preserving the unconditional
    step-size lower bound and global stationary convergence in Theorem 4.1 (`Convergence.lean`).

## Source & Attribution

- **Title**: *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems with Uncertain Forward Operators*
- **Author(s)**: Toluwani Okunola, Mirjeta Pasha, Misha E. Kilmer, James G. Nagy, Eric de Sturler
- **Copyright**: Copyright © 2026 Toluwani Okunola, Mirjeta Pasha, Misha E. Kilmer, James G. Nagy, Eric de Sturler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06336 (`arXiv:2605.06336v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem and definition in `Papers/arxiv_2605_06336/` is verified in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero
imported megatheorems, and zero open-conjecture hypotheses.

All deductive mathematical content of the compiled paper `arXiv:2605.06336` is formalized on
canonical finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin n)`) and real matrix algebras
(`Matrix (Fin m) (Fin n) ℝ` equipped with the spectral `ℓ²` operator norm, Kronecker products,
thin QR factorizations, Moore–Penrose pseudoinverses, and truncated singular value decompositions).
Simulated numerical experiments on synthetic CT and PAT phantoms (Sections 6.2–6.3, 7.5–7.6, and
Appendix B) report empirical reconstruction metrics and are outside deductive theorem scope; the
coarse grid-search parameter initialization rule from Section 6.1 is formalized in
`Streaming.lean`.

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1, 3.1; Appendix A.1 (Lemma A.1) | `Majorization.lean` | Smoothed $\ell_1$ penalty $\phi_\varepsilon(t) = \sqrt{t^2 + \varepsilon^2}$, reweighting matrix $\mathbf{P}_\varepsilon^{(k)}$, quadratic majorant $\mathcal{Q}(\mathbf{u} \mid \mathbf{u}^{(k)})$, tangency, gradient matching, global majorization (`linearObjective_le_quadraticMajorant`), normal-equation characterization, majorant Hessian spectral bound (`l2_opNorm_majorantHessian_le`), Cauchy line-search decrease (`quadraticMajorant_exactLineSearch_le`). |
| Section 4.1 (UPDATE-PARAM); Appendix A.1–A.3 (Assumptions A.1–A.3, Lemmas A.3–A.6) | `ParameterStep.lean` | Nonlinear data misfit, Fréchet gradient `hasGradientAt_dataMisfit`, parameter Jacobian $\mathbf{J}_{\mathbf{u}}(\mathbf{p})$, damped Gauss–Newton matrix $\mathbf{J}_{\mathbf{p}}$ and Loewner bounds, closed-ball Lipschitz gradient bound (`norm_paramMisfitGrad_sub_le_on_closedBall`) and ball-widening (`hasBoundedOnBall_add_radius`), Gauss–Newton descent and norm bounds, constructive Armijo backtracking (`armijoStepParam_spec`, `armijoStepParam_ge_alphaMin`). |
| Sections 2.1–2.2, 7.1, 7.2.1, 7.2.2 | `DynamicOperators.lean` | Space–time frame slicing and stacking, block-diagonal dynamic forward operators (`dynForwardOp`, `dynForwardOpVar`) and Kronecker reduction, $C^2$ smoothness and blockwise Fréchet derivatives, spatial/temporal finite-difference and ANISO-TV operators (`anisoTVOp`, `spaceTimeRegOp`), optical-flow constraint matrix $\boldsymbol{\Upsilon}(\mathbf{u})$, velocity objective (`ofVelocityObj`), forward/reverse motion bidiagonal operators (`combinedMotionOp`, `ofRegularizerOp`). |
| Sections 3.2–3.3; Appendix B.1 (MM-GKS, Enlarge, Compress) | `KrylovRecycling.lean` | Golub–Kahan orthonormal basis initialization (using canonical `Matrix.IsOrthonormalCols`), thin-QR reduced stacked least-squares equivalence (`quadraticMajorant_subspace_eq_reducedStacked`, `isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol`), residual re-orthogonalization and basis expansion (`expandBasisWithResidual`), truncated-SVD compression and Eckart–Young–Mirsky error bound (`l2_opNorm_reducedStacked_sub_truncatedSVD`), single-step subspace MM optimality (`isMmGksSubspaceStep_enlargeStepIterate`, `mmgks_monotone_antitone`). |
| Sections 3.2–3.4; Appendix B.1 (Enlarge, RMM-GKS, s-RMM-GKS) | `RecyclingAlgorithms.lean` | Concrete $s$-step `enlargeRun` recursion producing `IsEnlargeTrajectory` (`isEnlargeTrajectory_enlargeRun`), concrete outer cycle `rmmgksCycle` and `rmmgksRunSeq`/`rmmgksRun` (`rmmgks_monotone`), concrete block-streaming `rmmgksCompressedOut` and `sRmmgksRun`/`sRmmgksBlockCycle` (`sRmmgks_block_monotone`), and concrete `Fin 3` trajectory witnesses (`finThreeEnlargeAndRmmgks_witness`). |
| Section 4.4 (Theorem 4.1); Appendix A.3–A.5 (Lemmas A.2, A.7, Theorem A.8) | `Convergence.lean` | Joint smoothed objective $\mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}, \mathbf{p})$, subspace MM image descent (`jointObjective_u_descent_of_isMinOn`), Armijo parameter descent (`jointObjective_p_descent_of_armijo`), uniform step-size lower bound (`uniformAlphaMin_pos_and_le_armijoStepParam`), gradient square-summability and convergence to zero (`nlRmmGks_tendsto_grad_zero`), stationary cluster points (`nlRmmGks_stationary_of_mapClusterPt`, `nlRmmGks_exists_stationary_clusterPt`), and multi-inner-iteration convergence (`nlRmmGks_multiInner_tendsto_grad_zero`). |
| Section 4.2 (VarPro); Appendix B.2 (UPDATE-VARPRO) | `VarPro.lean` | Majorized VarPro normal matrix $\mathbf{M}_\lambda(\mathbf{p})$ and joint-kernel positive definiteness (`varProNormalMat_majorant_posDef`), closed-form solution $\mathbf{u}_\lambda(\mathbf{p})$, implicit Fréchet differentiability (`hasFDerivAt_varProSol`) and sensitivity equation (`sensitivity_eq`), envelope gradient cancellation (`hasGradientAt_varProObj`), VarPro Gauss–Newton matrix and RHS equivalence (`varProGaussNewtonRHS_eq_paramMisfitGrad`), subspace VarPro updates (`subspaceVarPro_armijo_descent`). |
| Sections 2.4, 4.3, 5, 6.1 | `Streaming.lean` | Two-solve high-regularization basis carry-over and objective decomposition (`nlRmmGksTwoSolves_colRange`, `nlRmmGksTwoSolves_objective_diff_eq`), fixed-parameter reduction to concrete `rmmgksRun` (`nlRmmGksTwoSolves_fixedParam_rmmgks`), block-stacked streaming forward operators (`streamingForwardOp`, `dataMisfit_streaming_eq_sum`, `paramMisfitGrad_streaming_eq_sum`), multi-pass `s-NL-RMM-GKS` (`sNlRmmGks_basis_mem`, `sNlRmmGks_block_descent`, `sNlRmmGks_fixedParam_sRmmgks`), subspace dimension bound (`sNlRmmGks_subspace_dim_le`), finite-grid search (`exists_finset_argmin_reducedMisfit`). |
| Sections 7.2.2, 7.3 (Dynamic NL-RMM-GKS) | `DynamicConvergence.lean` | Isometric space–time flattening (`flattenDynForwardOp`, `flattenAnisoTVOp`, `flattenOfRegularizerOp`), dimension-free per-frame regularity transfer (`hasBoundedSecondDeriv_flattenDynForwardOp`, `hasBoundedOnBall_flattenDynForwardOp`), `SOLVE-OF` velocity subproblem minimizer existence (`exists_isMinOn_ofVelocityObj_two_two`), plug-in dynamic NL-RMM-GKS schedule and per-step descent (`dynPlugInReg_step_descent`), global stationary convergence for dynamic ANISO-TV (`dynAnisoTV_tendsto_grad_zero`, `dynAnisoTV_exists_stationary_clusterPt`), and constructive fixed-$\mathbf{p}$ reductions (`dynFixedParam_anisoTV_rmmgks`, `dynFixedParam_of_step_descent`, `dynStreaming_fixedParam_anisoTV_sRmmgks`). |
