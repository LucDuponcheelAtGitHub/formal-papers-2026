# Element-based Formation Control: a Unified Perspective from Continuum Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Element-based Formation Control: a Unified Perspective from
Continuum Mechanics* (`arXiv:2604.04027v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in
`main.tex` (`arXiv:2604.04027v1`), together with compiling Lean 4
counterexamples in `Papers/arxiv_2604_04027/Errata.lean` and amended theorems proved under
standard Lean axioms.

### 1. Special-Orthogonal SVD Projection, Differentiability, and Covariance Beyond `det F > 0`

- **Source location (`arXiv:2604.04027v1`)**: `main.tex`, Section
  III-B2 (L257--263, eq. (6) `\label{eq:energy_tr}`), Section III-B (L304--311), Section IV-B
  Lemma 3 (`\label{lem:coordinate}`, L440--482), Appendix A-2 (`\label{app:proj}`, L896--916), and
  Appendix B (`\label{app:grad}`, L956--997).
- **Note**: Section III-B2 states that any square matrix $\mathbf{F}$ can be decomposed as
  $\mathbf{F} = \mathbf{U}\bm{\Sigma}\mathbf{V}^\top$ with $\mathbf{U}, \mathbf{V} \in \SO(d)$
  and positive singular values $\sigma_1, \dots, \sigma_d > 0$, identifying the $\SO(d)$
  projection with $\mathbf{R} = \mathbf{U}\mathbf{V}^\top$. It further asserts unconditionally that
  $\partial \Psi_{\mathrm{TR}} / \partial \mathbf{F} = 2(\mathbf{F} - \Proj(\mathbf{F}))$ and
  that the control law for $\Psi_{\mathrm{TR}}$ and $\Psi_{\mathrm{TRS}}$ is left-$\SO(d)$-covariant
  across all configurations (Lemma 3).
  1. Any matrix of the form $\mathbf{U}\bm{\Sigma}\mathbf{V}^\top$ with
     $\mathbf{U}, \mathbf{V} \in \SO(d)$ and $\sigma_i \ge 0$ satisfies $\det \mathbf{F} \ge 0$.
     For any orientation-reversing invertible matrix such as `errataReflMat2 = diag(1, -1)`
     (determinant `-1`), no $\SO(2)$-factor SVD exists, and in an orthogonal SVD
     $\mathbf{U}, \mathbf{V} \in \mathbf{O}(2)$ the factor $\mathbf{U}\mathbf{V}^\top$ has
     determinant `-1` and lies outside $\SO(2)$.
  2. At `errataReflMat2 = diag(1, -1)`, the $\SO(2)$ Procrustes minimizer is non-unique (both `I`
     and `-I` attain the minimum squared Frobenius distance `4`), and along the slice
     $t \mapsto \mathrm{diag}(1 + t, -1)$ one has
     $\Psi_{\mathrm{TR}}(\mathrm{diag}(1 + t, -1)) = 4 + 2t + t^2 - 2\lvert t \rvert$, so
     $\Psi_{\mathrm{TR}}$ is not differentiable at `diag(1, -1)`.
  3. At singular configurations with $\mathbf{F} = \mathbf{0}$, no $\SO(2)$-valued selector
     $\Proj(\mathbf{F})$ can be left-$\SO(2)$-covariant, so `stressTR` fails left-$\SO(2)$
     covariance at `0`, and on the connected planar formation `(twoTriFormation, twoTriRef)` at
     `p = 0`, `localAgentControl` with `stressTR` fails local-frame $\SO(2)$ covariance. Moreover,
     in dimension $d = 3$ (Section II, L151), at rank-1 singular configurations such as
     `errataDegMat3 = diag(1, 0, 0)`, `stressTRS` fails left-$\SO(3)$ covariance under
     `errataRotFlip3 = diag(1, -1, -1)` $\in \SO(3)$, and `localAgentControl` with `stressTRS`
     fails local-frame $\SO(3)$ covariance on the connected two-tetrahedron formation
     `(errataTwoTetFormation, errataTwoTetRef)`.
- **Counterexamples (`Papers/arxiv_2604_04027/Errata.lean`)**:
  - `errata_not_exists_specialOrthogonal_svd_reflMat2`
  - `errata_svd_mul_transpose_not_mem_specialOrthogonalGroup`
  - `errata_psiTR_diagonal_perturbation`
  - `errata_psiTR_reflMat2_nonunique_minimizers`
  - `errata_not_differentiableAt_psiTR_reflMat2`
  - `errata_not_exists_specialOrthogonal_covariant_proj_at_zero`
  - `errata_exists_specialOrthogonal_stressTR_zero_not_covariant`
  - `errata_localAgentControl_stressTR_not_covariant`
  - `errata_stressTRS_degMat3_not_covariant`
  - `errata_localAgentControl_stressTRS_not_covariant`
- **Formalization repair**: `projTR` is defined globally via the Kabsch--Umeyama $\SO(d)$
  Procrustes maximizer (`isLeast_psiTR` in `Defs.lean`). On the open orientation-preserving locus
  `{F | 0 < F.det}`, `Calculus.lean` proves uniqueness (`norm_sub_sq_eq_psiTR_iff_of_det_pos`),
  agreement with the polar factor and $\mathbf{F}(\mathbf{F}^\top \mathbf{F})^{-1/2}$
  (`projTR_eq_polarFactor_of_det_pos`, `projTR_eq_mul_posSemidefRpow_of_det_pos`), $C^\infty$
  smoothness (`contDiffOn_projTR_det_pos`, `contDiffOn_psiTR_det_pos`), and Envelope Theorem
  differentiation (`hasGradientAt_psiTR_of_det_pos`, `hasGradientAt_psiTRS_of_det_pos`), and
  `EquilibriaAndInvariance.lean` proves coordinate-free covariance (`localAgentControl_stressTR_eq`,
  `localAgentControl_stressTRS_eq`) under `∀ e, 0 < (deformationGrad F q p.ofLp e).det`.

### 2. Collapsed Zero-Energy Equilibrium in Lemma 1 for $\Psi_{\mathrm{TRS}}$

- **Source location (`arXiv:2604.04027v1`)**: `main.tex`, Section II
  (L180--181, eq. (2) `\label{eq:M}`) and Section IV-A, Lemma 1 (`\label{lem:Psi}`, L352--354;
  proof L378--382).
- **Note**: Equation (2) defines the similarity target manifold $\mathcal{M}_{\mathrm{TRS}}$
  with strictly positive scale factor $s \in \mathbb{R}^+$. Lemma 1 asserts unconditionally under
  Assumptions 1 and 2 that $\Psi_{\mathrm{TRS}}(\mathbf{F}_e^*) = 0$ for all $e \in \mathcal{E}$
  implies $\mathbf{p} \in \mathcal{M}_{\mathrm{TRS}}$, invoking strict positivity $s_e > 0$ at
  L380. However, for any completely collapsed configuration $\mathbf{p}_i = \mathbf{t}$ (for
  example $\mathbf{p} = \mathbf{0}$), every simplex satisfies $\mathbf{F}_e = \mathbf{0}$, whence
  $s_{\mathrm{TRS}}(\mathbf{0}) = 0$, $\Psi_{\mathrm{TRS}}(\mathbf{0}) = 0$, and
  $\inf_{\mathbf{X} \in \mathcal{Q}_{\mathrm{TRS}}} \lVert \mathbf{0} - \mathbf{X} \rVert_F^2 = 0$,
  while $\mathbf{p} \notin \mathcal{M}_{\mathrm{TRS}}$ because non-degeneracy of the reference
  simplex prevents a positive-scale similarity from mapping all vertices to a single point.
- **Counterexample (`Papers/arxiv_2604_04027/Errata.lean`)**:
  - `errata_lemma1_psiTRS_collapse_counterexample` on the non-degenerate connected planar formation
    `(twoTriFormation, twoTriRef)` at configuration `0`.
- **Formalization repair (`Papers/arxiv_2604_04027/EquilibriaAndInvariance.lean`)**:
  `mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero` proves the exact characterization for
  `2 ≤ d`: vanishing $\Psi_{\mathrm{TRS}}$ on all elements is equivalent to
  `p ∈ manifoldTRS q ∨ ∃ t, ∀ i, p.ofLp i = t`. Non-collapse (`¬ ∃ t, ∀ i, p.ofLp i = t`, or
  `∃ e, 0 < (deformationGrad F q p.ofLp e).det`) yields `p ∈ manifoldTRS q`
  (`mem_manifoldTRS_of_forall_psiTRS_eq_zero`,
  `mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_det_pos`).

### 3. Omitted Diagonal-Strain Normalization Terms in Proposition 4(1) (`\label{prop:angle}`, eq. (15))

- **Source location (`arXiv:2604.04027v1`)**: `main.tex`, Section
  IV-C, Proposition 4(1) (`\label{prop:angle}`, L611--617, eq. (15); proof L634--643).
- **Note**: Let $\mathbf{u} = \mathbf{q}_j - \mathbf{q}_i$,
  $\mathbf{v} = \mathbf{q}_k - \mathbf{q}_i$, and let
  $\mathbf{D}_e = \mathbf{C}_e - \frac{\mathrm{tr}(\mathbf{C}_e)}{d}\mathbf{I}$ be the
  deviatoric right Cauchy--Green tensor. Proposition 4(1) states
  $$\mathbf{g}_{ij}^\top \mathbf{g}_{ik} - \mathbf{g}_{ij}^{*\top} \mathbf{g}_{ik}^* \approx \frac{1}{s^2 \lVert \mathbf{u} \rVert \lVert \mathbf{v} \rVert} \mathbf{u}^\top \mathbf{D}_e \mathbf{v},$$
  mentioning the expansion $(1 + x)^{-1/2} \approx 1 - x/2$ at L639 but omitting its linear
  contribution in the denominator at L641. Expanding
  $\lVert \mathbf{u}' \rVert^{-1} \lVert \mathbf{v}' \rVert^{-1}$ around
  $\mathbf{C}_e = s^2 \mathbf{I}$ to first order gives the additional term
  $-\frac{\hat{\mathbf{u}}^\top \hat{\mathbf{v}}}{2s^2}(\hat{\mathbf{u}}^\top \mathbf{D}_e \hat{\mathbf{u}} + \hat{\mathbf{v}}^\top \mathbf{D}_e \hat{\mathbf{v}})$,
  where $\hat{\mathbf{u}} = \mathbf{u}/\lVert \mathbf{u} \rVert$ and
  $\hat{\mathbf{v}} = \mathbf{v}/\lVert \mathbf{v} \rVert$. Whenever
  $\langle \mathbf{u}, \mathbf{v} \rangle \neq 0$, this omitted term is of the same first order
  $O(\lVert \mathbf{D}_e \rVert)$. For instance, on the affinely independent planar triangle
  `errataAngleTriRef` (`(0, 0)`, `(1, 0)`, `(1, 1)`) with `u = (1, 0)`, `v = (1, 1)` and
  $\mathbf{F}(\varepsilon) = \mathrm{diag}(1 + \varepsilon, 1 - \varepsilon)$, the exact cosine
  error has derivative $1 / \sqrt{2}$ at $\varepsilon = 0$, whereas eq. (15) gives derivative
  $\sqrt{2}$, so the discrepancy is not $o(\lVert \mathbf{D}_e \rVert)$.
- **Counterexamples (`Papers/arxiv_2604_04027/Errata.lean`)**:
  - `errata_affineIndependent_angleTriRef`
  - `errata_rightCauchyGreen_shearMat_decomp`
  - `errata_hasDerivAt_exactCosErr_zero`
  - `errata_hasDerivAt_paperCosApprox_zero`
  - `errata_one_div_sqrt_two_ne_sqrt_two`
  - `errata_prop4_angle_cosine_not_isLittleO`
- **Formalization repair (`Papers/arxiv_2604_04027/RigidityAndConnections.lean`)**:
  `angleErrorFirstOrder` includes the exact first-order normalization terms,
  `isLittleO_angleCos_sub_angleErrorFirstOrder` and `isLittleO_angleCos_rightCauchyGreen` prove the
  exact $o(\lVert \mathbf{F}_e - s\mathbf{R} \rVert)$ Taylor expansion, and
  `angleErrorFirstOrder_of_inner_eq_zero` verifies that eq. (15) is recovered verbatim whenever
  $\langle \mathbf{u}, \mathbf{v} \rangle = 0$.

### 4. Unbounded Scale Divergence in $\Psi_{\mathrm{TRS}}(\mathbf{F}_e) \to 0 \implies \mathbf{D}_e \to \mathbf{0}$

- **Source location (`arXiv:2604.04027v1`)**: `main.tex`, Section
  IV-C (L608--609).
- **Note**: Section IV-C asserts unconditionally that
  $\Psi_{\mathrm{TRS}}(\mathbf{F}_e) \to 0$ implies $\mathbf{D}_e \to \mathbf{0}$, where
  $\mathbf{D}_e = \mathbf{C}_e - \frac{\mathrm{tr}(\mathbf{C}_e)}{d}\mathbf{I}$ is the
  deviatoric right Cauchy--Green tensor. Because $\Psi_{\mathrm{TRS}}$ scales quadratically with
  $\mathbf{F}_e$ whereas $\mathbf{D}_e$ scales quadratically with both scale and anisotropy, a
  sequence of deformation gradients with diverging scale and vanishing anisotropy can satisfy
  $\Psi_{\mathrm{TRS}}(\mathbf{F}_k) \to 0$ while $\mathbf{D}_k$ diverges. Explicitly, for
  $d = 2$ and $\mathbf{M}_k = \mathrm{diag}(k + 1,\, k + 1 + (k + 1)^{-1/2})$ ($k \in \mathbb{N}$),
  every $\mathbf{M}_k$ satisfies $\det \mathbf{M}_k > 0$, $\Proj_{\mathrm{TR}}(\mathbf{M}_k) = \mathbf{I}$,
  and $\Psi_{\mathrm{TRS}}(\mathbf{M}_k) = \frac{1}{2(k + 1)} \to 0$, whereas
  $(\mathbf{D}_k)_{0,0} = -\sqrt{k + 1} - \frac{1}{2(k + 1)} \le -1$, so $\mathbf{D}_k \not\to \mathbf{0}$.
  Applying $\mathbf{M}_k$ linearly to `twoTriRef` gives the same divergence on every simplex of
  `(twoTriFormation, twoTriRef)`.
- **Counterexamples (`Papers/arxiv_2604_04027/Errata.lean`)**:
  - `errata_psiTRS_unboundedMat_tendsto_zero`
  - `errata_deviatoricCauchyGreen_unboundedMat_not_tendsto_zero`
  - `errata_psiTRS_tendsto_zero_deviatoricCauchyGreen_not_tendsto`
- **Formalization repair (`Papers/arxiv_2604_04027/RigidityAndConnections.lean`)**:
  `deviatoricCauchyGreen_eq_zero_of_psiTRS_eq_zero` proves the exact implication at $\Psi_{\mathrm{TRS}} = 0$,
  `norm_deviatoricCauchyGreen_le_of_psiTRS` establishes the quantitative bound
  $\lVert \mathbf{D}_e \rVert_F \le (2\lVert \mathbf{F}_e \rVert_F + \sqrt{\Psi_{\mathrm{TRS}}(\mathbf{F}_e)})\sqrt{\Psi_{\mathrm{TRS}}(\mathbf{F}_e)}$,
  and `tendsto_deviatoricCauchyGreen_zero_of_tendsto_psiTRS_zero` proves
  $\mathbf{D}_e \to \mathbf{0}$ under an eventual norm bound $\lVert \mathbf{F}_e \rVert_F \le B$.

## Source & Attribution

- **Title**: *Element-based Formation Control: a Unified Perspective from Continuum Mechanics*
- **Author(s)**: Kun Cao, Lihua Xie
- **Copyright**: Copyright © 2026 Kun Cao, Lihua Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04027 (`arXiv:2604.04027v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All formalizable mathematical definitions, constructions, lemmas, propositions, theorems, and
appendix derivations from the compiled source `main.tex`
(`arXiv:2604.04027v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2604_04027`:

- **Dimension generality**: While the paper focuses on dimensions $d = 2$ and $d = 3$, the Lean
  formalization holds in arbitrary dimension $d \ge 1$ for translation and rotation invariance and
  arbitrary dimension $d \ge 2$ for scaling, similarity, bearing, angle, and ratio-of-distance
  results (where hyperplanes of shared $(d - 1)$-faces have positive dimension $d - 1 \ge 1$).
- **Simulation experiments**: Section V (`Simulation Results`, numerical 2D/3D heart-formation
  experiments and CoV heatmaps) consists of empirical simulation figures and sits outside theorem
  formalization.
- **Statement discrepancies**: Four mathematical statement discrepancies in `arXiv:2604.04027v1`
  are amended in the corresponding theorems and witnessed by concrete counterexamples in
  `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2604_04027/Errata.lean).

## Module Map

| File | Contents |
|:--- |:--- |
| [`../arxiv-2604.04027.lean`](Papers/arxiv_2604_04027/) | Root module re-exporting the formalization |
| [`Defs.lean`](Papers/arxiv_2604_04027/Defs.lean) | `SimplicialFormation`, `commGraph`, `dualGraph`, `shapeMatrix`, `deformationGrad`, target manifolds (`manifoldT`, `manifoldTR`, `manifoldTS`, `manifoldTRS`), projections, distortion energies (`psiT`, `psiTR`, `psiTS`, `psiTRS`, `psiDE`), stress tensors, and `controlField` |
| [`EquilibriaAndInvariance.lean`](Papers/arxiv_2604_04027/EquilibriaAndInvariance.lean) | Lemma 1 zero-energy manifold characterizations, Lemma 2 centroid invariance (`formationCentroid`), and Lemma 3 coordinate-free local body-frame implementation (`localAgentControl`) |
| [`LaplacianAndSDP.lean`](Papers/arxiv_2604_04027/LaplacianAndSDP.lean) | Proposition 5 equivalence of Dirichlet energy to `globalLaplacian` and stress-matrix quadratic forms, single-point collapse, harmonic affine boundary interpolation, and convex SDP signed-weight feasibility (`IsSDPFeasible`) with a concrete 2D signed-weight witness |
| [`Calculus.lean`](Papers/arxiv_2604_04027/Calculus.lean) | Appendix A polar / fractional-power formulas on `{F \| 0 < F.det}`, $C^\infty$ smoothness, Appendix B Envelope Theorem stress and energy gradients, and Appendices D & E second-order Taylor expansions at `F = 1` |
| [`RigidityAndConnections.lean`](Papers/arxiv_2604_04027/RigidityAndConnections.lean) | Lemma 4 connectivity and infinitesimal distance/bearing/angle/RoD rigidity of `commGraph`, and Propositions 1--4 connecting `psiT`, `psiTR`, `psiTS`, and `psiTRS` to displacement, distance, bearing, angle, and RoD errors |
| [`GlobalConvergence.lean`](Papers/arxiv_2604_04027/GlobalConvergence.lean) | Theorem 1 Parts (1) & (3) (Appendix C): global Lipschitz flows and global exponential convergence to `manifoldT` and `manifoldTS`, plus the concrete two-triangle witness `twoTri_global_convergence_nonvacuous` |
| [`LocalConvergence.lean`](Papers/arxiv_2604_04027/LocalConvergence.lean) | Theorem 1 Parts (2) & (4) (Appendix C): transverse Hessian coercivity, nearest-point Cayley decomposition, local Polyak--Łojasiewicz bounds, and local exponential convergence to `manifoldTR` and `manifoldTRS`, plus `twoTri_local_convergence_nonvacuous` |
| [`Errata.lean`](Papers/arxiv_2604_04027/Errata.lean) | Concrete counterexamples witnessing the four source discrepancies in `## Formalization Notes` |
