# First-Order Geometry, Spectral Compression, and Structural Compatibility under Bounded Computation (`arXiv:2603.08494`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Changkai Li, *First-Order Geometry, Spectral Compression, and Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`).

## Formalization Notes

Formalization notes for Changkai Li, *First-Order Geometry, Spectral Compression, and Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`, source file `main.tex`).

### 1. Operator-Norm Error of the Rank-`k` Rule Kernel in Theorem 2

- **Source location**: `main.tex`, Section 5.3 (Theorem 2, "Low-Rank Approximation of First-Order Direction", lines 464–469) and Section 5.4 (lines 513–516).
- **Source statement**: With positive eigenvalues of $H_C(\theta)$ ordered descending as $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_r > 0$ (line 408) and the rank-$k$ rule kernel ($k < r$) defined by truncating the pseudoinverse series to the first $k$ terms
  $$H_{C,k}^\dagger(\theta) := \sum_{i=1}^k \frac{1}{\lambda_i} u_i \otimes u_i^T$$
  (lines 424–431), Theorem 2 states:
  $$\|H_C^\dagger(\theta) - H_{C,k}^\dagger(\theta)\|_{\mathrm{op}} = \frac{1}{\lambda_{k+1}}.$$
- **Note**: Because $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_r > 0$, their reciprocals are ordered ascending:
  $$0 < \frac{1}{\lambda_1} \le \frac{1}{\lambda_2} \le \dots \le \frac{1}{\lambda_r}.$$
  Consequently, the residual operator $H_C^\dagger(\theta) - H_{C,k}^\dagger(\theta) = \sum_{i=k+1}^r \frac{1}{\lambda_i} u_i \otimes u_i^T$ has largest singular value $\frac{1}{\lambda_r}$ rather than $\frac{1}{\lambda_{k+1}}$, so
  $$\|H_C^\dagger(\theta) - H_{C,k}^\dagger(\theta)\|_{\mathrm{op}} = \frac{1}{\lambda_r}$$
  whenever $k < r$, which differs from $\frac{1}{\lambda_{k+1}}$ whenever $\lambda_r < \lambda_{k+1}$. Conversely, if one truncates $H_C^\dagger(\theta)$ to its $k$ dominant modes $\sum_{i=r-k+1}^r \frac{1}{\lambda_i} u_i \otimes u_i^T$ (the $k$ largest singular values of $H_C^\dagger(\theta)$), the operator-norm error equals $\frac{1}{\lambda_{r-k}}$.
- **Formalization & counterexample**:
  - Repaired sharp operator-norm identity for $H_{C,k}^\dagger$: `Papers.arxiv_2603_08494.IsCompGeometryOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel` and `Papers.arxiv_2603_08494.ruleKernelApproximation` (`Papers/arxiv_2603_08494/RuleKernel.lean`).
  - Dominant-mode truncation operator-norm identity: `Papers.arxiv_2603_08494.IsCompGeometryOp.opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel` and `Papers.arxiv_2603_08494.dominantRuleKernelApproximation` (`Papers/arxiv_2603_08494/RuleKernel.lean`).
  - Compiling counterexamples on `EuclideanSpace ℝ (Fin 3)` with $\lambda = (4, 2, 1)$ and $k = 1$: `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample` and `Papers.arxiv_2603_08494.theorem2_opNorm_counterexample_canonical` (`Papers/arxiv_2603_08494/ErrataCounterexamples.lean`), proving `‖H† - H_{C,1}†‖ = 1 = λ₃⁻¹ ≠ 1/2 = λ₂⁻¹`.

### 2. Formalization Notes on Principle 3 (Section 6)

- **Source location**: `main.tex`, Section 6.1–6.5 (lines 521–624).
- **Note**: Under assumptions `(C1)`–`(C3)` and `(D3)`, each $L_\gamma(\mathcal{K}_i)$ ($\gamma \ge 0$) is a nonempty closed convex cone in $\mathcal{V}_\theta$, which automatically contains the origin $0 \in \mathcal{V}_\theta$. Thus $0 \in \mathcal{K}_{\mathrm{int}}(\gamma)$ for every $\gamma \ge 0$, making $\gamma^* = \inf \{\gamma \ge 0 : \mathcal{K}_{\mathrm{int}}(\gamma) \ne \emptyset\} = 0$ identically (`Papers.arxiv_2603_08494.compatibilityThreshold_eq_zero_of_isCouplingFamily`). Principle 3 (`Papers.arxiv_2603_08494.structuralCompatibilityThreshold`) holds verbatim as stated, and `Papers/arxiv_2603_08494/CompatibilityThreshold.lean` additionally formalizes the nontrivial unit-sphere threshold $\gamma^*_{\mathbb{S}} = \inf \{\gamma \ge 0 : \mathcal{K}_{\mathrm{int}}(\gamma) \cap \mathbb{S} \ne \emptyset\}$ (`Papers.arxiv_2603_08494.sphereStructuralCompatibilityThreshold`), characterizing the minimal coupling parameter required for a nonzero common admissible tangent direction.

## Source & Attribution

- **Title**: *First-Order Geometry, Spectral Compression, and Structural Compatibility under Bounded Computation*
- **Author(s)**: Changkai Li
- **Copyright**: Copyright © 2026 Changkai Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08494 (`arXiv:2603.08494v1`, submitted 2026-03-09, updated 2026-03-10; manuscript dated February 24, 2026); arXiv math.OC, cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all definitions, structural assumptions `(A1)`–`(A3)`, `(B1)`–`(B4)`, `(C1)`–`(C3)`, `(D1)`–`(D3)`, and main results (Theorem 1, Theorem 2, Section 6.3–6.4 Monotonicity Proposition, and Principle 3 with its closed-threshold remark) from `main.tex` (`arXiv:2603.08494v1`), using only standard Lean axioms. Theorem 2's operator-norm formula for `H_C† - H_{C,k}†` under descending eigenvalue ordering `λ₁ ≥ ... ≥ λᵣ > 0` equals `λᵣ⁻¹` rather than `λ_{k+1}⁻¹` (documented in [Formalization Notes](#formalization-notes)); both the repaired `λᵣ⁻¹` formula and the `λ_{r-k}⁻¹` dominant-mode truncation formula are proved alongside canonical and explicit counterexamples on `EuclideanSpace ℝ (Fin 3)`.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations (`Papers.arxiv_2603_08494.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_08494/GeometricSetting.lean` | Sections 2 & 3 (`main.tex` lines 126–249) | `feasibleSet`, `feasibleTangentCone`, `curve_mem_feasibleTangentCone`, `isClosed_reachableSubspace`, `IsMeasurableSubspaceField`, `IsCompGeometryOp`, `IsCompGeometryOp.starProjection`, Moore–Penrose API (`comp_moorePenroseInverse_eq_starProjection`, `moorePenroseInverse_comp_eq_starProjection`, `range_moorePenroseInverse`, `ker_moorePenroseInverse`), `tangentSpace_isCompl_reachableSubspace`, `tangentSpace_eq_starProjection_add_orthogonal` |
| `Papers/arxiv_2603_08494/FirstOrderDirection.lean` | Section 4, Theorem 1 (`main.tex` lines 250–391) | `computationalEffort`, `effortInner`, `IsCompGeometryOp.effortInner_sq_le`, `IsCompGeometryOp.effortInner_eq_sqrt_mul_sqrt_iff`, `admissibleDirections`, `optimalDirectionNormalized`, `IsCompGeometryOp.isMaximizer_admissibleDirections_iff_eq`, `IsCompGeometryOp.isMaximizer_admissibleDirections_iff_ray`, `IsCompGeometryOp.inner_eq_zero_of_apply_eq_zero`, `firstOrderOptimalDirection`, `exists_curve_firstOrderOptimalDirection`, `firstOrderNullDirection` |
| `Papers/arxiv_2603_08494/RuleKernel.lean` | Section 5, Theorem 2 (`main.tex` lines 393–517) | `IsCompGeometryOp.posEigenval`, `IsCompGeometryOp.posEigenvec`, `IsCompGeometryOp.eigenspace_zero_eq_orthogonal`, `IsCompGeometryOp.eq_sum_posEigenval_rankOne`, `IsCompGeometryOp.moorePenroseInverse_eq_sum_inv_posEigenval_rankOne`, `spectralRuleKernel`, `spectralRuleKernelResidual`, `dominantSpectralRuleKernel`, `dominantSpectralRuleKernelResidual`, `IsCompGeometryOp.norm_sq_spectralRuleKernelResidual`, `IsCompGeometryOp.norm_sq_dominantSpectralRuleKernelResidual`, `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel`, `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel`, `ruleKernelApproximation`, `dominantRuleKernelApproximation` |
| `Papers/arxiv_2603_08494/CompatibilityThreshold.lean` | Section 6, Principle 3 (`main.tex` lines 519–624) | `properConeOfClosedConvexCone`, `IsAdmissibleConeFamily`, `IsCouplingFamily`, `coupledIntersection`, `reachableUnitSphere`, `compatibilityFunctional`, `compatibilityFunctionalReal`, `sphericalCompatibilityFunctional`, `compatibilityFunctional_mono`, `compatibilityFunctionalReal_mono`, `sphericalCompatibilityFunctional_mono`, `compatibilityThreshold`, `structuralCompatibilityThreshold`, `structuralCompatibilityThreshold_closed`, `sphereCompatibilityThreshold`, `sphereStructuralCompatibilityThreshold`, `manifoldCompatibilityThreshold` |
| `Papers/arxiv_2603_08494/ErrataCounterexamples.lean` | Section 5.3 formalization note & non-vacuity checks | `theorem2_opNorm_counterexample`, `theorem2_opNorm_counterexample_canonical`, `nonVacuity_rankDeficient_system`, `nonVacuity_manifold_system` |
| `Papers/arxiv_2603_08494.lean` | Umbrella export | Re-exports all five modules above |
