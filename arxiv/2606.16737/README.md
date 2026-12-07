# The Algebra of Units: From Buckingham's $\Pi$ Theorem to Latent-Variable Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, theorems, algorithmic guarantees, and
turbomachinery lattice analysis in Mauro Valorani, *The Algebra of Units: From Buckingham's $\Pi$
Theorem to Latent-Variable Learning* (`arXiv:2606.16737v1`), verified entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjectures.

## Formalization Notes

All entries below refer strictly to the compiled text of `arXiv:2606.16737v1`
(`paper_archiv.tex`, Mauro Valorani, *The Algebra of Units: From
Buckingham's $\Pi$ Theorem to Latent-Variable Learning*). Each note pairs a compiling
counterexample on the paper's own compressible turbomachinery carrier (`turboAlphaReal`,
`perfMap`, `turboRealization`) in [`Errata.lean`](Papers/arxiv_2606_16737/Errata.lean) with the sharp amended theorem.

### 1. Affine-subspace conclusion of Theorem 3.1 (`thm:manifold`, lines 385–392)

- **Compiled statement (`arXiv:2606.16737v1`, `paper_archiv.tex:385-392`)**: Theorem 3.1 states
  that if $m$ experiments are governed by a physically homogeneous relation
  $F(\Pi_1, \ldots, \Pi_{k-n}) = 0$ and span the full range of the independent $\Pi$ groups, then
  the rows of the log-data matrix $Y = \log X$ lie in a $(k - n)$-dimensional affine subspace of
  $\mathbb{R}^k$ whose direction space is $\ker(\boldsymbol{\alpha}^T)$.
- **Note**: Dimensional homogeneity implies that the solution set in log-space is
  invariant under translations in $\mathrm{col}(\boldsymbol{\alpha}) = \ker(\boldsymbol{\alpha}^T)^\perp$
  (`homog_solutionSet_gauge_invariant`), rather than confined to a single translate of
  $\ker(\boldsymbol{\alpha}^T)$. Varying base units changes the gauge projection
  $\boldsymbol{\alpha}^T \mathbf{y}_i$, and even holding repeating variables $(N, D)$ fixed while
  varying $(\varphi, \mathrm{Ma})$ across valid points of the compressor map alters $(Q, H, a)$ and
  hence $\boldsymbol{\alpha}^T \mathbf{y}_i$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_manifold_gauge_rescaled_counterexample`: two positive turbomachinery realizations of
    the same operating point $(\varphi, \mathrm{Ma}) = (0.25, 0.20)$ on `perfMap` at
    $(N, D) = (10, 1)$ and $(100, 1)$ share all dimensionless monomials in
    `piSubspace turboAlphaReal`, yet their log-rows do not lie in any translate of
    `piSubspace turboAlphaReal`.
  - `erratum_manifold_fixed_scales_counterexample`: two positive realizations at fixed repeating
    scales $(N, D) = (10, 1)$ across $(\varphi, \mathrm{Ma}) \in \{(0.25, 0.20), (0.30, 0.20)\}$
    on `perfMap` fail to lie in any translate of `piSubspace turboAlphaReal`.
  - `erratum_manifold_full_pi_span_counterexample`: four positive realizations at fixed
    $(N, D) = (10, 1)$ inside $[0.07, 0.43] \times [0.20, 0.65]$ obeying `perfMap` whose
    $\Pi$-group projections span all three dimensions of `piSubspace turboAlphaReal`, yet whose
    log-rows do not lie in any translate of `piSubspace turboAlphaReal`.
- **Amended statements (`Basic.lean`)**: `rows_mem_affineSubspace_piSubspace_iff` proves that the
  rows of $Y$ lie in an affine subspace with direction $\ker(\boldsymbol{\alpha}^T)$ if and only if
  the gauge coordinate $\boldsymbol{\alpha}^T \mathbf{y}_i$ is constant across all experiments $i$;
  `exists_affineSubspace_piSubspace_of_const_gauge` adds the dimension count $k - n$ when
  $\mathrm{rank}(\boldsymbol{\alpha}) = n$. Unconditionally, `homog_solutionSet_gauge_invariant`
  and `same_pi_iff_exists_gaugeScale` capture the gauge-invariance of physically homogeneous
  relations in log-space.

### 2. Missing covariance and variance-dominance hypotheses in Corollary 4.1 (`cor:pca`, lines 434–440)

- **Compiled statement (`arXiv:2606.16737v1`, `paper_archiv.tex:434-440`)**: Corollary 4.1 states
  that if experiments span the full $\Pi$-group space and the gauge directions are sampled
  isotropically, then the first $k - n$ right singular vectors of $Y - \bar{Y}$ span
  $\ker(\boldsymbol{\alpha}^T)$ and the last $n$ span $\mathrm{col}(\boldsymbol{\alpha})$.
- **Note**: Two additional hypotheses are required:
  1. The empirical physical variance along every nonzero direction in $\ker(\boldsymbol{\alpha}^T)$
     must strictly exceed the isotropic gauge variance along $\mathrm{col}(\boldsymbol{\alpha})$;
     otherwise the gauge modes appear among the leading singular vectors.
  2. The centered physical and gauge components $Y_{\ker}$ and $Y_{\mathrm{col}}$ must have zero
     sample cross-covariance ($Y_{\ker}^T Y_{\mathrm{col}} = 0$); otherwise nonzero
     cross-covariance tilts the leading right singular vectors out of $\ker(\boldsymbol{\alpha}^T)$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_pca_large_isotropic_gauge_counterexample`: a positive $10 \times 5$ dataset whose
    centered log-matrix satisfies $Y_{\ker}^T Y_{\mathrm{col}} = 0$, spans all of
    `piSubspace turboAlphaReal` with $\|Y_{\ker} v\|^2 = 2\|v\|^2$, and samples
    `gaugeSubspace turboAlphaReal` isotropically with $\|Y_{\mathrm{col}} w\|^2 = 8\|w\|^2$; for
    every full SVD, the leading 3 right singular vectors fail to span `piSubspace turboAlphaReal`.
  - `erratum_pca_correlated_counterexample`: a positive $8 \times 5$ dataset whose centered
    log-matrix spans `piSubspace turboAlphaReal` with $\|Y_{\ker} v\|^2 = 18\|v\|^2$ strictly
    exceeding isotropic gauge variance $\|Y_{\mathrm{col}} w\|^2 = 2\|w\|^2$, but with
    $Y_{\ker}^T Y_{\mathrm{col}} \neq 0$; for every full SVD, the leading 3 right singular vectors
    fail to span `piSubspace turboAlphaReal`.
- **Amended statements (`SVDRecovery.lean`)**: `pca_recovers_piSubspace_threshold`,
  `pca_recovers_piSubspace`, and `pca_recovers_piSubspace_isotropic` establish the strict
  singular-value gap and exact recovery of `piSubspace α` and `gaugeSubspace α` under
  $Y_{\ker}^T Y_{\mathrm{col}} = 0$ and spectral separation between physical and gauge variances.

### 3. Uncentered within-cluster deviation formula in Section 7.3 (`ssec:datagen`, lines 813–814)

- **Compiled statement (`arXiv:2606.16737v1`, `paper_archiv.tex:813-814`)**: Section 7.3 writes
  that for $(N_j, D_j)$ drawn on $[10^{0.5}, 10^3] \times [10^{-1.5}, 10^{0.5}]$, the
  within-cluster deviations satisfy
  $\Delta \mathbf{y}_{c,j} = \boldsymbol{\alpha}\,(\log D_j, -\log N_j)^T$.
- **Note**: In Eq. (`eq:gauge`) and Algorithm 4.5 (`alg:wsvd`), within-cluster deviations
  subtract the cluster mean $\bar{\mathbf{y}}_c$, so they sum to zero across each cluster. Because
  $N_j \ge 10^{0.5} > 1$ throughout the sampling domain, $\log N_j > 0$ and the cluster mean of
  $(\log D_j, -\log N_j)^T$ is strictly nonzero. Hence $\Delta \mathbf{y}_{c,j}$ equals
  $\boldsymbol{\alpha}\,(\log D_j - \overline{\log D}_c, -(\log N_j - \overline{\log N}_c))^T$
  rather than $\boldsymbol{\alpha}\,(\log D_j, -\log N_j)^T$. The conclusion that
  $\Delta \mathbf{y}_{c,j} \in \mathrm{col}(\boldsymbol{\alpha})$ still holds.
- **Counterexample (`Errata.lean`)**: `erratum_datagen_uncentered_counterexample` exhibits a
  2-point cluster with $N \in \{10, 100\} \subset [10^{0.5}, 10^3]$ and
  $D = 1 \in [10^{-1.5}, 10^{0.5}]$ where `withinClusterDev` differs from
  $\boldsymbol{\alpha}\,(\log D_1, -\log N_1)^T$.
- **Amended statement (`Turbomachinery.lean`)**: `withinClusterDev_turboRealization` proves the
  exact centered factorization $\Delta Y = \Delta G\,\boldsymbol{\alpha}^T$ where $\Delta G$ is the
  within-cluster deviation of $(\log D_i, -\log N_i)^T$.

### 4. Polynomial-degree claim for the synthetic performance map in Section 7.7 (`ssec:reconstruction`, lines 922–923)

- **Compiled statement (`arXiv:2606.16737v1`, `paper_archiv.tex:922-923`)**: Section 7.7 states
  that the synthetic performance map (Eq. `eq:map`, lines 761–765) is a degree-4 polynomial in
  $(\varphi, \mathrm{Ma})$ and lies within the degree-5 polynomial span.
- **Note**: Because the operating-range half-width $w(\mathrm{Ma}) = 0.18 - 0.06\,\mathrm{Ma}$
  is nonconstant and appears squared in the denominator of
  $\psi(\varphi, \mathrm{Ma}) = \psi_{\mathrm{peak}}(\mathrm{Ma})[1 - ((\varphi - \varphi_{\mathrm{opt}}(\mathrm{Ma})) / w(\mathrm{Ma}))^2]$,
  the map is a rational function with a double pole at $\mathrm{Ma} = 3$ (whose numerator does not
  vanish at $\mathrm{Ma} = 3$ for $\varphi \neq 0.55$). Consequently, no bivariate polynomial of
  any degree agrees with $\psi(\varphi, \mathrm{Ma})$ on $[0.07, 0.43] \times [0.20, 0.65]$.
  Clearing the denominator $w(\mathrm{Ma})^2$ yields an exact bivariate polynomial of total
  degree 4.
- **Counterexample and amended identity (`Errata.lean`)**: `erratum_perfMap_not_polynomial`
  proves that no `P : MvPolynomial (Fin 2) ℝ` agrees with `perfMap` on
  $[0.07, 0.43] \times [0.20, 0.65]$; `totalDegree_perfMapClearedPoly` and
  `mapWidth_sq_mul_perfMap_eq_poly4` construct the explicit cleared-denominator polynomial
  `perfMapClearedPoly` of exact total degree 4 satisfying
  $w(\mathrm{Ma})^2 \psi(\varphi, \mathrm{Ma}) = P(\varphi, \mathrm{Ma})$ for all
  $\mathrm{Ma} \neq 3$.

## Source & Attribution

- **Title**: *The Algebra of Units: From Buckingham's Pi-grec Theorem to Latent-Variable Learning*
- **Author(s)**: Mauro Valorani
- **Copyright**: Copyright © 2026 Mauro Valorani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16737 (`arXiv:2606.16737v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All compiled mathematical definitions, theorems, corollaries, algorithmic
  exactness guarantees, and exact algebraic/combinatorial verifications in `arXiv:2606.16737v1`
  (Sections 2–6, Sections 7.1–7.3 and 7.5, and Appendix B Table B.1), together with compiling
  intended-domain counterexamples and sharp amended statements for four statement discrepancies
  documented in `## Formalization Notes`.
- **Not formalized**: Empirical floating-point outputs of the author's Python script
  `turbomachine_pi_test.py` (random-sample singular values in Section 7.4, degree-5 polynomial and
  ridge regression $R^2$ / relative error benchmarks in Sections 7.6–7.7, and the console log in
  Appendix C) and uncompiled commented-out draft text in the TeX source.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2606_16737` and are exported through
[`Papers/arxiv-2606.16737.lean`](Papers/arxiv_2606_16737/).

| Module | Paper sections | Main results |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2606_16737/Basic.lean) | Sec. 2 (`sec:buckingham`), Sec. 3 (`sec:log`), Sec. 6 (`sec:paramsol`) | Buckingham null-space criterion (`monomial_gaugeScale_eq_iff`), rank-nullity count (`finrank_piSubspace_of_fullRank`), basis non-uniqueness (`basis_piSubspace_mul_gl`), logarithmic linearisation (`log_monomial_eq_inner`, `logVec_gaugeScale`), orthogonal decomposition (`isCompl_piSubspace_gaugeSubspace`), repaired log-space affine characterization (`rows_mem_affineSubspace_piSubspace_iff`, `exists_affineSubspace_piSubspace_of_const_gauge`), and POD snapshot/modal-coefficient gauge invariance (`gaugeInvariant_iff_factors_through_piProjection`, `pod_snapshotMatrix_gauge_invariant`, `pod_modalCoeffs_gauge_invariant`, `podModalCoeffs_eq_sigmaMatrix_mul_transpose`). |
| [`SVDRecovery.lean`](Papers/arxiv_2606_16737/SVDRecovery.lean) | Sec. 4 (`sec:svd`: `cor:pca`, Def. 4.4, `eq:gauge`, `alg:wsvd`, `thm:recovery`) | Full-SVD right-singular block projectors (`toEuclideanLin_rightSingularBlockLast_mul_transpose_eq_starProjection`), repaired idealised PCA subspace recovery (`pca_recovers_piSubspace_threshold`, `pca_recovers_piSubspace`, `pca_recovers_piSubspace_isotropic`), zero-sum cluster bound $M \ge n + 1$ (`succ_le_of_rank_eq_of_sum_rows_eq_zero`), within-cluster factorization $\Delta Y = \Delta G\,\alpha^T$ (`withinClusterDev_eq_mul_transpose`), and exact within-cluster SVD recovery (`withinClusterSVD_exact_recovery`, `hasGaugeVariation_exact_recovery`). |
| [`IntegerLattice.lean`](Papers/arxiv_2606_16737/IntegerLattice.lean) | Sec. 5 (`sec:lattice`: Sec. 5.1, Sec. 5.2, `alg:lattice`) | Impossibility of orthogonal rotation alignment for non-orthogonal exponent vectors (`no_orthogonal_rotation_aligns_nonorthogonal`), integer lattice $\mathcal{L} = \ker(\alpha^T) \cap \mathbb{Z}^k$, discrete projector gap (`integerLattice_projector_gap`, `mem_integerLattice_iff_proj_residual_lt`), canonical primitive reduction (`isCanonicalPrimitive_canonicalReduce`, `eq_of_isCanonicalPrimitive_of_real_dependent`), repeating-variable filter characterization (`passesRepeatingFilter_iff_exists_buckinghamVector`), and Buckingham $\mathbb{R}$-basis and unimodular $\mathbb{Z}$-basis theorems (`buckinghamVectors_span_piSubspace`, `buckinghamVectors_zBasis_of_isUnit_det`). |
| [`Turbomachinery.lean`](Papers/arxiv_2606_16737/Turbomachinery.lean) | Sec. 7 (`ssec:dimstructure`, `ssec:perfmap`, `ssec:datagen`, `ssec:latticeresults`), App. B (`app:lattice_full`, Table B.1) | Compressible turbomachinery matrix `turboAlpha`, unimodularity, monomial identities for $\varphi$, $\psi$, $\mathrm{Ma}$, $H/a^2$, non-orthogonality ($8, -4, -4$) and rotation obstruction (`turbo_no_orthogonal_rotation`), Buckingham $\mathbb{Z}$-basis (`turbo_integerLattice_zBasis`), synthetic performance map compressibility properties (`psiPeak_strictAntiOn_domain`, `phiOpt_strictMonoOn_domain`, `mapWidth_strictAntiOn_domain`, `perfMap_eq_psiPeak_iff`), centered within-cluster factorization (`withinClusterDev_turboRealization`), concrete 3-row gauge-variation witness (`turbo_hasGaugeVariation_witness`), and complete verification of all 69 canonical primitive lattice vectors in $[-4,4]^5$ and the 3/1/65 repeating-variable filter partition (`turboLatticeCatalogue_card`, `mem_turboLatticeCatalogue_iff`, `turboLatticeCatalogue_filter_repeating`, `turboLatticeCatalogue_fail_condA`, `turboLatticeCatalogue_fail_condB_card`). |
| [`Errata.lean`](Papers/arxiv_2606_16737/Errata.lean) | `thm:manifold`, `cor:pca`, `ssec:datagen`, `ssec:reconstruction` | Compiling intended-domain counterexamples on the turbomachinery model and sharp amended identities for the four statement discrepancies recorded in `## Formalization Notes`. |

## Verification

Build and audit the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_16737'
```
