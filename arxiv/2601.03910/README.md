# An Algebraic Representation Theorem for Linear GENEOs in Machine Learning (`arXiv:2601.03910v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Conti, Patrizio Frosini, and Nicola Quercioli,
*An Algebraic Representation Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`).

## Formalization Notes

Discrepancies identified relative to compiled statements in
`main_arxiv.tex` (`arXiv:2601.03910v3`).

### 1. Missing transitivity hypothesis in Section 6 (Corollary 6.2, Theorem 6.3)

- **Source location**: `main_arxiv.tex` (`arXiv:2601.03910v3`), Section 6,
  opening paragraph, Corollary 6.2, and Theorem 6.3.
- **Note**: Section 6 opens by fixing an arbitrary homomorphism $T \colon G \to K$, and
  Corollary 6.2 and Theorem 6.3 state characterizations of all
  linear GEOs and linear GENEOs in terms of generalized $T$-permutant measures and orbit-indicator
  generators by invoking Theorems 4.1 and 5.2 without repeating the
  standing Section 4–5 assumption that $T(G)$ acts transitively on $Y$. Without transitivity of
  $T(G)$ on $Y$, a linear GENEO $(F, T)$ need not admit any representing generalized $T$-permutant
  measure or belong to the convex hull of orbit generators.
- **Counterexample**: Formalized in
  `Papers.arxiv_2601_03910.nonTransitive_cor_convexity_counterexample`
  (`Papers/arxiv_2601_03910/ExtremePoints.lean`). Taking $X = Y = \mathrm{Fin}\,2$, $G = K = \bot$,
  $T = \mathrm{id}$, and $F(\varphi)(0) = \frac{1}{2}(\varphi(0) + \varphi(1))$,
  $F(\varphi)(1) = \frac{1}{2}(\varphi(0) - \varphi(1))$, $(F, T)$ is a linear GENEO, whereas
  $F(\mathbf{1})(0) = 1 \neq 0 = F(\mathbf{1})(1)$ makes representation by any signed measure
  $\mu$ on $X^Y$ impossible (since $F_\mu(\mathbf{1})(y) = \sum_h \mu(\{h\})$ is independent of
  $y$).
- **Amended statements**: `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_orbitIndicator_sum`
  and `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_orbitIndicator_sum`
  (`Papers/arxiv_2601_03910/OrbitBasis.lean`), and
  `Papers.arxiv_2601_03910.linearGENEOSet_eq_convexHull`
  (`Papers/arxiv_2601_03910/Compactness.lean`) explicitly assume `IsTransitiveOnTarget T`. Note that
  compactness (`Papers.arxiv_2601_03910.linearGENEOSet_isCompact`) and convexity
  (`Papers.arxiv_2601_03910.linearGENEOSet_convex`) of `linearGENEOSet T` hold without assuming
  transitivity.

## Source & Attribution

- **Title**: An Algebraic Representation Theorem for Linear GENEOs in Machine Learning
- **Authors**: Francesco Conti, Patrizio Frosini, Nicola Quercioli
- **Copyright**: Copyright © 2026 Francesco Conti, Patrizio Frosini, Nicola Quercioli
- **Source**: <https://arxiv.org/abs/2601.03910> (`arXiv:2601.03910v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source material and adapted formalization are provided without
  warranties (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint (mathematical definitions,
  statements, and proofs translated and formalized in Lean 4). No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 2–6 and Section 7.1 of `arXiv:2601.03910v3`, plus the algebraic
  proof that $\mathbb{Z}_{29} \times \mathbb{Z}_{29}$ has $28$ unit vectors and that distinct unit
  vectors yield distinct linear GENEOs (Section 7.2).
- **Outside scope**: The empirical MNIST/CNN/autoencoder training and noise-robustness experiments in
  Sections 7.2–7.3, and the informal background discussion of persistence diagrams on non-finite
  compact metric spaces in Remark 2.3.

## Module Structure

- [`Papers/arxiv_2601_03910.lean`](Papers/arxiv_2601_03910/): Umbrella module re-exporting all ten
  paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2601_03910/Preliminaries.lean): Section 2 and Section 3 action (perception pairs,
  GEOs, GENEOs, linear GEOs and GENEOs, rectangular stochastic matrix decomposition via
  [`PaperLib/LinearAlgebra/Matrix/RectStochastic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/RectStochastic.lean),
  and the conjugation action $\alpha_T$).
- [`PermutantMeasures.lean`](Papers/arxiv_2601_03910/PermutantMeasures.lean): Section 3 (finite signed measures on $Y \to X$,
  generalized $T$-permutant measures, $F_\mu$, Proposition 3.4, norm bound, and
  Examples 3.2–3.3).
- [`MatrixSplitting.lean`](Papers/arxiv_2601_03910/MatrixSplitting.lean): Section 4 matrix splitting (standard-basis matrix
  equivariance in Lemma 4.3, pullback matrices in Remark 4.5, row-permutation invariance in
  Lemma 4.4, positive/negative splitting and Properties (1)–(5), stochastic
  decomposition in Proposition 4.6, and disjointness in Proposition 4.8 and Corollary 4.9).
- [`OrbitAveraging.lean`](Papers/arxiv_2601_03910/OrbitAveraging.lean): Section 4 orbit averaging (orbit-averaged measures
  in Proposition 4.10, representation of positive/negative parts in Proposition 4.11, and mutual
  singularity in Proposition 4.13).
- [`Representation.lean`](Papers/arxiv_2601_03910/Representation.lean): Sections 4–5 main theorems (linear GEO
  representation in Theorem 4.1, non-transitive orbit-restriction Remark 4.2, norm identity in
  Lemma 5.1, linear GENEO representation in Theorem 5.2, and non-uniqueness in
  Remark 5.3).
- [`OrbitBasis.lean`](Papers/arxiv_2601_03910/OrbitBasis.lean): Section 6 orbit basis (orbit-indicator basis of generalized
  $T$-permutant measures in Proposition 6.1 and orbit-basis representation in
  Corollary 6.2).
- [`Compactness.lean`](Papers/arxiv_2601_03910/Compactness.lean): Section 6 compactness and convexity (continuous linear map
  `geneoCLM`, compactness, convexity, and convex-hull polytope characterization in Theorem 6.3,
  and unit-sphere metric Remark 6.4).
- [`ExtremePoints.lean`](Papers/arxiv_2601_03910/ExtremePoints.lean): Section 6 extreme points and witnesses (vertex
  non-minimality on `Fin 3` in Remark 6.5, non-transitive `Fin 2` counterexample, and heterogeneous witness).
- [`TorusSetup.lean`](Papers/arxiv_2601_03910/TorusSetup.lean): Section 7.1 and Section 7.2 setup (torus translation groups
  on $\mathbb{Z}_p \times \mathbb{Z}_p$ and $\mathbb{Z}_p$, symmetric dot product, unit vector
  $(3, 5) \in \mathbb{Z}_{11} \times \mathbb{Z}_{11}$, algebraic count $28$ in
  $\mathbb{Z}_{29} \times \mathbb{Z}_{29}$, transitive homomorphism $T_w$, orthogonal vector
  $w^\perp$, and line maps $h_w^t$).
- [`Application.lean`](Papers/arxiv_2601_03910/Application.lean): Section 7.1–7.2 torus GENEOs (orthogonal projection in
  Lemma 7.2, invariant line family in Proposition 7.3, associated linear GENEOs,
  distinctness for prime $p$, $28$ distinct linear GENEOs mod $29$, and heterogeneous witness).

## Section-to-Declaration Mapping

| Source section / statement | Key Lean declarations |
|:--- |:--- |
| Section 2.1 (GEOs, GENEOs) | `Papers.arxiv_2601_03910.IsGroupEquivariant`, `Papers.arxiv_2601_03910.IsNonExpansive`, `Papers.arxiv_2601_03910.IsGENEO`, `Papers.arxiv_2601_03910.IsLinearGEO`, `Papers.arxiv_2601_03910.IsLinearGENEO` |
| Section 2.2 (Theorem 2.5, Remark 2.6) | `Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic`, `Papers.arxiv_2601_03910.stochastic_matrix_convex_rectPerm`, `Papers.arxiv_2601_03910.stochastic_decomp_not_unique` |
| Section 3 ($\alpha_T$, Examples 3.2–3.3, Proposition 3.4) | `Papers.arxiv_2601_03910.permutantAction`, `Papers.arxiv_2601_03910.IsTPermutantMeasure`, `Papers.arxiv_2601_03910.isTPermutantMeasure_imageCardMeasure`, `Papers.arxiv_2601_03910.isTPermutantMeasure_sameRowMeasure`, `Papers.arxiv_2601_03910.geneoOfMeasure_isLinearGEO` |
| Section 4 (Theorem 4.1, Remark 4.2, Lemmas 4.3–4.4, Remark 4.5, Propositions 4.6, 4.8, 4.10–4.11, 4.13, Corollary 4.9) | `Papers.arxiv_2601_03910.matrixOfOp_equivariant`, `Papers.arxiv_2601_03910.exists_row_perm_of_transitive`, `Papers.arxiv_2601_03910.matrixOfOp_pullback`, `Papers.arxiv_2601_03910.exists_pos_neg_rectPerm_decomp`, `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero_of_apply_eq`, `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero`, `Papers.arxiv_2601_03910.isTPermutantMeasure_orbitAvgMeasure`, `Papers.arxiv_2601_03910.geneoOfMeasure_orbitAvg_eq`, `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_permutantMeasure`, `Papers.arxiv_2601_03910.restrictToTargetOrbit_isLinearGEO`, `Papers.arxiv_2601_03910.exists_permutantMeasure_on_targetOrbit`, `Papers.arxiv_2601_03910.associated_jordanDecomposition` |
| Section 5 (Lemma 5.1, Theorem 5.2, Remark 5.3) | `Papers.arxiv_2601_03910.sum_abs_associated_measure_eq_opNorm`, `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_permutantMeasure`, `Papers.arxiv_2601_03910.permutantMeasure_not_unique` |
| Section 6 (Proposition 6.1, Corollary 6.2, Theorem 6.3, Remarks 6.4–6.5) | `Papers.arxiv_2601_03910.permutantMeasureBasis`, `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_orbitIndicator_sum`, `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_orbitIndicator_sum`, `Papers.arxiv_2601_03910.linearGENEOSet_isCompact`, `Papers.arxiv_2601_03910.linearGENEOSet_convex`, `Papers.arxiv_2601_03910.linearGENEOSet_eq_convexHull`, `Papers.arxiv_2601_03910.opNorm_eq_sSup_unitSphere`, `Papers.arxiv_2601_03910.oddOrbitGenerator_not_mem_extremePoints` |
| Section 7.1–7.2 (line maps $h_w^t$, Lemma 7.2, Proposition 7.3, unit vectors) | `Papers.arxiv_2601_03910.torusDot`, `Papers.arxiv_2601_03910.unitVec_three_five_mod_eleven`, `Papers.arxiv_2601_03910.card_torusUnitVec_29`, `Papers.arxiv_2601_03910.torusProjHom_isTransitiveOnTarget`, `Papers.arxiv_2601_03910.torus_sub_proj_eq_smul_perp`, `Papers.arxiv_2601_03910.torusLineSet_invariant`, `Papers.arxiv_2601_03910.torusLineGENEO_isLinearGENEO`, `Papers.arxiv_2601_03910.geneoOfMeasure_torusLineMeasure_injective`, `Papers.arxiv_2601_03910.card_range_torusLineGENEO_29` |
