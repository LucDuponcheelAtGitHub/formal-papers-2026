# A General Multiplication Theorem for Multivariate Hermite Polynomials (`arXiv:2601.19954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies identified in Alistair Shilton, *A General Multiplication Theorem for Multivariate Hermite Polynomials* (`arXiv:2601.19954v1`, `paper.tex`), together with their formal counterexamples and repairs in `Papers.arxiv_2601_19954`.

### 1. Inverse Order in $\tilde{\Lambda}$ in Eq. `(2)` (`paper.tex:180, 874`)

- **Compiled statement**: Eq. `(2)` (`paper.tex:176–184`) and its derivation (`paper.tex:870–880`) evaluate the coefficient $\mathrm{T}_{\mathtt{k},\mathtt{q}}(\tilde{\Lambda}; \Sigma, \Upsilon)$ at
  $$\tilde{\Lambda} = \Sigma \Lambda^T \Upsilon^{-1}.$$
- **Mathematical analysis**: Under the paper's definition $H_{\mathtt{k}}(x; \Sigma) = (-1)^{|\mathtt{k}|} \exp(\frac{1}{2} x^T \Sigma^{-1} x) (\partial/\partial x)^{\mathtt{k}} \exp(-\frac{1}{2} x^T \Sigma^{-1} x)$ (`paper.tex:347–357`), substituting $\Lambda^T x$ produces the quadratic form $-\frac{1}{2} (\Lambda^T x)^T \Sigma^{-1} (\Lambda^T x) = -\frac{1}{2} x^T \Lambda \Sigma^{-1} \Lambda^T x$. In the generating-function derivation (`paper.tex:409–455`), matching the bilinear cross term $t^T \Sigma^{-1} \Lambda^T x = (\Upsilon \Lambda \Sigma^{-1} t)^T \Upsilon^{-1} x = (\tilde{\Lambda}^T t)^T \Upsilon^{-1} x$ requires
  $$\tilde{\Lambda} = \Sigma^{-1} \Lambda^T \Upsilon.$$
- **Formal counterexample**: `Papers.arxiv_2601_19954.eq_mainresult_erratum_tilde_counterexample` (`MultiplicationTheorem.lean`) proves that at $n = m = 1$, $\Sigma = (2)$, $\Upsilon = (1)$, $\Lambda = (1)$, $x = 1$, and $k = 1$, the left-hand side is $H_1(1; 2) = 1/2$, whereas the literal right-hand side with $\tilde{\Lambda} = \Sigma \Lambda^T \Upsilon^{-1}$ evaluates to $2 \neq 1/2$.
- **Formal repair**: `Papers.arxiv_2601_19954.mvHermite_mul_transpose` (`MultiplicationTheorem.lean`) proves Eq. `(2)` with $\tilde{\Lambda} = \Sigma^{-1} \Lambda^T \Upsilon$.

### 2. Unsymmetrized Kronecker Projection $(\mathbf{I}_n^{\otimes \mathtt{k}})^T$ in $\mathrm{T}_{\mathtt{k},\mathtt{q}}$ (`paper.tex:196, 889`)

- **Compiled statement**: In the formula for $\mathrm{T}_{\mathtt{k},\mathtt{q}}(\tilde{\Lambda}; \Sigma, \Upsilon)$ (`paper.tex:190–203, 884–899`), the coefficient contracts the tensor $\tilde{\Lambda}^{\otimes \mathtt{q}} \otimes (\operatorname{vec}(\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T - \Sigma^{-1}))^{\otimes i}$ against the single canonical basis vector $(\mathbf{I}_n^{\otimes \mathtt{k}})^T$ (where $\mathbf{A}^{\otimes \mathtt{k}} = \bigotimes_i \mathbf{A}_{:i}^{\otimes k_i}$, written with a row/column subscript typo $\mathbf{A}_{i:}$ at `paper.tex:327` while Eq. `(4)` at `paper.tex:331` uses columns).
- **Mathematical analysis**: When extracting the $t^{\mathtt{k}}$ monomial coefficient of $(\tilde{\Lambda}^T t)^{\mathtt{q}} (t^T (\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T - \Sigma^{-1}) t)^i = (\tilde{\Lambda}^{\otimes \mathtt{q}} \otimes (\operatorname{vec}(\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T - \Sigma^{-1}))^{\otimes i})^T t^{\otimes |\mathtt{k}|}$ (for $|\mathtt{k}| = |\mathtt{q}| + 2i$), the monomial $t^{\mathtt{k}}$ appears at every tuple $\alpha \in \{0, \dots, n-1\}^{|\mathtt{k}|}$ whose coordinate histogram equals $\mathtt{k}$. Consequently, the exact coefficient sums the tensor entries over all $\binom{|\mathtt{k}|}{\mathtt{k}} = \frac{|\mathtt{k}|!}{\mathtt{k}!}$ distinct tuples $\alpha$ of histogram $\mathtt{k}$ (equivalently, $\frac{1}{\mathtt{k}!}$ times the sum over all $|\mathtt{k}|!$ permutations of the $|\mathtt{k}|$ tensor indices applied to the canonical tuple, accounting for the $\mathtt{k}!$ multiplicity of identical coordinate blocks). When $n \ge 2$ and $\mathtt{k}$ has at least two nonzero entries, restricting to the single canonical tuple $(\mathbf{I}_n^{\otimes \mathtt{k}})^T$ drops cross-coordinate pairings in $\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T - \Sigma^{-1}$. When $n = 1$, there is only one tuple in $\{0\}^{|\mathtt{k}|}$, so the two expressions coincide (`multCoeff_eq_paperMultCoeff_of_finOne`).
- **Formal counterexample**: `Papers.arxiv_2601_19954.eq_mainresult_erratum_unsymmetrized_counterexample` (`MultiplicationTheorem.lean`) proves that at $n = 2$, $m = 1$, $\Sigma = I_2$, $\Upsilon = (1)$, $\Lambda = \begin{pmatrix} 1 & 1 \end{pmatrix}$, $x = 1$, and $\mathtt{k} = (1, 1)$, the left-hand side is $H_{(1,1)}((1, 1)^T; I_2) = 1$, whereas the single-tuple coefficient `paperMultCoeff` ($(\mathbf{I}_2^{\otimes (1,1)})^T$) evaluates to $1/2 \neq 1$.
- **Formal repair**: `Papers.arxiv_2601_19954.multCoeff` and `Papers.arxiv_2601_19954.mvHermite_mul_transpose` (`MultiplicationTheorem.lean`) sum over all tuples $\alpha$ with histogram `tupleCount α = k`.

### 3. Matrix Transpose and Product Order in the Isotropic Specialization (`paper.tex:977–979`)

- **Compiled statement**: In Section 2.1 (`paper.tex:956–983`), for $\Sigma = \sigma^2 I_n$ and $\Upsilon = \sigma^2 I_m$ with $\Lambda \in \mathbb{R}^{m \times n}$ acting via $H_{\mathtt{k}}(\Lambda^T x; \sigma^2)$, the coefficient $\mathrm{T}_{\mathtt{k},\mathtt{q}}(\Lambda; \sigma^2)$ is written using $\Lambda^{\otimes \mathtt{q}}$ and $\Lambda \Lambda^T - I_m$ (`paper.tex:977–979`).
- **Mathematical analysis**: Substituting $\Sigma = \sigma^2 I_n$ and $\Upsilon = \sigma^2 I_m$ into the repaired $\tilde{\Lambda} = \Sigma^{-1} \Lambda^T \Upsilon$ yields $\tilde{\Lambda} = \Lambda^T \in \mathbb{R}^{n \times m}$, and $\tilde{\Lambda} \Upsilon^{-1} \tilde{\Lambda}^T - \Sigma^{-1} = \sigma^{-2}(\Lambda^T \Lambda - I_n)$. The un-transposed expression $\Lambda^{\otimes \mathtt{q}}$ and $\Lambda \Lambda^T - I_m$ has incompatible dimensions when $n \neq m$ and fails for general non-symmetric $\Lambda$ even when $n = m$.
- **Formal counterexample**: `Papers.arxiv_2601_19954.isoMultCoeff_erratum_transpose_counterexample` (`SpecialCases.lean`) proves that for $n = m = 2$, $\sigma = 1$, $\Lambda = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $x = (0, 1)^T$, and $\mathtt{k} = (2, 0)$, the left-hand side is $H_{(2,0)}(\Lambda^T x; I_2) = \mathrm{He}_2(0)\mathrm{He}_0(0) = -1$, whereas substituting the un-transposed $\Lambda^{\otimes \mathtt{q}}$ and $\Lambda \Lambda^T - I_2$ evaluates to $0 \neq -1$.
- **Formal repair**: `Papers.arxiv_2601_19954.isoMultCoeff` and `Papers.arxiv_2601_19954.mvHermite_mul_transpose_isotropic` (`SpecialCases.lean`) use $(\Lambda^T)^{\otimes \mathtt{q}}$ and $\Lambda^T \Lambda - I_n$.

## Source & Attribution

- **Title**: *A General Multiplication Theorem for Multivariate Hermite Polynomials*
- **Author(s)**: Alistair Shilton
- **Copyright**: Copyright © 2026 Alistair Shilton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19954 (`arXiv:2601.19954v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Alistair Shilton, *A General Multiplication Theorem for Multivariate Hermite Polynomials* (`arXiv:2601.19954v1`). Every definition, intermediate lemma, main theorem, and special-case corollary in `paper.tex` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three mathematical discrepancies in the literal formulas of `arXiv:2601.19954v1` are formally shown not to hold as stated via counterexample and repaired in the main theorem statements; see `## Formalization Notes` for full details:

1. **Order of covariance matrices in $\tilde{\Lambda}$** (`paper.tex:180, 874`): Eq. `(2)` writes $\tilde{\Lambda} = \Sigma \Lambda^T \Upsilon^{-1}$ instead of $\tilde{\Lambda} = \Sigma^{-1} \Lambda^T \Upsilon$ (`eq_mainresult_erratum_tilde_counterexample`).
2. **Unsymmetrized multi-index projection $(\mathbf{I}_n^{\otimes \mathtt{k}})^T$** (`paper.tex:196, 889`): Eq. `(2)` projects against the single canonical tuple $(\mathbf{I}_n^{\otimes \mathtt{k}})^T$ instead of summing over all $\binom{|\mathtt{k}|}{\mathtt{k}}$ tuples of histogram $\mathtt{k}$ (`eq_mainresult_erratum_unsymmetrized_counterexample`).
3. **Matrix transpose and product order in the isotropic specialization** (`paper.tex:977–979`): Section 2.1 writes $\Lambda^{\otimes \mathtt{q}}$ and $\Lambda \Lambda^T - I_m$ instead of $(\Lambda^T)^{\otimes \mathtt{q}}$ and $\Lambda^T \Lambda - I_n$ (`isoMultCoeff_erratum_transpose_counterexample`).

## Module Map

All declarations live in `namespace Papers.arxiv_2601_19954` and are re-exported by [`Papers/arxiv_2601_19954.lean`](Papers/arxiv_2601_19954/):

- [`KroneckerMultiIndex.lean`](Papers/arxiv_2601_19954/KroneckerMultiIndex.lean): Multi-index combinatorics (`multiIndexAbs`, `multiIndexFactorial`, `multiIndexPow`, `multiIndexFinset`, `multSumIndexFinset`), vector and columnwise Kronecker powers (`vecKronPow`, `colKronPow`, `vecMatKronPow`, `kronVecProd`), the Kronecker power identity Eq. `(4)` (`colKronPow_dotProduct_vecKronPow`), and canonical tuple orthonormality (`colKronPow_one_orthonormal`).
- [`MultivariateHermite.lean`](Papers/arxiv_2601_19954/MultivariateHermite.lean): Multivariate Hermite polynomials $H_{\mathtt{k}}(x; \Sigma)$ defined via iterated partial derivatives of the multivariate Gaussian density (`mvHermite`), specialization to probabilists' (`mvProbHermite`) and physicists' (`mvPhysHermite`) Hermite polynomials as coordinatewise products (`mvProbHermite_eq_prod_hermite`, `mvPhysHermite_eq_prod_physicistsHermite`), and the exponential generating function Eq. `(5)` (`hasSum_mvHermite_generating_function`, `tsum_mvHermite_generating_function`).
- [`MultiplicationTheorem.lean`](Papers/arxiv_2601_19954/MultiplicationTheorem.lean): Generating-function exponent splitting, Kronecker series expansions, homogeneous-degree coefficient extraction (`homogeneous_degree_identity`), the repaired general multiplication theorem Eq. `(2)` (`mvHermite_mul_transpose`), non-vacuity witness (`mvHermite_mul_transpose_nonvacuous_witness`), and formal counterexamples (`eq_mainresult_erratum_tilde_counterexample`, `eq_mainresult_erratum_unsymmetrized_counterexample`).
- [`SpecialCases.lean`](Papers/arxiv_2601_19954/SpecialCases.lean): Isotropic equal-covariance specialization $\Sigma = \sigma^2 I_n$, $\Upsilon = \sigma^2 I_m$ (`mvHermite_mul_transpose_isotropic`), rank-one inner-product expansion (`mvHermite_dotProduct_isotropic`), probabilists' and physicists' inner-product multiplication theorems Eq. `(3)` (`probHermite_dotProduct`, `physHermite_dotProduct`), recovery of the classical univariate multiplication theorems Eq. `(1)` (`probHermite_mul`, `physHermite_mul`), and counterexample (`isoMultCoeff_erratum_transpose_counterexample`).
