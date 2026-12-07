# A Spectral-Domain Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Shengchang Chen
- **Source**: `arXiv:2607.26951v1` (2026-07-29; compiled LaTeX source
  `deepseek_latex_20260729_4590e4.tex`)
- **Umbrella module**: `Papers.arxiv_2607_26951` (`Papers/arxiv_2607_26951.lean`)
- **Axiom foundation**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
  zero custom axioms, zero external megatheorems, and zero open-conjecture assumptions.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Shengchang Chen,
*"A Spectral-Domain Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse
Problems"* (`arXiv:2607.26951v1`, 2026-07-29; compiled source
`deepseek_latex_20260729_4590e4.tex`).

---

### 1. Nonincreasing vs. Index-Preserving Singular Values Between Definition 2.1 and Theorem 1

- **Source location**: Section 2.1, Definition 2.1 (`deepseek_latex_20260729_4590e4.tex`, lines
  89–95) and Section 3, Theorem 1 (`deepseek_latex_20260729_4590e4.tex`, lines 125–155) in
  `arXiv:2607.26951v1`.
- **Note**: Definition 2.1 defines the singular value decomposition $A = U \Sigma V^{\mathrm{H}}$
  with singular values arranged in nonincreasing order $\sigma_1 \ge \sigma_2 \ge \cdots \ge 0$
  along the diagonal of $\Sigma$. Theorem 1 then considers an arbitrary square matrix
  $G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$ with
  $\Lambda = \mathrm{diag}(\lambda_0, \ldots, \lambda_{N-1})$ and writes the SVD of $G$ directly as
  $G = U \Sigma V^{\mathrm{H}}$ with $\sigma_k = |\lambda_k|$,
  $\Sigma = \mathrm{diag}(\sigma_0, \ldots, \sigma_{N-1})$, $U = T^{\mathrm{H}} P$, and
  $V^{\mathrm{H}} = T$. When the spectral moduli $|\lambda_0|, \ldots, |\lambda_{N-1}|$ are not
  already arranged in nonincreasing order—as occurs naturally in the Section 5 discrete Fourier
  transform setting $T = F$, where $k$ indexes frequency rather than magnitude—the unpermuted
  diagonal $\Sigma = \mathrm{diag}(|\lambda_0|, \ldots, |\lambda_{N-1}|)$ is an unordered singular
  value factorization and requires right-multiplying $U$ and $V$ by a sorting permutation matrix to
  satisfy Definition 2.1's monotonicity condition.
- **Counterexample on intended-domain carriers**: In
  `Papers.arxiv_2607_26951.FourierCirculant`, the $3 \times 3$ first-difference circulant
  convolution matrix `Papers.arxiv_2607_26951.circulantDiffMatrix3` with kernel $(1, -1, 0)$ is
  unitarily diagonalized by the $3 \times 3$ discrete Fourier transform matrix `Matrix.dftMatrix 3`
  (`Papers.arxiv_2607_26951.isDiagByUnitary_circulantDiffMatrix3`), satisfying all standing
  assumptions of Theorem 1 and Section 5. Its DFT eigenvalues have moduli $(0, \sqrt{3}, \sqrt{3})$
  (`Papers.arxiv_2607_26951.circulantSpectrum_circulantDiffKernel3_zero`,
  `Papers.arxiv_2607_26951.norm_circulantSpectrum_circulantDiffKernel3_one`,
  `Papers.arxiv_2607_26951.norm_circulantSpectrum_circulantDiffKernel3_two`), and
  `Papers.arxiv_2607_26951.not_antitone_norm_circulantSpectrum_circulantDiffKernel3` proves
  `¬ Antitone (fun k : Fin 3 ↦ ‖circulantSpectrum circulantDiffKernel3 k‖)`.
- **Formalized statements**:
  1. `Papers.arxiv_2607_26951.IsDiagByUnitary.analytic_svd_eq` and
     `Papers.arxiv_2607_26951.IsDiagByUnitary.isUnorderedSVD_analytic`
     (`Papers.arxiv_2607_26951.UnitaryDiagonalization`) establish Theorem 1's exact unpermuted
     factorization $G = (T^{\mathrm{H}} P) \mathrm{diag}(|\lambda_k|) T$ with unitary factors and
     rank count `Papers.arxiv_2607_26951.IsDiagByUnitary.card_norm_ne_zero_eq_rank` for arbitrary
     $\lambda$.
  2. `Papers.arxiv_2607_26951.IsDiagByUnitary.isSquareOrderedSVD_of_antitone` establishes that
     $(T^{\mathrm{H}} P, |\lambda|, T^{\mathrm{H}})$ satisfies the nonincreasing convention directly
     when $k \mapsto |\lambda_k|$ is antitone.
  3. `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_perm_isSquareOrderedSVD` (and its circulant
     specialization `Papers.arxiv_2607_26951.exists_perm_isSquareOrderedSVD_circulant`) proves
     unconditionally that for every $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$, there exists a
     permutation $\pi \in S_N$ whose unitary permutation matrix $P_\pi$ yields a square ordered SVD
     $G = (T^{\mathrm{H}} P P_\pi) \mathrm{diag}(|\lambda_{\pi(k)}|) (T^{\mathrm{H}} P_\pi)^{\mathrm{H}}$
     matching the ordered operator singular values of $G$.

## Source & Attribution

- **Title**: *A Spectral-Domain Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse Problems*
- **Author(s)**: Shengchang Chen
- **Copyright**: Copyright © 2026 Shengchang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26951 (`arXiv:2607.26951`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, theorem, equation, and remark on discretized linear inverse problems
$G m = d$ across Sections 1–7 of `arXiv:2607.26951v1` is formalized unconditionally in Lean with
standard axioms:

- **Sections 2–3**: rectangular and square singular value decompositions over $\mathbb{C}$,
  orthonormal column bases and rank identity, unitary matrices and unitary diagonalizability
  $G = T^{\mathrm{H}} \Lambda T$ (including equivalence with matrix normality `IsStarNormal G`),
  Theorem 1's analytical singular value decomposition $G = (T^{\mathrm{H}} P) |\Lambda| T$ in both
  unordered and permutation-sorted ordered forms, and Remark 1's phase-matrix necessity theorem and
  complex-spectrum witness.
- **Section 4**: exact spectral representation $G^+ = T^{\mathrm{H}} \Lambda^+ T$ of the
  Moore--Penrose generalized inverse `Matrix.pinv`, unit-norm amplification $|\lambda_k|^{-1}$ on
  small nonzero modes, construction of the spectral filter
  $q_\alpha(z) = \overline{z} / (|z|^2 + \alpha)$ and pseudo-inverse operator
  $G_\alpha^\# = T^{\mathrm{H}} Q_\alpha T$, Theorem 2's sharp $\ell^2$-operator stability bound
  $\|G_\alpha^\#\|_2 \le 1 / (2\sqrt{\alpha})$ (with exact attainment condition
  $\exists k, |\lambda_k| = \sqrt{\alpha}$), Theorem 2's consistency $\lim_{\alpha \to 0^+}
  G_\alpha^\# = G^+$ across all spectral components and in operator norm, and componentwise
  transform-domain solution filtering.
- **Section 5**: specialization to the discrete Fourier transform matrix `Matrix.dftMatrix N`,
  unitary DFT diagonalization of every complex circulant convolution matrix `Matrix.circulant c` and
  converse circulant characterization, frequency-domain deconvolution and circulant closure of both
  $(\mathrm{circulant}(c))^+$ and $G_\alpha^\#$, and concrete instantiation on the singular
  $3 \times 3$ first-difference circulant convolution matrix.
- **Section 1 (Eqs. (3)–(4)) & Section 6**: exact operator and solution equivalence
  $G_\alpha^\# = (G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}} =
  T^{\mathrm{H}} (|\Lambda|^2 + \alpha I)^{-1} \overline{\Lambda} T$ with zeroth-order Tikhonov
  regularization, invariance of $G_\alpha^\#$ across different unitary diagonalizations of $G$,
  unique global minimization of $\|G m - d\|_2^2 + \alpha \|m\|_2^2$, spectral formula for
  tolerance-truncated SVD `Matrix.truncSvdPinv`, and global continuity and strict attenuation of
  $q_\alpha$ versus threshold discontinuity of hard TSVD truncation.

Equation (1) in Section 1 ($d(x) = \int_D g(x, y) m(y)\,dy + n(x)$) appears solely as motivational
background prose introducing discretization to the finite-dimensional linear system $G m = d$ in
Equation (2).

## Module Mapping

| Source section (`arXiv:2607.26951v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Defs. 2.1–2.3, Eqs. (5)–(6)) & Section 3 (Theorem 1, Eqs. (7)–(11), Remarks 1–3) | `Papers.arxiv_2607_26951.UnitaryDiagonalization` | `Papers.arxiv_2607_26951.rectDiag`, `Papers.arxiv_2607_26951.IsOrderedSVD`, `Papers.arxiv_2607_26951.exists_isOrderedSVD`, `Papers.arxiv_2607_26951.unitaryColsBasis`, `Papers.arxiv_2607_26951.IsOrderedSVD.singularValues_eq`, `Papers.arxiv_2607_26951.IsOrderedSVD.card_ne_zero_eq_rank`, `Papers.arxiv_2607_26951.IsSquareOrderedSVD`, `Papers.arxiv_2607_26951.IsDiagByUnitary`, `Papers.arxiv_2607_26951.IsUnitarilyDiagonalizable`, `Papers.arxiv_2607_26951.isUnitarilyDiagonalizable_iff_isStarNormal`, `Papers.arxiv_2607_26951.spectralPhase`, `Papers.arxiv_2607_26951.spectralPhaseDiag`, `Papers.arxiv_2607_26951.spectralModDiag`, `Papers.arxiv_2607_26951.analyticLeftUnitary`, `Papers.arxiv_2607_26951.analyticRightUnitary`, `Papers.arxiv_2607_26951.IsUnorderedSVD`, `Papers.arxiv_2607_26951.IsDiagByUnitary.isUnorderedSVD_analytic`, `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_perm_isSquareOrderedSVD`, `Papers.arxiv_2607_26951.IsDiagByUnitary.eq_conjTranspose_mul_spectralModDiag_iff` |
| Section 4.1 (Eq. (12)) & Section 4.2 (Theorem 2, Eqs. (13)–(17)) | `Papers.arxiv_2607_26951.SpectralPseudoInverse` | `Papers.arxiv_2607_26951.spectralPinv`, `Papers.arxiv_2607_26951.spectralDiagPinv`, `Papers.arxiv_2607_26951.IsDiagByUnitary.pinv_eq`, `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_unit_norm_pinv_apply_eq_inv_norm`, `Papers.arxiv_2607_26951.spectralFilter`, `Papers.arxiv_2607_26951.spectralFilterDiag`, `Papers.arxiv_2607_26951.spectralPseudoInv`, `Papers.arxiv_2607_26951.div_sq_add_le_one_div_two_mul_sqrt`, `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv`, `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_le`, `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_iff`, `Papers.arxiv_2607_26951.tendsto_spectralFilter_of_ne_zero`, `Papers.arxiv_2607_26951.IsDiagByUnitary.l2_opNorm_spectralPseudoInv_sub_pinv`, `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_pinv`, `Papers.arxiv_2607_26951.mulVec_spectralPseudoInv_transform_apply` |
| Section 5 (Fourier transform & circulant case, Eq. (18)) | `Papers.arxiv_2607_26951.FourierCirculant` | `Papers.arxiv_2607_26951.circulantSpectrum`, `Papers.arxiv_2607_26951.circulant_eq_dftMatrix_conj`, `Papers.arxiv_2607_26951.isDiagByUnitary_circulant_dftMatrix`, `Papers.arxiv_2607_26951.exists_isDiagByUnitary_dftMatrix_iff_exists_circulant`, `Papers.arxiv_2607_26951.exists_perm_isSquareOrderedSVD_circulant`, `Papers.arxiv_2607_26951.pinv_circulant`, `Papers.arxiv_2607_26951.exists_circulant_eq_pinv`, `Papers.arxiv_2607_26951.spectralPseudoInv_dftMatrix_circulantSpectrum`, `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_dftMatrix_circulantSpectrum_le`, `Papers.arxiv_2607_26951.tendsto_spectralPseudoInv_dftMatrix_circulantSpectrum_pinv`, `Papers.arxiv_2607_26951.dftMatrix_mulVec_spectralPseudoInv_circulantSpectrum_apply`, `Papers.arxiv_2607_26951.exists_circulant_eq_spectralPseudoInv_dftMatrix_circulantSpectrum`, `Papers.arxiv_2607_26951.circulantDiffMatrix3`, `Papers.arxiv_2607_26951.circulantDiffMatrix3_joint_witness` |
| Section 1 (Eqs. (3)–(4)) & Section 6 (Tikhonov, TSVD & filtering, Eqs. (19)–(20)) | `Papers.arxiv_2607_26951.ClassicalEquivalence` | `Papers.arxiv_2607_26951.IsDiagByUnitary.conjTranspose_mul_self_add_smul_one_eq`, `Papers.arxiv_2607_26951.IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq`, `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_eq_conj_inv_mul_star`, `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_eq_tikhonovMatrix`, `Papers.arxiv_2607_26951.spectralPseudoInv_eq_of_isDiagByUnitary`, `Papers.arxiv_2607_26951.IsDiagByUnitary.isLeast_tikhonovObjective_spectralPseudoInv`, `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovObjective_eq_spectralPseudoInv_iff`, `Papers.arxiv_2607_26951.tsvdScalarFilter`, `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdPinv_eq`, `Papers.arxiv_2607_26951.continuous_spectralFilter`, `Papers.arxiv_2607_26951.spectralFilter_attenuation_bounds`, `Papers.arxiv_2607_26951.not_continuousAt_tsvdScalarFilter` |

## Statement Notes

See `## Formalization Notes` for a note on nonincreasing versus index-preserving singular values
between Definition 2.1 and Theorem 1, accompanied by the circulant-DFT witness
`Papers.arxiv_2607_26951.not_antitone_norm_circulantSpectrum_circulantDiffKernel3` and the unitary
permutation-sorted SVD theorem `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_perm_isSquareOrderedSVD`.
