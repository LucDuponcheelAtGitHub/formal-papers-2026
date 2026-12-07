# Approximations of Extremal Eigenspace and Orthonormal Polar Factor (`arXiv:2601.04479`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Ren-Cang Li, *Approximations of Extremal Eigenspace and Orthonormal Polar Factor*, `arXiv:2601.04479v1` (manuscript dated October 10, 2025; staged at `extreme2arXiv.tex`).

## Source & Attribution

- **Title**: *Approximations of extremal eigenspace and orthonormal polar factor*
- **Author(s)**: Ren-Cang Li
- **Copyright**: Copyright © 2026 Ren-Cang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04479 (`arXiv:2601.04479v1`, January 2026; LaTeX manuscript dated October 10, 2025); DOI: https://doi.org/10.1016/j.laa.2026.01.021; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Canonical Carriers

### Shared `PaperLib` Matrix Analysis Foundations

- `PaperLib/Analysis/Matrix/UnitaryStiefel.lean`:
  extension API for the canonical unitary-column Stiefel predicate `Matrix.IsUnitaryCols` (`Pᴴ * P = 1`, from `PaperLib.NumericalAnalysis.LinearAlgebra.Householder`): square unitary group equivalence, right-unitary gauge invariance, Euclidean isometry, column span, singular values, Frobenius norm, and orthogonal range-projection Pythagorean splitting.
- `PaperLib/Analysis/Matrix/StiefelPrincipalAngles.lean`:
  diagonal principal-angle and principal-sine matrices `Submodule.principalAngleDiag` and `Submodule.sinPrincipalAngleDiag`, spectral and Frobenius norm identities (`Submodule.directedProjectionGap` and `Submodule.sinThetaFrobenius`), Stiefel cross-Gram singular-value characterization of principal cosines and angles (`Matrix.principalAngles_range_eq_arccos_singularValues`), and projection-residual Frobenius sine identities.
- `PaperLib/Analysis/Matrix/OrthonormalPolar.lean`:
  rectangular von Neumann trace inequality (`Matrix.re_trace_conjTranspose_mul_le_sum_mul_singularValues`, `Matrix.norm_trace_conjTranspose_mul_le_sum_mul_singularValues`), domain-minimum singular value `Matrix.minSingularValue` API, rectangular orthonormal polar decomposition (`Matrix.IsOrthonormalPolarDecomp`, `Matrix.IsOrthonormalPolarFactor`, canonical `Matrix.polarFactor` from `PaperLib.Analysis.MatrixSign.PolarFactor`), existence/uniqueness iff full column rank, variational nuclear-norm trace maximization, and complex `2 × 2` witnesses.
- `PaperLib/Analysis/Matrix/PolarFrobeniusPerturbation.lean`:
  unitary Frobenius invariance, rectangular and square positive-semidefinite Sylvester Frobenius coercivity, Ren-Cang Li's unitary polar factor perturbation bounds (`Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub`), matrix Procrustes alignment (`Matrix.exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq`), and a complex `2 × 2` sharpness witness.
- `PaperLib/Analysis/Matrix/EigenspaceTracePerturbation.lean`:
  Hermitian midpoint spectral-shift norm (`Matrix.IsHermitian.l2_opNorm_sub_midpoint_smul_one`), general invariant-subspace Ritz-residual spectral-spread bound (`Matrix.IsHermitian.matrixFrobNorm_ritzResidual_le_spectralSpread_mul_sinThetaFrobenius`), Kovač-Striko–Veselić top-`k` eigenspace trace-gap inequality (`Matrix.IsHermitian.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub`), Procrustes frame-distance corollary, and a complex `2 × 2` bottom-eigenspace reversal witness.
- Existing carriers reused from `TauCeti` and `PaperLib`: `Matrix.IsUnitaryCols` (`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`), `Matrix.polarFactor` (`PaperLib.Analysis.MatrixSign.PolarFactor`), `Matrix.minSingularValue` (`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`), `TauCeti.finiteGrassmannian`, `TauCeti.finiteGrassmannian.ofOrthonormalCols`, `TauCeti.finiteGrassmannian.WithGap` (`gapDist`), and `TauCeti.finiteGrassmannian.WithChordal` (`chordalDist`).

### Paper Modules (`Papers/arxiv_2601_04479/`)

- `Papers/arxiv_2601_04479.lean`: Umbrella module re-exporting all three section modules.
- `Papers/arxiv_2601_04479/CanonicalAngles.lean`: Sections 1–2 (Stiefel manifold, Frobenius trace formula, canonical angles, spectral and Frobenius Grassmannian metrics, unitary invariance, complex Grassmannian witnesses, and Section 2 prose index-reversal disproof), all inside `namespace Papers.arxiv_2601_04479`.
- `Papers/arxiv_2601_04479/ExtremalEigenspace.lean`: Section 3 (top-`k` invariant eigenspaces, Ky Fan trace extremality, Theorem 3.1 two-sided Rayleigh–Ritz and canonical-angle bounds, Footnote 1 general invariant-subspace residual bounds, and complex `3 × 3` witness), all inside `namespace Papers.arxiv_2601_04479`.
- `Papers/arxiv_2601_04479/PolarFactor.lean`: Section 4 (rectangular von Neumann trace inequality, thin-SVD and polar-decomposition structure, Lemma 4.2 variational nuclear-norm characterization, Theorem 4.1(a)–(c) and Footnote 2 polar perturbation bounds, right-unitary gauge optimization and Corollary 4.1, and complex `3 × 2` witnesses), all inside `namespace Papers.arxiv_2601_04479`.

## Source-to-Lean Correspondence

Note on indexing: Mathlib/TauCeti index finite tuples over `0`-based `Fin n` / `Fin k` (`λ₀(H) ≥ ⋯ ≥ λ_{n - 1}(H)` via `Matrix.IsHermitian.eigenvalues₀`, `σ₀(B) ≥ ⋯ ≥ σ_{k - 1}(B)` via `LinearMap.singularValues`, and `θ₀ ≥ ⋯ ≥ θ_{k - 1}` via `Submodule.principalAngles`), corresponding `1`-to-`1` to the paper's `1`-based indices `1 ≤ i ≤ n` and `1 ≤ i ≤ k`.

| Source item (`extreme2arXiv.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §1 Eq. (1.1) (lines 297–302): $\mathrm{St}(k, n)$ | `Householder.lean` / `UnitaryStiefel.lean` | `Matrix.IsUnitaryCols`, `Matrix.isUnitaryCols_def`, `Matrix.isUnitaryCols_iff` |
| §1 Matrix $2$-norm & Frobenius trace formula (lines 313–315) | `CanonicalAngles.lean` | `Papers.arxiv_2601_04479.matrixFrobNorm_eq_sqrt_re_trace`, `Papers.arxiv_2601_04479.trace_conjTranspose_mul_self_eq_ofReal_matrixFrobNorm_sq` |
| §2 Canonical angles & $\Theta(\mathcal{X}, \mathcal{Y})$, $\sin \Theta(\mathcal{X}, \mathcal{Y})$ (lines 323–334) | `CanonicalAngles.lean` | `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols`, `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols_mem_Icc`, `Papers.arxiv_2601_04479.antitone_principalAngles_ofOrthonormalCols`, `Papers.arxiv_2601_04479.principalAngleDiag_self`, `Papers.arxiv_2601_04479.principalAngleDiag_comm`, `Papers.arxiv_2601_04479.sinPrincipalAngleDiag_comm`, `Papers.arxiv_2601_04479.complex_sinPrincipalAngleDiag_eq_diagonal_sin` |
| §2 Eq. (2.1) (line 337): $\mathrm{dist}_2(\mathcal{X}, \mathcal{Y}) = \|\sin \Theta(\mathcal{X}, \mathcal{Y})\|_2 = \sin \theta_1$ | `CanonicalAngles.lean` | `Papers.arxiv_2601_04479.gapDist_eq_l2_opNorm_sinPrincipalAngleDiag`, `Papers.arxiv_2601_04479.gapDist_eq_sin_principalAngles_zero`, `Papers.arxiv_2601_04479.dist_withGap_eq_l2_opNorm_sinPrincipalAngleDiag` |
| §2 Eq. (2.2) (line 338): $\mathrm{dist}_{\mathrm{F}}(\mathcal{X}, \mathcal{Y}) = \|\sin \Theta(\mathcal{X}, \mathcal{Y})\|_{\mathrm{F}} = (\sum_{i=1}^k \sin^2 \theta_i)^{1/2}$ | `CanonicalAngles.lean` | `Papers.arxiv_2601_04479.chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag`, `Papers.arxiv_2601_04479.chordalDist_eq_sqrt_sum_sin_principalAngles_sq`, `Papers.arxiv_2601_04479.dist_withChordal_eq_matrixFrobNorm_sinPrincipalAngleDiag`, `Papers.arxiv_2601_04479.dist_withGap_le_dist_withChordal_le_sqrt_mul` |
| §2 Unitary invariance on $\mathscr{G}_k(\mathbb{C}^n)$ (lines 340–344) | `CanonicalAngles.lean` | `Papers.arxiv_2601_04479.principalAngles_mapLinearIsometryEquiv_unitary`, `Papers.arxiv_2601_04479.dist_withGap_mapLinearIsometryEquiv_unitary`, `Papers.arxiv_2601_04479.dist_withChordal_mapLinearIsometryEquiv_unitary`, `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap`, `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal` |
| §3 Top-`k` eigenspace & Ky Fan trace principle (lines 356–367, 387) | `ExtremalEigenspace.lean` | `Papers.arxiv_2601_04479.IsTopEigenspace`, `Papers.arxiv_2601_04479.exists_isTopEigenspace`, `Papers.arxiv_2601_04479.IsTopEigenspace.unique_of_eigenvalues₀_lt`, `Papers.arxiv_2601_04479.isTopEigenspace_iff_eq_pointSpectralSubspace`, `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols`, `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_sub_nonneg` |
| §3 Theorem 3.1, Eq. (3.1) (lines 365–377) | `ExtremalEigenspace.lean` | `Papers.arxiv_2601_04479.ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub`, `Papers.arxiv_2601_04479.spectralSpread_pos_of_eigenvalues₀_gap_pos` |
| §3 Footnote 1 (lines 372–374): general $H$-invariant subspace residual bound | `ExtremalEigenspace.lean` | `Papers.arxiv_2601_04479.ritzResidual_le_spectralSpread_mul_sinPrincipalAngleDiag`, `Papers.arxiv_2601_04479.ritzResidual_div_spectralSpread_le_sinPrincipalAngleDiag` |
| §4 Lemma 4.1 (lines 470–475): von Neumann's trace inequality | `PolarFactor.lean` | `Papers.arxiv_2601_04479.norm_trace_conjTranspose_mul_le_sum_singularValues_complex` |
| §4 Polar decomposition & thin SVD prose (lines 478–485) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.exists_orthonormalPolarDecomp_and_unique_iff_rank_complex`, `Papers.arxiv_2601_04479.isOrthonormalPolarDecomp_of_thinSVD_complex`, `Papers.arxiv_2601_04479.exists_thinSVD_and_orthonormalPolarDecomp_complex` |
| §4 Lemma 4.2(a)–(c) (lines 491–503) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_le_matrixNuclearNorm_complex`, `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_polar_complex`, `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols_complex`, `Papers.arxiv_2601_04479.sSup_re_trace_isUnitaryCols_complex` |
| §4 Theorem 4.1(a), Eqs. (4.2)–(4.3) & Footnote 2 (lines 559–573) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_eps`, `Papers.arxiv_2601_04479.polarFactor_halfAngle_sin_le_half_eps_and_range_eq` |
| §4 Theorem 4.1(b), Eq. (4.4) (lines 574–578) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_of_posDef` |
| §4 Theorem 4.1(c), Eq. (4.5) (lines 579–583) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps_of_range_eq`, `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps` |
| §4 Right-unitary gauge optimization & Corollary 4.1, Eqs. (4.2′) & (4.4′) (lines 706–729) | `PolarFactor.lean` | `Papers.arxiv_2601_04479.polarFactor_right_isUnitaryCols_invariance`, `Papers.arxiv_2601_04479.isGreatest_re_trace_mul_isUnitaryCols_and_polarFactor`, `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps`, `Papers.arxiv_2601_04479.polarFactor_mul_polarFactor_sub_le_of_rank_eq` |
| Intended-domain complex non-vacuity witnesses & §2 prose disproof | `CanonicalAngles.lean`, `ExtremalEigenspace.lean`, `PolarFactor.lean` | `Papers.arxiv_2601_04479.exists_nontrivial_witness_three_two`, `Papers.arxiv_2601_04479.exists_strict_gapDist_lt_chordalDist_four_two`, `Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues`, `Papers.arxiv_2601_04479.extremal_eigenspace_complex_fin_three_witness`, `Papers.arxiv_2601_04479.polarFactor_main_complex_fin_three_witness`, `Papers.arxiv_2601_04479.polarFactor_same_range_complex_fin_three_witness` |

## Formalization Notes

All numbered lemmas, theorems, and corollaries hold verbatim as stated without adding repair hypotheses. Minor prose/proof typographical notes (including the Section 2 singular-value index reversal in lines 326–329 and its Lean disproof `Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues`) are documented below.

**Summary**: Every numbered theorem, lemma, and corollary in Ren-Cang Li, *Approximations of Extremal Eigenspace and Orthonormal Polar Factor* (`extreme2arXiv.tex`) — Theorem 3.1, Lemma 4.1, Lemma 4.2, Theorem 4.1, and Corollary 4.1 — is mathematically sound and formalized **verbatim with zero added repair hypotheses** (with $0 < k < n$ in Theorem 3.1 corresponding to $1$-based $\lambda_k(H) - \lambda_{k+1}(H) > 0$, and $0 < k$ in Theorem 4.1 and Corollary 4.1 corresponding to $1$-based $1 \le i \le k$ and $\sigma_{\min}(B) = \sigma_k(B) > 0$).

Section 1 records a prose singular-value index-ordering slip in Section 2 together with its compiling Lean disproof and repair, followed by two minor proof and notational typographical notes (`extreme2arXiv.tex`, `arXiv:2601.04479v1`).

---

### 1. Canonical-Angle Singular-Value Index Order in Section 2 Prose

1. **Exact source location**: `extreme2arXiv.tex`, Section 2, lines 325–329:
   > The canonical angles $\theta_1(\mathcal{X},\mathcal{Y})\ge\cdots\ge\theta_k(\mathcal{X},\mathcal{Y})$ between $\mathcal{X}$ and $\mathcal{Y}$ are defined as [Stewart & Sun 1990]
   > $$0\le\theta_i\equiv\theta_i(\mathcal{X},\mathcal{Y}):=\arccos \sigma_i(X^{\mathrm{H}}Y)\le\frac{\pi}{2} \quad\text{for $1\le i\le k$}.$$

2. **Mathematical explanation & counterexample**:
   Throughout the paper, singular values are ordered non-increasingly: $\sigma_1 \ge \sigma_2 \ge \cdots \ge \sigma_k$ (lines 463–466). Because $\arccos : [0, 1] \to [0, \pi / 2]$ is strictly decreasing (`Real.strictAntiOn_arccos`), the unreversed sequence $i \mapsto \arccos \sigma_i(X^{\mathrm{H}} Y)$ is **non-decreasing** ($\arccos \sigma_1 \le \cdots \le \arccos \sigma_k$), contradicting $\theta_1 \ge \cdots \ge \theta_k$ whenever $X^{\mathrm{H}} Y$ has two distinct singular values (for instance on $\mathrm{St}(2, 3) \subset \mathbb{C}^{3 \times 2}$ when $\sigma_1(X^{\mathrm{H}} Y) = 1$ and $\sigma_2(X^{\mathrm{H}} Y) = 0$, giving $\arccos \sigma_1 = 0 < \pi / 2 = \arccos \sigma_2$). Notice that Eq. (4.6) (line 593) and Eq. (2.1) (line 337, $\mathrm{dist}_2(\mathcal{X}, \mathcal{Y}) = \sin \theta_1$) rely on $\theta_1 \ge \cdots \ge \theta_k$ being the descending angles, which correspond to reversing the singular-value index:
   $$\theta_i(\mathcal{X}, \mathcal{Y}) = \arccos \sigma_{k + 1 - i}(X^{\mathrm{H}} Y) \qquad (1 \le i \le k).$$

3. **Compiling Lean disproof**:
   `Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues` in `Papers/arxiv_2601_04479/CanonicalAngles.lean` constructs explicit non-real matrices $X, Y \in \mathrm{St}(2, 3)$ (`X.IsUnitaryCols` and `Y.IsUnitaryCols` on `Matrix (Fin 3) (Fin 2) ℂ`) satisfying `¬ Antitone (fun i : Fin 2 ↦ Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i))`.

4. **Sharp repaired formula**:
   In `0`-based `Fin k` indexing, the descending canonical angles satisfy $\theta_i(\mathcal{X}, \mathcal{Y}) = \arccos \sigma_{k - 1 - i}(X^{\mathrm{H}} Y)$, proved in `Matrix.principalAngles_range_eq_arccos_singularValues` (`PaperLib/Analysis/Matrix/StiefelPrincipalAngles.lean`), `Papers.arxiv_2601_04479.antitone_arccos_singularValues_rev`, `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols`, and `Papers.arxiv_2601_04479.antitone_principalAngles_ofOrthonormalCols` (`Papers/arxiv_2601_04479/CanonicalAngles.lean`). With descending $\theta_1 \ge \cdots \ge \theta_k$, both metric identities Eq. (2.1) and Eq. (2.2) hold verbatim (`Papers.arxiv_2601_04479.gapDist_eq_sin_principalAngles_zero`, `Papers.arxiv_2601_04479.chordalDist_eq_sqrt_sum_sin_principalAngles_sq`).

---

### Minor Proof & Notational Typos (Theorem Statements Unaffected)

1. **Proof-Internal Typo in Eq. (4.10) (lines 638–641)**:
   Line 638 defines $\widetilde{P} = P_* Q^{\mathrm{H}}$ for $Q \in \mathrm{St}(k, k)$ and line 640 writes $\|P_* - \widetilde{P}\|_{\mathrm{F}}^2 = \sum_{i=1}^k 4 \sin^2(\theta_i / 2) \le 2\eta / \sigma_{\min}(B)$. As lines 649–655 confirm, $\|\widetilde{P} - P_*\|_{\mathrm{F}} = \|I_k - Q\|_{\mathrm{F}}$, whereas the Procrustes-aligned factor difference satisfying the half-angle identity is $\|P - \widetilde{P}\|_{\mathrm{F}}^2 = \sum_{i=1}^k 4 \sin^2(\theta_i / 2)$ (`Matrix.exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq` in `PaperLib/Analysis/Matrix/PolarFrobeniusPerturbation.lean`). The theorem statement Theorem 4.1(b), Eq. (4.4), is unaffected and holds verbatim (`Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_of_posDef` in `Papers/arxiv_2601_04479/PolarFactor.lean`).

2. **Singular-Value Ordering Typo in Section 4 Prose (line 465)**:
   Line 465 prints $\sigma_1(B) \ge \sigma_1(B) \ge \cdots \sigma_k(B)$ instead of $\sigma_1(B) \ge \sigma_2(B) \ge \cdots \ge \sigma_k(B)$ (`LinearMap.singularValues_antitone`).
