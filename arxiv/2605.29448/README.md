# Formalization of `arXiv:2605.29448v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral Functions* (`arXiv:2605.29448v2`).

## Source & Attribution

- **Title**: *How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral Functions*
- **Author(s)**: Jeff A. Bilmes, Gantavya Bhatt, Arnav M. Das
- **Copyright**: Copyright © 2026 Jeff A. Bilmes, Gantavya Bhatt, Arnav M. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29448 (`arXiv:2605.29448v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and supporting construction in Sections 2–3 and Appendices B, D, E, F, G, H, and J of `arXiv:2605.29448v2` (`neurips_2026_flat.tex`) is formalized inside `namespace Papers.arxiv_2605_29448`.

Four minor statement and typographical discrepancies in `arXiv:2605.29448v2` are each formally disproved as literally printed and proved in their mathematically sharp repaired forms; all downstream theorems hold and are proved. See [Formalization Notes](#formalization-notes) for details.

**Expository and experimental sections**: Section 1 (introduction), Section 4 (ImageNet empirical evaluation), Section 5 (conclusions), Appendix A (table of contents), Appendix C (literature review on data appraisal and coreset selection), Appendix I (empirical wall-clock timing comparisons between secular updates and oracle evaluation), Appendices K–M (additional ImageNet, categorical coverage, and compute-budget experiments and plots), and Appendix N (limitations and future work) are expository or empirical and contain no additional formal theorem statements.

## Module Map

All modules are re-exported by [`Papers/arxiv_2605_29448.lean`](Papers/arxiv_2605_29448/).

| Module | Paper Sections | Key Declarations (`Papers.arxiv_2605_29448`) |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2605_29448/Defs.lean) | Sec. 3, App. B, E, F | `principalSubmatrix`, `rowSubmatrix`, `outerGram`, `matrixSpectralFun`, `outerMatrixSpectralFun`, `outerMatrixSpectralFun_eq_matrixSpectralFun`, `IsMatrixMonotoneOn`, `IsWeaklyMatrixMonotoneOn`, `loewnerMatrix`, `IsWeaklyDRSubmodular`, `logVendiScore`, `vendiScore`, `renyiVendiScore`, `xi1`–`xi4`, `phi1`–`phi3` |
| [`ScalingLaws.lean`](Papers/arxiv_2605_29448/ScalingLaws.lean) | Sec. 2, App. D | `isSubmodular_comp_card_of_concaveOn`, `chinchillaValue_submodular_of_nonempty_inter`, `chinchillaValue_zero_submodular_of_nonempty_inter`, `chinchillaValueShifted_isSubmodular`, `chinchillaValueShifted_zero_isSubmodular` (Lemma 2.1), `clusterValue_isSubmodular` (Corollary 2.1), `epochScalingValue_submodular_of_nonempty_inter`, `epochScalingValueShifted_isSubmodular` (Theorem 2.1) |
| [`LoewnerTheorem.lean`](Papers/arxiv_2605_29448/LoewnerTheorem.lean) | App. F | `loewners_theorem_forward`, `loewners_theorem_converse`, `loewners_theorem_iff`, `loewners_theorem_iff_differentiableOn` (Theorem F.1) |
| [`RankOneSecular.lean`](Papers/arxiv_2605_29448/RankOneSecular.lean) | App. G, App. H.1 | `householder_basic_properties`, `householder_conj_diagonal`, `householder_diag_literal_disproof`, `multiplicityBlock_spectral_invariance`, `factored_symm_of_range`, `rankOne_eigenpair_correspondence`, `secularFun`, `det_rankOne_sub_mul_one_eq_secular`, `rankOne_eigenvalue_updates` (Theorem H.1) |
| [`RankOneUpdates.lean`](Papers/arxiv_2605_29448/RankOneUpdates.lean) | App. H.1, H.3–H.5 | `secularFun_reduced_of_partition`, `demmel_lemma_5_2` (Theorem H.2), `loewner_inverse_eigenvalue_formula` (Theorem H.3), `liftedEigenvectorMat_spectral`, `caseB_rankPreserving_update`, `caseB_rankIncreasing_update`, `downdate_sign_flip`, `downdate_rank_drop_reduction`, `rankK_sequential_fold`, `rankK_secular_literal_disproof`, `rankK_secular_det_repaired` |
| [`SpectralSubmodularity.lean`](Papers/arxiv_2605_29448/SpectralSubmodularity.lean) | Sec. 3.1, App. E | `isSubmodular_matrixSpectralFun`, `isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun`, `matrix_spectral_submodular_iff`, `matrixSpectralSubmodular_literal_disproof` (Theorem 3.1), `isSubmodular_matrixSpectralFun_xi1`–`xi4`, `isSubmodular_matrixSpectralFun_affineComb` (Theorem 3.2), `logVendiScore_isSubmodular` (Theorem 3.3), `renyiVendiScore_one_eq_exp_logVendiScore`, `renyiVendiScore_zero_eq_card_pos_eigenvalues`, `renyiVendiScore_two_eq_inv_trace_sq`, `scaledRowNormalized_densityMatrix_vendi_nonneg`, `logVendiScore_normalized_isPolymatroidFn` |
| [`WeakMatrixMonotone.lean`](Papers/arxiv_2605_29448/WeakMatrixMonotone.lean) | Sec. 3.2, App. B, F | `weaklyDR_implies_submodularity_ratio` (Theorem B.1), `greedy_approx_of_weaklyDRSubmodular`, `weaklyDRSubmodular_outerMatrixSpectralFun` (Theorem 3.4), `weaklyDRSubmodular_matrixSpectralFun` (Corollary 3.1), `weaklyDRSubmodular_matrixSpectralFun_nonvacuous` |
| [`WeakSubmodularity.lean`](Papers/arxiv_2605_29448/WeakSubmodularity.lean) | Sec. 3.2, App. F | `not_isMatrixMonotoneOn_neg_deriv_phi1`, `not_isMatrixMonotoneOn_neg_deriv_phi2`, `not_isMatrixMonotoneOn_neg_deriv_phi3`, `not_forall_isSubmodular_matrixSpectralFun_phi1`, `not_forall_isSubmodular_matrixSpectralFun_phi2`, `not_forall_isSubmodular_matrixSpectralFun_phi3` (Lemma 3.1), `bound_on_weakly_literal_disproof`, `bound_on_weakly_repaired` (Lemma F.1), `weaklyDRSubmodular_matrixSpectralFun_phi1_norm`, `weaklyDRSubmodular_matrixSpectralFun_phi1`, `weaklyDRSubmodular_matrixSpectralFun_phi2`, `weaklyDRSubmodular_matrixSpectralFun_phi3` (Lemma 3.2) |
| [`QuantumEntropy.lean`](Papers/arxiv_2605_29448/QuantumEntropy.lean) | Sec. 3.1, App. J | `subsetPartialTrace`, `isDensityMatrix_subsetPartialTrace`, `quantumEntropySetFn_isSubmodular`, `quantumEntropySetFn_tripartite_ssa`, `not_monotone_quantumEntropySetFn_bellDensityMatrix`, `not_isSubmodular_sqrtPartialTraceFun`, `isMatrixMonotoneOn_neg_deriv_sqrt`, `matrixSpectralFun_sqrt_diagonal_modular`, `matrixSpectralFun_monotone_of_monotoneOn_Icc`, `matrixSpectralFun_monotone_of_monotoneOn_Ici` |

## Upstream Carriers & Foundations

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.IsHermitian.cfc`, `Matrix.IsDensityMatrix`, `Matrix.PosSemidef.vonNeumannEntropy_strong_subadditivity`, `Matrix.householder`, `Matrix.rankOneAddEig`, `Matrix.existsUnique_rankOneSub_eig`, `IsSubmodular`, and `Optimization.IsWeaklySubmodular`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_29448'
lake exe axioms --module 'Papers.arxiv_2605_29448'
```

## Formalization Notes

This section records four minor statement and typographical discrepancies identified in the compiled LaTeX source `neurips_2026_flat.tex` of `arXiv:2605.29448v2` (Jeff A. Bilmes, Gantavya Bhatt, and Arnav M. Das, *How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral Functions*). Each item is disproved as literally printed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and proved in its repaired form; all downstream results in the paper hold and are formally proved.

---

### 1. Non-negativity Lower Bound on $-\phi'(A)$ in Theorem 3.1

- **Location**: Theorem 3.1, `neurips_2026_flat.tex:805–807` (`arXiv:2605.29448v2`).
- **Discrepancy**: The statement defines matrix monotonicity of $-\phi'$ as "$0 \preceq -\phi'(A) \preceq -\phi'(B)$ for all $0 \preceq A \preceq B$." Including the lower bound $0 \preceq -\phi'(A)$ requires $\phi'(x) \le 0$ on $[0, \infty)$, which excludes every strictly increasing spectral function—including the paper's own primary examples $\xi_1, \dots, \xi_4$ in Theorem 3.2 (for instance, $\xi_2(x) = \log(1 + x)$ has $-\xi_2'(1) = -1/2 < 0$).
- **Formal disproof**: `Papers.arxiv_2605_29448.matrixSpectralSubmodular_literal_disproof` (`SpectralSubmodularity.lean`), instantiated with $\phi = \xi_2(\cdot; 1) = \log(1 + \cdot)$ on the $1 \times 1$ identity matrix $A = B = I_1$.
- **Repair**: Drop the spurious $0 \preceq$ bound so matrix monotonicity of $-\phi'$ is the standard Loewner condition $-\phi'(A) \preceq -\phi'(B)$ whenever $0 \preceq A \preceq B$. Both directions of Theorem 3.1 hold unconditionally and are proved in `Papers.arxiv_2605_29448.isSubmodular_matrixSpectralFun`, `Papers.arxiv_2605_29448.isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun`, and `Papers.arxiv_2605_29448.matrix_spectral_submodular_iff`.

---

### 2. Reversed Inequality Direction for $\zeta$ in Lemma F.1 and Proof of Lemma 3.2

- **Location**: Lemma F.1, `neurips_2026_flat.tex:2798, 2821–2824`, and the applications in the proof of Lemma 3.2, `neurips_2026_flat.tex:2863, 2877, 2884, 2893` (`arXiv:2605.29448v2`).
- **Discrepancy**: From the valid operator inequality $g(B_X) \succeq (g(\varrho_V)/g(0))\, g(B_Y)$ (where $g = \phi' \ge 0$ and $\varrho_V = \varrho(B_V)$), the text concludes that $g(B_X) \succeq \zeta\, g(B_Y)$ and $f(X) = \operatorname{tr}(\phi(B_X))$ is $\zeta$-weakly DR submodular "for $\zeta \ge \phi'(\varrho_V)/\phi'(0)$." Because multiplying a positive semidefinite matrix by a larger scalar increases it in the Loewner order, the inequality holds for every $0 \le \zeta \le \phi'(\varrho_V)/\phi'(0)$ (meaning the supremum of valid constants is at least $\phi'(\varrho_V)/\phi'(0)$), whereas larger values of $\zeta$—including $\zeta = 1$—can violate $\zeta$-weak DR submodularity.
- **Formal disproof**: `Papers.arxiv_2605_29448.bound_on_weakly_literal_disproof` (`WeakSubmodularity.lean`), constructing an explicit $5 \times 5$ PSD Gram matrix with $\phi = \phi_2(x) = 1 - e^{-x}$ where $\zeta = 1 \ge \phi_2'(\varrho_V)/\phi_2'(0)$ fails $1$-weak DR submodularity (i.e., submodularity).
- **Repair**: Replace $\zeta \ge \phi'(\varrho_V)/\phi'(0)$ with $0 \le \zeta \le \phi'(\varrho_V)/\phi'(0)$ (equivalently, $\phi'(\varrho_V)/\phi'(0)$ is a valid weak DR submodularity constant and lower bound on the optimal constant $\zeta^\star$). Proved in `Papers.arxiv_2605_29448.bound_on_weakly_repaired` and `Papers.arxiv_2605_29448.bound_on_weakly_repaired_of_contDiffOn`, with all three families of Lemma 3.2 proved in `Papers.arxiv_2605_29448.weaklyDRSubmodular_matrixSpectralFun_phi1_norm`, `Papers.arxiv_2605_29448.weaklyDRSubmodular_matrixSpectralFun_phi1`, `Papers.arxiv_2605_29448.weaklyDRSubmodular_matrixSpectralFun_phi2`, and `Papers.arxiv_2605_29448.weaklyDRSubmodular_matrixSpectralFun_phi3`.

---

### 3. Leading Term in Householder Congruence of a Diagonal Matrix (Appendix G.2)

- **Location**: Appendix G.2, `neurips_2026_flat.tex:3021–3026` (`arXiv:2605.29448v2`).
- **Discrepancy**: In the expansion of $H^T D H$ for a Householder reflector $H = I - 2 u u^T / (u^T u)$ and diagonal matrix $D$, line 3018 correctly writes $D - 2 D \frac{u u^T}{u^T u} - 2 \frac{u u^T}{u^T u} D + 4 \frac{u u^T}{u^T u} D \frac{u u^T}{u^T u}$, but lines 3021 and 3024 misprint the leading term $D$ as $I$.
- **Formal disproof**: `Papers.arxiv_2605_29448.householder_diag_literal_disproof` (`RankOneSecular.lean`), using $D = 2 I_2$ and $u = (1, 0)^T \in \mathbb{R}^2$.
- **Repair**: Restore the leading term $D$, giving $H^T D H = D - \frac{2}{u^T u} u_d u^T - \frac{2}{u^T u} u u_d^T + \frac{4 c}{(u^T u)^2} u u^T$ where $u_d = D u$ and $c = u^T D u$. Proved in `Papers.arxiv_2605_29448.householder_conj_diagonal`.

---

### 4. Omitted Scalar Factor $\rho$ in Rank-$k$ Secular Determinant (Appendix H.5)

- **Location**: Appendix H.5, `neurips_2026_flat.tex:5013, 5017` (`arXiv:2605.29448v2`).
- **Discrepancy**: For a rank-$k$ update $\Lambda + \rho V V^T$, the determinant factorization and rank-$k$ secular equation print $\det(\Lambda + \rho V V^T - \mu I) = \det(\Lambda - \mu I)\det(I_k + V^T (\Lambda - \mu I)^{-1} V)$ and $f_k(\mu) = \det(I_k + V^T (\Lambda - \mu I)^{-1} V)$, omitting the scalar factor $\rho$ inside the $k \times k$ determinant.
- **Formal disproof**: `Papers.arxiv_2605_29448.rankK_secular_literal_disproof` (`RankOneUpdates.lean`), instantiated at $\rho = 2$, $\Lambda = I_2$, $V = I_2$, $\mu = 0$, where $\det(\Lambda + \rho V V^T - \mu I) = 9 \ne 4 = \det(\Lambda - \mu I)\det(I_2 + V^T (\Lambda - \mu I)^{-1} V)$.
- **Repair**: Restore the factor $\rho$ via Sylvester's determinant identity: $\det(\Lambda + \rho V V^T - \mu I) = \det(\Lambda - \mu I)\det(I_k + \rho V^T (\Lambda - \mu I)^{-1} V)$ whenever $\mu \notin \{\lambda_i\}$. Proved in `Papers.arxiv_2605_29448.rankK_secular_det_repaired`.
