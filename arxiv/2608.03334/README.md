# Nearly invariant subspaces and weighted dual truncated Toeplitz operators (`arXiv:2608.03334v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sudip Ranjan Bhuia, *"Nearly invariant subspaces and weighted dual truncated Toeplitz operators"* (`arXiv:2608.03334v1`, math.FA, 2026).

## Formalization Notes

The following mathematical issue was identified while formalizing Sudip Ranjan Bhuia, *"Nearly invariant subspaces and weighted dual truncated Toeplitz operators"* (`arXiv:2608.03334v1`), and resolved via an adjusted formulation together with a formal counterexample to the literal wording.

### 1. Omitted $S$-invariant branch $\mathcal{M} = h H^2$ in Theorem 2.1

- **Source location**: Theorem 2.1 (`main.tex:235–248`, `arXiv:2608.03334v1`).
- **Original statement**: Theorem 2.1 states that for every nonzero proper closed nearly $S^*$-invariant subspace $\mathcal{M} \subsetneq H^2$, there exists an inner function $u$ with $u(0) = 0$ and a unique extremal function $h \in \mathcal{M}$ such that $\mathcal{M} = h \mathcal{K}_u$ with $\|hk\|_2 = \|k\|_2$ for all $k \in \mathcal{K}_u$.
- **Mathematical issue**: When $\mathcal{M} \subsetneq H^2$ is also $S$-invariant (that is, $\mathcal{M} = \theta H^2$ for a nonconstant inner function $\theta$ with $\theta(0) > 0$), $\mathcal{M}$ is nonzero, proper, closed, and nearly $S^*$-invariant, with extremal function $h = \theta$, yet $\mathcal{M} = h H^2$ rather than $h \mathcal{K}_u$ for an inner function $u$ with $u(0) = 0$ (no inner function $u$ satisfies $\mathcal{K}_u = H^2$, because $u \in u H^2 \setminus \{0\}$). In Hitt's original classification (1988), nonzero closed nearly $S^*$-invariant subspaces of $H^2$ split into the $S$-invariant case $\mathcal{M} = h H^2$ ($h$ inner) and the non-$S$-invariant case $\mathcal{M} = h \mathcal{K}_u$ ($u$ inner, $u(0) = 0$).
- **Formalized counterexample**: `Papers.arxiv_2608_03334.hitt_literal_counterexample` (`Papers/arxiv_2608_03334/HittTheorem.lean`), taking the Blaschke factor $\theta(z) = \frac{1/2 - z}{1 - z/2}$ ($\theta(0) = 1/2 > 0$) and $\mathcal{M} = \theta H^2$.
- **Formalization**: `Papers.arxiv_2608_03334.hitt_theorem` (`Papers/arxiv_2608_03334/HittTheorem.lean`), which proves under the exact hypotheses of Theorem 2.1 that there exists a unique extremal function $h \in \mathcal{M}$ such that either $\mathcal{M} = h H^2$ (`IsIsometricMultiplier h ⊤ M`) or there exists an inner function $u$ with $u(0) = 0$ and $\mathcal{M} = h \mathcal{K}_u$ (`IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M`). All downstream results in Sections 2–5 are formalized cleanly on the model-space branch $\mathcal{M} = h \mathcal{K}_u$.

## Source & Attribution

- **Title**: *Nearly invariant subspaces and weighted dual truncated Toeplitz operators*
- **Author(s)**: Sudip Ranjan Bhuia
- **Copyright**: Copyright © 2026 Sudip Ranjan Bhuia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03334 (`arXiv:2608.03334v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in `main.tex` (`arXiv:2608.03334v1`), built directly on the canonical Hardy space $H^2(\mathbb{T})$, Toeplitz/Hankel operators, model spaces $\mathcal{K}_u$, and Hilbert conjugations in `TauCeti` and `PaperLib`:

- **Section 2 (Preliminaries & Hitt's Theorem)**: Nearly $S^*$-invariant subspaces, extremal functions, isometric multipliers $\mathcal{M} = h \mathcal{K}_u$, the canonical Hitt unitary $V : \mathcal{K}_u \simeqₗᵢ[ℂ] \mathcal{M}$, a counterexample (`hitt_literal_counterexample`) and sharp dichotomy repair (`hitt_theorem`) for Theorem 2.1 (see [Formalization Notes](#formalization-notes)), the extremal supremum identity (2.6), the orthogonal projection $P_{\mathcal{M}} = V P_u V^*$ (Lemma 2.3), and the reproducing kernel Hilbert space structure on $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ (Lemma 2.4).
- **Section 3 (Weighted Dual Truncated Toeplitz Operators)**: Definition of $D_\varphi^{\mathcal{M}} = P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}^\perp}$, boundedness $\|D_\varphi^{\mathcal{M}}\| = \|\varphi\|_\infty$ (Theorem 3.4), compactness characterization $D_\varphi^{\mathcal{M}}$ compact $\iff \varphi = 0$ (Theorem 3.5), unitary equivalence with classical $D_\varphi$ and inner-multiplier rigidity (Theorem 3.6), complex symmetry with respect to the twisted conjugation $J_{\mathcal{M}}$ (Definition 3.8, Lemma 3.10, Theorem 3.11), $2 \times 2$ block matrix decompositions on $L^2(\mathbb{T}) = \mathcal{M} \oplus \mathcal{M}^\perp$ and $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ (Proposition 3.13, Theorem 3.14, Theorem 3.16).
- **Section 4 (Algebraic Relations & Zero Products)**: Weighted truncated Hankel operators $H_\varphi^{\mathcal{M}}$, the semi-commutator identity (Proposition 4.2), defect operator identities (Theorem 4.3, Corollary 4.4), strong shift-Hankel vanishing $\lim_{n \to \infty} \|H_\alpha S^n f\| = 0$ (Lemma 4.5), Ding–Sang's classical zero-product theorem, and the weighted zero-product theorem $D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} = 0 \iff \varphi = 0 \lor \psi = 0$ (Theorem 4.6).
- **Section 5 (Generalized Dual Shift)**: Rank-two commutators $[P_{\mathcal{M}}, M_z]$ and $[M_z, P_{\mathcal{M}}]$ (Lemma 5.1), rank-four shift defect formula for $S_{\mathcal{M}^\perp}^* D_\varphi^{\mathcal{M}} S_{\mathcal{M}^\perp} - D_\varphi^{\mathcal{M}}$ (Theorem 5.2), explicit rank-two perturbation formula for $S_{\mathcal{M}^\perp} f = zf - \langle f, \dots \rangle \dots$ (Proposition 5.3), specialization to $h \equiv 1$, and an unconditional non-inner non-vacuity witness (`exists_nonInner_nearlyInvariant_witness`) constructed from $h(z) = (1 + z)/\sqrt{2}$ and $u(z) = z$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_03334.lean` | Public root umbrella importing all modules below |
| `Papers/arxiv_2608_03334/Defs.lean` | Canonical Hardy/model-space carriers, `IsNearlyBackwardShiftInvariant`, `IsExtremalFunction`, `IsIsometricMultiplier`, `hittUnitary`, `hittIsometry`, `dualToeplitz`, `weightedDTTO` ($D_\varphi^{\mathcal{M}}$), `weightedCompression` ($A_\varphi^{\mathcal{M}}$), `weightedBigHankel` ($B_\varphi^{\mathcal{M}}$), `weightedHankel` ($H_\varphi^{\mathcal{M}}$), `defectCompression` ($T_\varphi^{\mathcal{N}}$), `generalizedDualShift` ($S_{\mathcal{M}^\perp}$) |
| `Papers/arxiv_2608_03334/HittTheorem.lean` | Extremal uniqueness (`hitt_extremal_unique`), extremal supremum (`hitt_extremal_sup_eq`), counterexample to literal Theorem 2.1 (`hitt_literal_counterexample`), sharp repaired Hitt's theorem (`hitt_theorem`), and Remark 2.2 (`remark_one_mem_modelSpace_of_eval_zero`) |
| `Papers/arxiv_2608_03334/ProjAndRKHS.lean` | Orthogonal projection formula (Lemma 2.3, `proj_eq_hittIsometry_comp_adjoint`), Remark 3.3 ($h \in H^\infty$), co-analytic and harmonic extensions on $\mathbb{D}$, and RKHS reproducing kernels for $\mathcal{N}$ and $\mathcal{M}^\perp$ (Lemma 2.4, `inner_complementKernel`, `harmonicExt_complementKernel`) |
| `Papers/arxiv_2608_03334/BoundedCompactRigidity.lean` | Boundedness (Theorem 3.4, `norm_weightedDTTO`), compactness (Theorem 3.5, `isCompactOperator_weightedDTTO_iff`), unitary equivalence and inner-multiplier rigidity (Theorem 3.6, `rigidity_unitary_iff_isInner`, `rigidity_intertwining`), conjugation $J_{\mathcal{M}}$ (Definition 3.8, Lemma 3.10), and $C$-symmetry of $D_\varphi^{\mathcal{M}}$ (Theorem 3.11, `weightedDTTO_isComplexSymmetric`) |
| `Papers/arxiv_2608_03334/BlockAndZeroProduct.lean` | Block multiplication matrix on $L^2(\mathbb{T}) = \mathcal{M} \oplus \mathcal{M}^\perp$ (Proposition 3.13, `prop_block_matrix`), algebraic block identities (Theorem 3.14, `block_relation_one`–`four`), $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ block matrix (Theorem 3.16, `thm_N_Hminus_block`), semi-commutator (Proposition 4.2, `weighted_semicommutator`), defect formulas (Theorem 4.3, Corollary 4.4), strong Hankel-shift vanishing (Lemma 4.5, `tendsto_norm_hankel_hardyShift_pow`), and zero-product theorem (Theorem 4.6, `weightedDTTO_comp_eq_zero_iff`) |
| `Papers/arxiv_2608_03334/GeneralizedDualShift.lean` | Commutators $[P_{\mathcal{M}}, M_z]$ and $[M_z, P_{\mathcal{M}}]$ (Lemma 5.1, `commutator_starProjection_shift`, `commutator_shift_starProjection`), shift defect $S_{\mathcal{M}^\perp}^* D_\varphi^{\mathcal{M}} S_{\mathcal{M}^\perp} - D_\varphi^{\mathcal{M}}$ (Theorem 5.2, `shift_defect_eq`, `finrank_range_shift_defect_le_four`), generalized dual shift formula (Proposition 5.3, `generalizedDualShift_action`, `generalizedDualShift_sub_shift_eq`), specialization $h \equiv 1$ (`classicalDualShift_action_of_eval_zero`), and non-inner witness (`exists_nonInner_nearlyInvariant_witness`) |

## Statement Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2608_03334`) |
|:--- |:--- |
| Section 2, nearly $S^*$-invariant subspace (`main.tex:233`) | `IsNearlyBackwardShiftInvariant` |
| Theorem 2.1 (`main.tex:235–248`) | `hitt_literal_counterexample` (counterexample to literal wording) & `hitt_theorem` (sharp dichotomy repair; see [Formalization Notes](#formalization-notes)) |
| Equation (2.6) (`main.tex:251–253`) | `IsExtremalFunction`, `hitt_extremal_unique`, `hitt_extremal_sup_eq` |
| Remark 2.2 (`main.tex:255–265`) | `remark_one_mem_modelSpace_of_eval_zero` |
| Lemma 2.3 (`main.tex:323–360`) | `proj_eq_hittIsometry_comp_adjoint`, `diskFunction_adjoint_hittIsometry_apply` |
| Lemma 2.4 (`main.tex:450–498`) | `coanalyticExt`, `harmonicExt`, `harmonicExt_injective`, `defectKernel`, `complementKernel`, `inner_complementKernel`, `harmonicExt_complementKernel` |
| Definition 3.1 (`main.tex:664–676`) | `weightedDTTO` |
| Remark 3.2 (`main.tex:678–712`) | `hittUnitary`, `hittIsometry`, `weightedCompression_eq_comp_starProjection` |
| Remark 3.3 (`main.tex:714–732`) | `coe_weightedDTTO_apply_of_mem_hardyMultiplierAlgebra` |
| Theorem 3.4 (`main.tex:761–766`) | `norm_weightedDTTO` |
| Theorem 3.5 (`main.tex:829–832`) | `isCompactOperator_weightedDTTO_iff` |
| Theorem 3.6 (`main.tex:870–908`) | `rigidityUnitary`, `rigidity_unitary_iff_isInner`, `rigidity_intertwining`, `rigidity_intertwining_of_ae` |
| Definition 3.8 & Remark 3.9 (`main.tex:1065–1103`) | `twistWeight`, `ae_norm_twistWeight_eq_one`, `twistedConjugation` |
| Lemma 3.10 (`main.tex:1105–1108`) | `twistedConjugation_mapsTo_ambientSubspace`, `twistedConjugation_mapsTo_orthogonal`, `complementConjugation` |
| Theorem 3.11 (`main.tex:1157–1167`) | `weightedDTTO_isSymmetric`, `weightedDTTO_isComplexSymmetric` |
| Definition 3.12 (`main.tex:1283–1300`) | `weightedBigHankel` |
| Proposition 3.13 (`main.tex:1302–1320`) | `ambientDecomp`, `prop_block_matrix` |
| Theorem 3.14 & Remark 3.15 (`main.tex:1364–1490`) | `block_relation_one_ambient`, `block_relation_one`, `block_relation_two`, `block_relation_three`, `block_relation_four` |
| Theorem 3.16 (`main.tex:1502–1530`) | `complementDecomp`, `thm_N_Hminus_block` |
| Definition 4.1 (`main.tex:1587–1604`) | `weightedHankel` |
| Proposition 4.2 (`main.tex:1606–1615`) | `weighted_semicommutator` |
| Theorem 4.3 (`main.tex:1658–1676`) | `weightedDTTO_defect_right`, `weightedDTTO_defect_left` |
| Corollary 4.4 (`main.tex:1756–1777`) | `weightedDTTO_defect_unimodular` |
| Lemma 4.5 (`main.tex:1781–1787`) | `tendsto_norm_hankel_hardyShift_pow` |
| Theorem 4.6 (`main.tex:1820–1835`) | `classicalDTTO_comp_eq_zero_iff`, `weightedDTTO_comp_eq_zero_iff` |
| Lemma 5.1 (`main.tex:2065–2087`) | `commutator_starProjection_shift`, `commutator_shift_starProjection`, `finrank_range_commutator_starProjection_shift_le_two` |
| Theorem 5.2 (`main.tex:2148–2182`) | `shiftDefectDelta1`, `shiftDefectDelta2`, `shift_defect_eq`, `finrank_range_shift_defect_le_four` |
| Proposition 5.3 & Remark 5.4 (`main.tex:2304–2399`) | `generalizedDualShift_action`, `generalizedDualShift_sub_shift_eq`, `classicalDualShift_action_of_eval_zero` |
| Standing-hypothesis non-vacuity witness | `exists_nonInner_nearlyInvariant_witness` |
