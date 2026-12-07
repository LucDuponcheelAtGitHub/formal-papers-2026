# Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger System in $\mathbb{R}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yujin Guo, Yong Luo, and Juncheng Wei**, *"Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger System in $\mathbb{R}$"*, `arXiv:2606.16544v1` (`v1`, submitted 2026-06-15).

## Source & Attribution

- **Title**: *Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger System in ${\mathbb R}$*
- **Author(s)**: Yujin Guo, Yong Luo, Juncheng Wei
- **Copyright**: Copyright © 2026 Yujin Guo, Yong Luo, Juncheng Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16544 (`arXiv:2606.16544v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and mathematical remark of `arXiv:2606.16544v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, zero conditional open-conjecture hypotheses, and zero omitted sections. All declarations reside under `namespace Papers.arxiv_2606_16544` and are exported via [`Papers/arxiv_2606_16544.lean`](Papers/arxiv_2606_16544/).

The PDE system

$$-u_i'' - 2\left(\sum_{j=1}^N u_j^2\right) u_i = \mu_i u_i \quad \text{in } \mathbb{R}, \qquad i = 1, \dots, N,$$

and its linearized operator $\mathcal{L}_U$ are formulated directly on the whole-line Sobolev space $H^1(\mathbb{R})^N$ (`H1RN N := Fin N → TauCeti.W1p volume ⊤ 2`) via distributional pairing against compactly supported smooth test functions $\mathcal{D}(\mathbb{R})$, and shown equivalent to classical $C^2(\mathbb{R})$ (and $C^\infty(\mathbb{R}) \cap H^2(\mathbb{R})$) solutions on Morrey continuous representatives (`h1Rep`).

## Module Structure & Source Mapping

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| [`SobolevSystem.lean`](Papers/arxiv_2606_16544/SobolevSystem.lean) | §1, §3.2–3.3, §4 | Whole-line $H^1(\mathbb{R})^N$ carrier (`H1R`, `H1RN`, `h1Rep`), weak and classical cubic NLS solution predicates (`IsNLSSolution`, `IsClassicalNLSSolution`), 1D Sobolev-to-$C^\infty(\mathbb{R})$ elliptic bootstrap and $H^2(\mathbb{R})$ lift, weak/classical linearized operator (`IsLinearizedKernel`, `linearizedOp`, `h1KernelSubmodule`), Wronskian identity, and global second-order Cauchy uniqueness. |
| [`JostBasis.lean`](Papers/arxiv_2606_16544/JostBasis.lean) | §3.1 (Lemma 3.1 homogeneous basis) | Half-line Sobolev spaces $H^1(-\infty, R)$ and $H^1(R, \infty)$ (`MemH1Left`, `MemH1Right`), Volterra integral construction of the decaying Jost mode $\phi$, reduction-of-order construction of the growing mode $\psi$ with Wronskian $-2\eta$, and asymptotic coefficient uniqueness. |
| [`Asymptotics.lean`](Papers/arxiv_2606_16544/Asymptotics.lean) | §3.1 (Lemmas 3.1 & 3.3) | Inhomogeneous and reflected $\pm\infty$ exponential asymptotics for $y'' - \eta^2 y = q(x) y + h(x)$ with $q \in C \cap L^1$ (`exists_left_asymptotic_of_l1_perturbed`, `exists_left_asymptotic_univ_homogeneous`, `exists_right_asymptotic_univ_homogeneous`), and the coupled diagonal left-uniqueness principle on $(-\infty, R)$ (`exists_eq_zero_on_Iio_of_exp_bound`). |
| [`DeterminantRatio.lean`](Papers/arxiv_2606_16544/DeterminantRatio.lean) | §1.1, §2.1–2.2 (Prop. 2.1, Lemma 2.2) | Spectral decay rates $\eta_i = \sqrt{-\mu_i}$, Gram–Cauchy matrix $M(x)$, diagonal matrix $B^{(i)}$, determinant ratio $U_i^a = g_i / f$, Schur-complement ratio identity $U_i^a = \sqrt{2\eta_i}\, q_i$ (`detSolProfile_eq_sqrt_mul_solitonQVec`), and uniform classical differential verification (`isClassicalNLSSolution_detSolProfile`). |
| [`DeterminantFamily.lean`](Papers/arxiv_2606_16544/DeterminantFamily.lean) | §1.1, §2.2, §3.3 (Prop. 2.1, $\partial_{a_k} U^a$) | Exponential decay at $\pm\infty$, $H^1(\mathbb{R})^N$ lift `detSolH1` (`isNLSSolution_detSolH1`, `detSolH1_ne_zero`), left-tail asymptotics, translation and sign symmetries, ground-state fixed sign of $U_1^a$, Fréchet/directional parameter derivatives `detSolParamDerivH1` in $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^a}$, Kronecker-delta left asymptotics, and linear independence (`linearIndependent_detSolParamDerivH1`). |
| [`ConstantsOfMotion.lean`](Papers/arxiv_2606_16544/ConstantsOfMotion.lean) | §5.1–5.2 (Lemmas 5.2 & 5.3, reduced mass) | Component Wronskians, polynomial generating function of constants of motion (`nlsGeneratingPoly_eq_zero`, `nls_polynomial_identity`), distinct-parameter pointwise algebraic identity (`nls_distinct_algebraic_identity`), removable-singularity logarithmic-Wronskian quotient $Q_\alpha$, and exact distinct-parameter $L^2$-mass formula (`integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct`). |
| [`DistinctParameters.lean`](Papers/arxiv_2606_16544/DistinctParameters.lean) | §1.1, §3.1–3.3 (Theorems 1.1 & 1.2, Lemma 3.2) | Componentwise left asymptotics of NLS solutions (`exists_left_asymptotic_nls`), literal `min`/`max` form of Lemma 3.3, Theorem 1.1 (`exists_detSolH1_of_isNLSSolution`, `existsUnique_detSolH1_of_isNLSSolution`, `exists_detSolProfile_of_isNLSSolution`), Theorem 1.2 (`nondegeneracy_detSolH1`), pairwise $L^2(\mathbb{R})$ orthogonality of $U_i^a$, and potential trace formula $\sum |\mu_i|^{1/2} = \frac{1}{4} \int_{\mathbb{R}} V_{\mathrm{pot}}^a$. |
| [`BlockReduction.lean`](Papers/arxiv_2606_16544/BlockReduction.lean) | §1.1, §4.1–4.2 | Spectral block partition $I_\alpha$ (`blockOffset`, `spectralBlock`, `blockOfIndex`, `multiSpectralParams`), unit-sphere block lifts (`BlockVec`, `blockLiftH1`), Wronskian block-locking reduction (`exists_blockLiftH1_of_isNLSSolution`), and parallel/orthogonal linearized kernel isomorphism (`h1KernelSubmoduleBlockLiftEquiv`, `finrank_h1KernelSubmodule_blockLiftH1`). |
| [`MultipleParameters.lean`](Papers/arxiv_2606_16544/MultipleParameters.lean) | §1.1, §4.1–4.2 (Theorems 1.3 & 1.4, Remark 1.1) | Extended soliton manifold $\mathcal{M}_{\mathrm{multi}}$ (`multiLiftSolH1`, `multiSolFamily`), Theorem 1.3 & Remark 1.1 (`mem_multiSolFamily_of_isNLSSolution`, `mem_multiSolFamily_iff_isNLSSolution`), tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$ (`multiParamTangent`, `multiRotTangent`, `multiTangentSpace`), and Theorem 1.4 (`nondegeneracy_multiLiftSolH1`). |
| [`MassIdentity.lean`](Papers/arxiv_2606_16544/MassIdentity.lean) | §1.1, §5.1–5.2 (Prop. 5.1, Theorem 1.5, Remarks 1.2–1.3) | Repeated-parameter blockwise algebraic identity (`nls_block_algebraic_identity`), Theorem 1.5 (`integral_sum_sq_h1Rep_spectralBlock`), Remark 1.2 characterizing componentwise unit-$L^2$-norm solutions (`normalized_multiLiftSolH1_iff`), Remark 1.3 proving nonexistence of equal-nonzero-mass pairwise-orthogonal / orthonormal solutions for $N \ge 2$ (`not_exists_equal_mass_orthogonal_isNLSSolution`, `not_exists_orthonormal_isNLSSolution`), and concrete $N = 2$ and $N = 3$ soliton witnesses. |

## Main Results Quick Reference

- **Theorem 1.1**: `exists_detSolH1_of_isNLSSolution`, `exists_detSolProfile_of_isNLSSolution`, `existsUnique_detSolH1_of_isNLSSolution`
- **Theorem 1.2**: `nondegeneracy_detSolH1`, `h1KernelSubmodule_detSolH1_eq_span`, `finrank_h1KernelSubmodule_detSolH1`
- **Theorem 1.3 & Remark 1.1**: `mem_multiSolFamily_of_isNLSSolution`, `mem_multiSolFamily_iff_isNLSSolution`
- **Theorem 1.4**: `nondegeneracy_multiLiftSolH1`, `h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace`, `finrank_h1KernelSubmodule_multiLiftSolH1`
- **Theorem 1.5**: `integral_sum_sq_h1Rep_spectralBlock`, `integral_sum_sq_h1Rep_spectralBlock_eq_and_pos`
- **Remark 1.2**: `normalized_multiLiftSolH1_iff`
- **Remark 1.3** (nonexistence of orthonormal solutions for $N \ge 2$): `not_exists_equal_mass_orthogonal_isNLSSolution`, `not_exists_orthonormal_isNLSSolution`
- **Proposition 2.1 & Lemma 2.2**: `isClassicalNLSSolution_detSolProfile`, `isNLSSolution_detSolH1`, `detSolH1_ne_zero`, `detSolProfile_eq_sqrt_mul_solitonQVec`
- **Lemmas 3.1, 3.2, 3.3**: `exists_left_asymptotic_of_l1_perturbed`, `exists_left_asymptotic_nls`, `exists_eq_zero_on_Iio_of_exp_bound`, `exists_eq_zero_on_Iio_of_exp_bound_min_max`
- **Proposition 5.1, Lemmas 5.2 & 5.3**: `nls_block_algebraic_identity`, `nlsGeneratingPoly_eq_zero`, `nls_polynomial_identity`, `nls_distinct_algebraic_identity`
