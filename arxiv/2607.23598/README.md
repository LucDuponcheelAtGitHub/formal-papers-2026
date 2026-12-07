# Nonexistence of Universal Fourier Summation Formulas for the Degree Below the Hölder Threshold $\alpha = 1/3$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Cieszyński, *"Nonexistence of universal Fourier summation formulas for the degree below the Hölder threshold $\alpha = 1/3$"* (`arXiv:2607.23598`, staged version `arXiv:2607.23598v1`, `main.tex`).

## Scope

Every definition, preliminary inequality, intermediate lemma, proposition, theorem, and corollary in the compiled source of `arXiv:2607.23598v1` is formalized and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Map

- **`Papers/arxiv-2607.23598.lean`** (`Papers.arxiv_2607_23598`): root export module re-exporting all submodules below.
- **`Papers/arxiv-2607.23598/Defs.lean`**: circle-valued Hölder spaces `CircleHolder α` ($C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$ on `AddCircle (2 * π)`), completeness and Baire category instances, topological and Brezis–Nirenberg VMO winding degree (`CircleHolder.deg`), multiplicativity/conjugation/monomial degree identities, local constancy (`deg_eq_of_dist_lt`), Hölder multiplication estimates, and Lipschitz-to-Hölder interpolation (Section 2).
- **`Papers/arxiv-2607.23598/FractionalSobolev.lean`**: Gagliardo–Slobodeckij seminorm `[f]_{W^{s,p}}`, circle-valued fractional Sobolev spaces `CircleWsp s p` ($W^{s,p}(\mathbb{S}^1; \mathbb{S}^1)$), geodesic radial kernel integrability, continuous embedding $C^{0,\alpha}(\mathbb{S}^1; \mathbb{C}) \hookrightarrow W^{s,p}(\mathbb{S}^1; \mathbb{C})$ for $0 < s < \alpha < 1$ and $1 < p$, and degree preservation (Section 2).
- **`Papers/arxiv-2607.23598/QuadSum.lean`**: quadratic Fourier functionals $T_b(f) = \sum_{n \in \mathbb{Z}} b_n |\widehat{f}(n)|^2$ (`quadSum`), $L^2$ and $C^{0,\alpha}$ continuity estimates, Brezis summation processes (`IsSummationProcess`, `summationQuadSum`), monomial classification for finite Fourier support, and Proposition 4.1 (`exists_isSummationProcess_summationQuadSum_eq`) settling Brezis's Open Problems 5.7 and 5.8 (Sections 1, 2, and 4).
- **`Papers/arxiv-2607.23598/BlaschkeTestMap.lean`**: degree-zero quotients of Blaschke factors $h_{a,b} = B_a / B_b$, exact Fourier coefficient formulas, power-dilated test maps $H(z) = h_{a,b}(z^K)$, quadratic response, Hölder decay bounds, smoothness, degree-zero homotopy, and Lemma 3.1 (`exists_circleHolder_testMap`) (Section 3).
- **`Papers/arxiv-2607.23598/MainResult.lean`**: rotation averaging identities, Proposition 3.2 (`exists_smooth_circleHolder_perturbation`), Baire category divergence in Theorem 1.1 (`exists_circleHolder_limsup_gt`, `iSup_limsup_quadSum_sub_deg_eq_top`, `not_forall_tendsto_quadSum_deg`), and Corollary 1.2 (`not_exists_isSummationProcess_tendsto_circleHolder`, `not_exists_isSummationProcess_tendsto_circleWsp`) giving a negative answer to Brezis's Open Problem 5.6 for $0 < \alpha < 1/3$ and $p > 3$ (Sections 1, 3, and 4).

## Formalized Results

| Source Item | Lean Declaration (`Papers.arxiv_2607_23598`) | Description |
|:--- |:--- |:--- |
| Section 2, `CircleHolder` & degree identities | `CircleHolder`, `CircleHolder.instCompleteSpace`, `CircleHolder.instBaireSpace`, `CircleHolder.deg_mul`, `CircleHolder.deg_star`, `CircleHolder.deg_fourier_mul`, `CircleHolder.deg_eq_of_dist_lt` | Complete Baire metric space $C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$, degree identities, and local constancy |
| Section 2, Sobolev embedding | `slobodeckijSeminorm_le_mul_nnHolderNorm`, `circleHolderToCircleWsp`, `deg_circleHolderToCircleWsp` | Continuous embedding $C^{0,\alpha}(\mathbb{S}^1; \mathbb{C}) \hookrightarrow W^{s,p}(\mathbb{S}^1; \mathbb{C})$ ($0 < s < \alpha < 1$, $1 < p$) and degree preservation |
| Section 2, continuity of $T_b$ | `norm_quadSum_sub_le_L2`, `norm_quadSum_sub_le`, `continuous_quadSum_circleHolder` | $L^2$ and $C^{0,\alpha}$ continuity of $T_b(f)$ for $b \in \ell^\infty(\mathbb{Z}; \mathbb{C})$ |
| Section 2, multiplication estimate | `nnHolderNorm_mul_sub_one_le`, `norm_mul_sub_left_le`, `CircleHolder.norm_mul_sub_left_le` | Multiplicative Hölder perturbation estimate |
| Section 2, Hölder interpolation | `dist_le_two_rpow_mul_lipschitz`, `nnHolderNorm_le_two_rpow_mul_lipschitz` | Pointwise and global Lipschitz-to-Hölder interpolation |
| Section 3, Lemma 3.1 | `exists_circleHolder_testMap` | Degree-zero smooth Blaschke quotient test maps with $\lVert H - 1 \rVert_{C^{0,\alpha}} \le C \eta$ and quadratic response $\ge c \eta^3 A(m)$ |
| Section 3, Proposition 3.2 | `integral_quadSum_mul_translate_sub`, `integral_quadSum_mul_star_translate_sub`, `exists_smooth_circleHolder_perturbation` | Rotation averaging and arbitrarily small smooth degree-zero perturbations near any $F \in C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$ |
| Section 1 & 3, Theorem 1.1 | `exists_circleHolder_limsup_gt`, `iSup_limsup_quadSum_sub_deg_eq_top`, `not_forall_tendsto_quadSum_deg` | $\sup_{f \in C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)} \limsup_{j \to \infty} |T_{b^{(j)}}(f) - \deg f| = \infty$ for $0 < \alpha < 1/3$ |
| Section 1 & 4, Corollary 1.2 | `not_exists_isSummationProcess_tendsto_circleHolder`, `not_exists_isSummationProcess_tendsto_circleWsp` | Negative resolution of Brezis's Open Problem 5.6 in $C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$ ($0 < \alpha < 1/3$) and $W^{1/p,p}(\mathbb{S}^1; \mathbb{S}^1)$ ($p > 3$) |
| Section 4, Proposition 4.1 | `exists_isSummationProcess_summationQuadSum_eq`, `ae_eq_const_mul_fourier_of_finite_fourierSupport`, `exists_isSummationProcess_tendsto_vmoDegree`, `not_exists_forall_isSummationProcess_not_tendsto_vmoDegree` | Map-dependent summation processes and literal resolution of Brezis's Open Problems 5.7 and 5.8 |

## Formalization Notes

None.

All compiled definitions, preliminary estimates, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2607.23598v1`) hold as stated and have been formalized directly.

## Source & Attribution

- **Title**: *Nonexistence of universal Fourier summation formulas for the degree below the Hölder threshold $\alpha=1/3$*
- **Author(s)**: Michał Cieszyński
- **Copyright**: Copyright © 2026 Michał Cieszyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23598 (`arXiv:2607.23598`, staged version `arXiv:2607.23598v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
