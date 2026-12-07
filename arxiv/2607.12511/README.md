# Hankel, Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of Biholomorphic Mappings on Complex Banach Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nabadwip Sarkar and Pradip Das (`arXiv:2607.12511v2`).

## Formalization Notes

The following discrepancies in Nabadwip Sarkar and Pradip Das, *"Hankel, Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of Biholomorphic Mappings on Complex Banach Spaces"* (`arXiv:2607.12511v2`, file `Ozaki_convex_like.tex`), were identified and resolved during formalization:

1. **Support functional formula on $\mathbb{C}$ (Section 1, Remark 1.1, `Ozaki_convex_like.tex:185`)**:
   - *Source text*: For $X = \mathbb{C}$ and $z \in \mathbb{C} \setminus \{0\}$, the text writes $T_z(w) = w / |z|$.
   - *Correction*: A support functional $T_z \in T(z)$ must satisfy $T_z(z) = \|z\| = |z|$ and $\|T_z\| = 1$, which uniquely determines $T_z(w) = (|z| / z) w = (\overline{z} / |z|) w$ (omitting the unimodular phase factor $|z|/z$ gives $T_z(z) = z^2 / |z| \ne |z|$ whenever $z \notin (0, \infty)$).
   - *Lean verification*: `not_naive_complex_supportFunctional_mem` and `complex_supportFunctional_unique` in [Defs.lean](Papers/arxiv_2607_12511/Defs.lean).

2. **Quantifier over unit directions in Lemma 2.3 (Section 2, `Ozaki_convex_like.tex:471--479`)**:
   - *Source text*: States that for $F(x) = g(x)x$ with $g \in H(\mathbb{B}, \mathbb{C})$, $g(0) = 1$, and a fixed $x_0 \in \partial\mathbb{B}$, $f(\xi) = g(\xi x_0)\xi \in \widehat{\mathcal{F}}_O(\lambda)$ if and only if $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$.
   - *Correction*: The forward implication ($F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B}) \implies f \in \mathcal{F}_O(\lambda)$) holds for every $x_0 \in \partial\mathbb{B}$, whereas the converse requires $g(\xi x_0)\xi \in \mathcal{F}_O(\lambda)$ for **all** $x_0 \in \partial\mathbb{B}$ (not a single fixed $x_0$). On $X = \mathbb{C}^2$ with $g(z_0, z_1) = 1 + 2 z_0$ and $x_0 = (1, 0)$, the slice $f(\xi) = (1 + 2\xi)\xi$ is not even locally univalent at $\xi = -1/4$, while for $x_0 = (0, 1)$ the slice is $f(\xi) = \xi \in \mathcal{F}_O(\lambda)$.
   - *Lean verification*: `lemma_L2_slice_of_mem_ozakiTypeB`, `lemma_L2_iff_forall_slice`, and `lemma_L2_fixed_dir_converse_counterexample` in [BanachLemmas.lean](Papers/arxiv_2607_12511/BanachLemmas.lean).

3. **Intermediate coefficients $A_3$ and $A_4$ in Example 3.1 (Section 3, `Ozaki_convex_like.tex:830, 833, 839, 840`)**:
   - *Source text*: For $t_0 = \sqrt{2/(3 - 2\lambda)}$, writes $A_3 = \frac{(1 + 2\lambda)(2\lambda - 1)}{12(3 - 2\lambda)}$ and $A_4 = \frac{(56\lambda^3 + 108\lambda^2 - 62\lambda - 39) t_0}{96(3 - 2\lambda)}$.
   - *Correction*: Evaluating the Taylor coefficients of $f(z) = \int_0^z (1 - t_0 t + t^2)^{-(1/2+\lambda)}\,dt$ at $t_0^2 = 2/(3 - 2\lambda)$ yields $A_3 = \frac{(1 + 2\lambda)(2\lambda - 1)}{4(3 - 2\lambda)}$ (denominator $4$, not $12$) and $A_4 = \frac{(56\lambda^3 + 60\lambda^2 - 62\lambda - 39) t_0}{96(3 - 2\lambda)}$ ($60\lambda^2$, not $108\lambda^2$). With these exact coefficients, $|H_2(2)(F)| = |A_2 A_4 - A_3^2|$ attains the stated sharp bound $\frac{(1 + 2\lambda)^2 (17 - 10\lambda)}{192(3 - 2\lambda)}$.
   - *Lean verification*: `example_3_1_true_coefficients` and `example_3_1_sharpness` in [MainTheorems.lean](Papers/arxiv_2607_12511/MainTheorems.lean).

4. **Missing factor of $i$ in $A_4$ in Example 4.1 (Section 4, `Ozaki_convex_like.tex:956, 963`)**:
   - *Source text*: For $f(z) = \frac{1}{2 i \lambda}\bigl((1 - i z)^{-2\lambda} - 1\bigr)$, writes $A_4 = -\frac{1}{12}(1 + \lambda)(1 + 2\lambda)(3 + 2\lambda)$.
   - *Correction*: Because $i^3 = -i$, the fourth Taylor coefficient carries a factor of $i$: $A_4 = -\frac{i}{12}(1 + \lambda)(1 + 2\lambda)(3 + 2\lambda)$. This preserves the modulus $|T_3(2)(F)|$ and the sharpness equality in Theorems 4.1 and 4.2.
   - *Lean verification*: `example_4_1_true_A4` and `example_4_1_sharpness` in [MainTheorems.lean](Papers/arxiv_2607_12511/MainTheorems.lean).

5. **Conjugate index in the expanded Hermitian--Toeplitz determinant $T_{3,1}(F)$ (Section 5, `Ozaki_convex_like.tex:1012, 1030, 1070, 1097, 1139`)**:
   - *Source text*: Expands $T_{3,1}(F) = 1 + 2\operatorname{Re}(A_2^2 \overline{A_2}) - |A_3|^2 - 2|A_2|^2$.
   - *Correction*: Expanding the $3 \times 3$ Hermitian--Toeplitz determinant with $A_1 = 1$ gives $T_{3,1}(F) = 1 + 2\operatorname{Re}(A_2^2 \overline{A_3}) - |A_3|^2 - 2|A_2|^2$ (with $\overline{A_3}$ rather than $\overline{A_2}$).
   - *Lean verification*: `hermitianToeplitzDet_three_one_eq` in [Defs.lean](Papers/arxiv_2607_12511/Defs.lean).

6. **Typos in Section 6 (Zalcman functional, Example 6.1, and proof of Theorem 6.2 in `Ozaki_convex_like.tex`)**:
   - *Source text*:
     1. Example 6.1 writes $u_0 = 2\sqrt{\frac{2\lambda + 7}{3\lambda(9 - 4\lambda^2)}}$ with an extraneous $\lambda$ in the denominator.
     2. Example 6.1 displays intermediate polynomial typos in $A_3$ and $A_4$.
     3. The proof of Theorem 6.2 writes denominators $36$ and $12$ instead of $96$ and $24$ in the formula for $J_{2,3}(F) = A_2 A_3 - A_4$ in terms of $p_1, p_2, p_3$.
   - *Correction*: The extremal parameter is $u_0 = 2\sqrt{\frac{2\lambda + 7}{3(9 - 4\lambda^2)}}$, with exact directional coefficients
     $$A_2 = \frac{1 + 2\lambda}{4} u_0, \quad A_3 = \frac{(1 + 2\lambda)(16\lambda^2 + 20\lambda - 6)}{18(9 - 4\lambda^2)}, \quad A_4 = \frac{(1 + 2\lambda)(20\lambda^2 + 12\lambda - 23)}{72(3 - 2\lambda)} u_0,$$
     yielding $|J_{2,3}(F)| = \frac{(1 + 2\lambda)(7 + 2\lambda)^{3/2}}{36\sqrt{3(9 - 4\lambda^2)}}$.
   - *Lean verification*: `zalcmanFunctional_two_three_of_ozakiCoeffs` in [CaratheodoryCoeffs.lean](Papers/arxiv_2607_12511/CaratheodoryCoeffs.lean) and `example_6_2_true_coefficients`, `example_6_2_sharpness` (formalizing Example 6.1), and `theorem_J2_zalcman_homog` in [MainTheorems.lean](Papers/arxiv_2607_12511/MainTheorems.lean).

## Source & Attribution

- **Title**: *Hankel, Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of Biholomorphic Mappings on Complex Banach Spaces*
- **Author(s)**: Nabadwip Sarkar, Pradip Das
- **Copyright**: Copyright © 2026 Nabadwip Sarkar, Pradip Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12511v2 (`arXiv:2607.12511v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All definitions, structural lemmas (Lemmas 2.1--2.5), main sharp bounds (Theorems 3.1, 3.2, 4.1, 4.2, 5.1, 5.2, 6.1, and 6.2), sharpness examples (Examples 3.1, 4.1, 5.1, 5.2, and 6.1), and cited one-dimensional background theorems on $\mathcal{F}_O(\lambda)$ (Theorems A--E) are formalized in Lean 4, together with an explicit non-radial biholomorphic witness on $\mathbb{C}^2$ (`exists_nonradial_ozakiTypeB_finTwo`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Definitions, Remark 1.1) | [Defs.lean](Papers/arxiv_2607_12511/Defs.lean) | `supportFunctionals`, `nonempty_supportFunctionals`, `complex_supportFunctional_unique`, `IsLocallyBiholomorphicOnBall`, `IsNormalizedOnBall`, `dirCoeff`, `IsOzakiCloseToConvex`, `IsOzakiTypeB`, `hankelDet`, `toeplitzDet`, `hermitianToeplitzDet`, `zalcmanFunctional` |
| Section 2, Lemma 2.1 | [CaratheodoryCoeffs.lean](Papers/arxiv_2607_12511/CaratheodoryCoeffs.lean) | `ozaki_coeff_two_three_four`, `hankelDet_two_two_of_ozakiCoeffs`, `toeplitzDet_three_one_of_ozakiCoeffs`, `toeplitzDet_three_two_of_ozakiCoeffs`, `hermitianToeplitzDet_three_one_of_ozakiCoeffs`, `zalcmanFunctional_two_three_of_ozakiCoeffs`, `ozakiLinearExtremal`, `ozakiQuadExtremal` |
| Section 2, Theorems A--E | [DiskBounds.lean](Papers/arxiv_2607_12511/DiskBounds.lean) | `theoremA_hankel`, `theoremA_hankel_sharp`, `theoremB_toeplitz_one`, `theoremB_toeplitz_one_sharp`, `theoremC_toeplitz_two`, `theoremC_toeplitz_two_sharp`, `theoremD_hermitian_toeplitz`, `theoremD_hermitian_toeplitz_upper_sharp_case1`, `theoremD_hermitian_toeplitz_upper_sharp_case2`, `theoremD_hermitian_toeplitz_lower_sharp`, `theoremE_zalcman`, `theoremE_zalcman_sharp` |
| Section 2, Lemmas 2.2--2.5 | [BanachLemmas.lean](Papers/arxiv_2607_12511/BanachLemmas.lean) | `radialLift`, `lemma_L1_radialLift_mem_ozakiTypeB`, `lemma_L2_slice_of_mem_ozakiTypeB`, `lemma_L2_iff_forall_slice`, `lemma_L2_fixed_dir_converse_counterexample`, `lemma_L3_dirCoeff_of_scalar_mul`, `HasHomogRadialTaylor`, `lemma_L4_dirCoeff_of_homogRadialTaylor` |
| Sections 3--6 (Theorems 3.1--6.2, Examples) | [MainTheorems.lean](Papers/arxiv_2607_12511/MainTheorems.lean) | `theorem_H1_hankel_scalar`, `example_3_1_sharpness`, `theorem_H2_hankel_homog`, `theorem_T1_toeplitz_scalar`, `example_4_1_sharpness`, `theorem_T2_toeplitz_homog`, `theorem_HT1_hermitian_toeplitz_scalar`, `example_5_1_upper_sharpness_case1`, `example_5_1_upper_sharpness_case2`, `example_5_2_lower_sharpness`, `theorem_HT2_hermitian_toeplitz_homog`, `theorem_J1_zalcman_scalar`, `example_6_2_sharpness`, `theorem_J2_zalcman_homog`, `exists_nonradial_ozakiTypeB_finTwo` |

## Source Notes

A small number of minor typographical and quantifier discrepancies in the source preprint (`arXiv:2607.12511v2`) were identified and resolved during formalization; see `## Formalization Notes` for exact references and formal verifications.
