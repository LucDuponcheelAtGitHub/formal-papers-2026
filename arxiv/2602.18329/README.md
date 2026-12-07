# G-LoG Bi-filtration for Medical Image Classification (`arXiv:2602.18329v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, examples, lemmas,
theorems, and remarks of Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and
Cailing Yao, *G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`).

## Formalization Notes

The notes below record a threshold-domain discrepancy identified during the Lean 4 formalization of
Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and Cailing Yao,
*G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`,
`G-LoG_ams_arxiv.tex`).

### 1. Nonnegative threshold requirement in Example 1.1 ("Essential single-parameter")

- **Location in compiled source**: Section 1.2, Example 1.1, lines 165–170 and lines 174–181 of
  `G-LoG_ams_arxiv.tex` (`arXiv:2602.18329v1`).
- **Source statement**: Given compact disjoint subsets $\mathcal{M}, \mathcal{N} \subseteq
  \mathbb{R}^n$ and continuous functions $f, g : \mathbb{R}^n \to \mathbb{R}$ satisfying
  $f|_{\mathcal{M}} \ge 0$, $f|_{\mathbb{R}^n \setminus \mathcal{M}} = 0$,
  $g|_{\mathcal{N}} \ge 0$, and $g|_{\mathbb{R}^n \setminus \mathcal{N}} = 0$, the sublevel sets
  $\mathcal{M}_i = \{x \in \mathbb{R}^n \mid f(x) \le i\}$ and
  $\mathcal{N}_j = \{x \in \mathbb{R}^n \mid g(x) \le j\}$ are defined for $i, j \in \mathbb{R}$.
  Line 165 states that $\mathbb{R}^n = \mathcal{M}_i \cup \mathcal{N}_j$, and line 170 concludes
  from the Mayer–Vietoris sequence that
  $H_k(\mathcal{M}_i \cap \mathcal{N}_j) \cong H_k(\mathcal{M}_i) \oplus H_k(\mathcal{N}_j)$ for
  all $k \ge 1$.
- **Discrepancy explanation**: Because $f$ and $g$ are nonnegative on their respective supports and
  vanish on the complements, $f(x) \ge 0$ and $g(x) \ge 0$ hold for every $x \in \mathbb{R}^n$.
  Consequently, whenever $i < 0$, the sublevel set $\mathcal{M}_i$ is empty (and similarly
  $\mathcal{N}_j = \emptyset$ whenever $j < 0$). If $i < 0 \le j$ and $g$ attains a strictly
  positive value on $\mathcal{N}$ (as in Figure 3 of the paper), then
  $\mathcal{M}_i \cup \mathcal{N}_j = \mathcal{N}_j \ne \mathbb{R}^n$ and
  $\mathcal{M}_i \cap \mathcal{N}_j = \emptyset$, so $H_k(\mathcal{M}_i \cap \mathcal{N}_j) = 0$
  whereas $H_k(\mathcal{N}_j)$ need not vanish. Furthermore, when $i, j \ge 0$, the subspaces
  $\mathcal{M}_i$ and $\mathcal{N}_j$ are closed rather than open in $\mathbb{R}^n$, so applying
  the Mayer–Vietoris sequence uses the excisive interior covering property
  $\mathrm{int}(\mathcal{M}_i) \cup \mathrm{int}(\mathcal{N}_j) = \mathbb{R}^n$ (which follows
  from $\mathbb{R}^n \setminus \mathcal{M} \subseteq \mathrm{int}(\mathcal{M}_i)$,
  $\mathbb{R}^n \setminus \mathcal{N} \subseteq \mathrm{int}(\mathcal{N}_j)$, and
  $\mathcal{M} \cap \mathcal{N} = \emptyset$).
- **Lean counterexample on the Figure 3 configuration**
  (`Papers/arxiv_2602_18329/TwoDiskExample.lean` and
  `Papers/arxiv_2602_18329/EssentialSingleParameter.lean`):
  - `Papers.arxiv_2602_18329.twoDiskM`, `Papers.arxiv_2602_18329.twoDiskN`,
    `Papers.arxiv_2602_18329.twoDiskBump₁`, and `Papers.arxiv_2602_18329.twoDiskBump₂`
    construct the concrete two-disk configuration in $\mathbb{R}^2$
    (`twoDiskM = Metric.closedBall 0 1`, `twoDiskN = Metric.closedBall (3, 0) 1`) with continuous
    radial cone bump functions satisfying every hypothesis of Example 1.1
    (`isCompact_twoDiskM`, `isCompact_twoDiskN`, `disjoint_twoDiskM_twoDiskN`,
    `continuous_twoDiskBump₁`, `continuous_twoDiskBump₂`, `twoDiskBump₁_nonneg`,
    `twoDiskBump₁_eq_zero_outside`, `twoDiskBump₂_nonneg`, `twoDiskBump₂_eq_zero_outside`).
  - `Papers.arxiv_2602_18329.M_sublevel_eq_empty_of_neg` proves $\mathcal{M}_i = \emptyset$ for
    every $i < 0$.
  - `Papers.arxiv_2602_18329.twoDisk_union_ne_univ_at_neg_one_zero` proves that at
    $(i, j) = (-1, 0)$, $\mathcal{M}_{-1} \cup \mathcal{N}_0 \ne \mathbb{R}^2$.
  - `Papers.arxiv_2602_18329.twoDisk_isEmpty_iso_at_neg_one_zero` proves that over any
    nontrivial commutative ring $R$, there is no $R$-module isomorphism between
    $H_1(\mathcal{M}_{-1} \cap \mathcal{N}_0; R) = 0$ and
    $H_1(\mathcal{M}_{-1}; R) \oplus H_1(\mathcal{N}_0; R) \ne 0$.
- **Repaired Lean statements** (`Papers/arxiv_2602_18329/EssentialSingleParameter.lean`):
  - `Papers.arxiv_2602_18329.interior_M_sublevel_union_interior_N_sublevel_eq_univ` and
    `Papers.arxiv_2602_18329.M_sublevel_union_N_sublevel_eq_univ` prove
    $\mathrm{int}(\mathcal{M}_i) \cup \mathrm{int}(\mathcal{N}_j) = \mathbb{R}^n$ and
    $\mathcal{M}_i \cup \mathcal{N}_j = \mathbb{R}^n$ for all $i \ge 0$ and $j \ge 0$.
  - `Papers.arxiv_2602_18329.essentialSingleParamHomologyIso` and
    `Papers.arxiv_2602_18329.pairFilterHomologyIso` establish the natural isomorphism
    $H_k(\mathcal{M}_i \cap \mathcal{N}_j; R) \cong H_k(\mathcal{M}_i; R) \oplus
    H_k(\mathcal{N}_j; R)$ for all $k \ge 1$ and $i, j \ge 0$, and
    `Papers.arxiv_2602_18329.nonnegOrthantPersistenceIso` and
    `Papers.arxiv_2602_18329.nonnegRayLineSliceIso` establish the resulting persistence module
    direct-sum decompositions on the nonnegative orthant and along nonnegative affine line slices.

## Source & Attribution

- **Title**: *G-LoG Bi-filtration for Medical Image Classification*
- **Author(s)**: Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, Cailing Yao
- **Copyright**: Copyright © 2026 Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, Cailing Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18329 (`arXiv:2602.18329v1`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, examples, lemmas, theorems, and remarks from Sections 1.2, 2, and 3
of `arXiv:2602.18329v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no imported megatheorems or open-conjecture hypotheses:

- **Section 1.2 (Motivation (2), Example 1.1 and Figure 3)**: Excisive interior covering and
  direct-sum decomposition
  $H_k(\mathcal{M}_i \cap \mathcal{N}_j; R) \cong H_k(\mathcal{M}_i; R) \oplus
  H_k(\mathcal{N}_j; R)$ ($k \ge 1$, $i, j \ge 0$) for disjointly supported filter functions
  $f, g : \mathbb{R}^n \to \mathbb{R}$ and naturality along bi-parameter and affine line-slice
  transitions (using the reusable excisive Mayer–Vietoris long exact sequence in
  `PaperLib.AlgebraicTopology.Singular.ExcisiveMayerVietoris`); concrete geometric realization
  on two disjoint compact unit disks in $\mathbb{R}^2$ (Figure 3) with continuous radial cone
  bump functions, non-vanishing $H_1$ witnesses at $(i, j) = (0, 0)$, and a counterexample at
  $(i, j) = (-1, 0)$ showing the necessity of $i, j \ge 0$.
- **Section 2 (Preliminaries)**: Coordinatewise partial order on $\mathbb{R}^m$ (`Fin m → ℝ`),
  multi-parameter sublevel set filtrations $X^{\vec{\gamma}}_{\boldsymbol{s}}$, multi-parameter
  persistent singular homology modules $M_{\boldsymbol{s}} = H_k(X_{\boldsymbol{s}}; R)$,
  persistence morphisms, isomorphisms, direct sums, $\boldsymbol{\epsilon}$-shifts, shift
  morphisms $\Phi^{\boldsymbol{\epsilon}}$, diagonal $\epsilon$-interleavings, interleaving
  distance $d_I$ (together with equivalence with the strictly positive $\epsilon > 0$ infimum),
  the totalized uniform supremum norm $\|\vec{\gamma}\|_\infty$, and the multi-parameter sublevel
  interleaving stability theorem
  $d_I(\mathbb{M}(\vec{\gamma}_1), \mathbb{M}(\vec{\gamma}_2)) \le
  \|\vec{\gamma}_1 - \vec{\gamma}_2\|_\infty$ (Theorem 2.5).
- **Section 3 (G-LoG Bi-filtration and its stability)**: The $n$-dimensional Gaussian kernel $G$
  and Laplacian-of-Gaussian kernel $\triangle G$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`),
  proof that summing the second partial derivatives of $G$ over all $n$ coordinates equals
  $\triangle G$, closed-form evaluations of the $n$-dimensional Gaussian integral
  $\int_{\mathbb{R}^n} G(\alpha)\,d\alpha = (2\pi\sigma^2)^{n/2}$ and radial second-moment integral
  $\int_{\mathbb{R}^n} (\sum_{i=1}^n \alpha_i^2) G(\alpha)\,d\alpha =
  n\sigma^2 (2\pi\sigma^2)^{n/2}$, vanishing of $\int_{\mathbb{R}^n} \triangle G(\alpha)\,d\alpha$
  and the $L^1$ majorant bound
  $\int_{\mathbb{R}^n} |\triangle G(\alpha)|\,d\alpha \le
  2n(2\pi\sigma^2)^{n/2}/\sigma^2$, the G-LoG bi-filtration
  $\vec{\gamma}_\varphi = (\gamma^1_\varphi, \gamma^2_\varphi)$ (Definition 3.1) with proof of
  integrability, continuity (via dominated convergence), and uniform boundedness, the main G-LoG
  interleaving stability theorem (Theorem 3.2) both for bounded continuous functions and on
  `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`, constant-function sharpness and a
  non-constant intended-domain witness, and triangle-inequality approximation stability transfer
  for Remark 3.3 (noting that Remark 3.3 references the external Multi-parameter Module
  Approximation $\tilde{M}_{\delta}^{MMA}$ of Loiseaux–Carrière–Blumberg (2025), which is not
  defined in the compiled paper text; our continuity and Lipschitz stability theorems supply the
  exact G-LoG hypotheses for any $\delta/2$-approximating persistence modules).
- **Section 4 (Experiments)**: Empirical machine-learning classification benchmarks on the
  MedMNIST 2D and 3D datasets (Tables 1–3); no mathematical definitions or theorems appear in
  Section 4.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1.2 (Example 1.1, lines 151–184) | `Papers/arxiv_2602_18329/EssentialSingleParameter.lean` | `M_sublevel`, `N_sublevel`, `pairFilter`, `singleParamPersistenceModule`, `interior_M_sublevel_union_interior_N_sublevel_eq_univ`, `essentialSingleParamHomologyIso`, `pairFilterHomologyIso`, `lineSlice_transition_comm`, `nonnegOrthantPersistenceIso`, `nonnegRayLineSliceIso` |
| Section 1.2 (Example 1.1, Fig. 3, lines 152–170) | `Papers/arxiv_2602_18329/TwoDiskExample.lean` | `twoDiskM`, `twoDiskN`, `twoDiskBump₁`, `twoDiskBump₂`, `twoDisk_not_isZero_H1_M_zero`, `twoDisk_not_isZero_H1_N_zero`, `twoDisk_not_isZero_H1_inter_zero_zero`, `twoDisk_union_ne_univ_at_neg_one_zero`, `twoDisk_isEmpty_iso_at_neg_one_zero` |
| Section 2 (Definitions 2.1–2.4, Theorem 2.5, lines 208–267) | `Papers/arxiv_2602_18329/Preliminaries.lean` | `sublevelPersistenceModule`, `persistenceIsoOfInversePair`, `directSumDiagram`, `isBilimit_directSumDiagramBiprodCone`, `shiftPersistenceHom`, `nonempty_diagInterleaving_iff`, `diagInterleavingDist_eq_sInf_pos`, `filterSupNorm`, `diagInterleavingDist_sublevelPersistenceModule_le_filterSupNorm` |
| Section 3 (Eqs. 3.1–3.2, lines 292–338) | `Papers/arxiv_2602_18329/GaussianKernels.lean` | `funcSupNorm`, `gaussianKernel`, `laplacianGaussianKernel`, `sum_secondPartial_gaussianKernel_eq_laplacianGaussianKernel`, `integral_gaussianKernel`, `integral_norm_sq_mul_gaussianKernel`, `integral_laplacianGaussianKernel`, `integral_abs_laplacianGaussianKernel_le` |
| Section 3 (Definition 3.1, Theorem 3.2, Remark 3.3, lines 303–359) | `Papers/arxiv_2602_18329/GLoGStability.lean` | `glogGamma1`, `glogGamma2`, `glogFilter`, `glogPersistenceModule`, `continuous_glogFilter`, `bounded_glogFilter`, `filterSupNorm_glogFilter_sub_le`, `diagInterleavingDist_glogPersistenceModule_le`, `diagInterleavingDist_glogPersistenceModule_bcf_le`, `exists_nonconstant_glog_stability_witness`, `diagInterleavingDist_approx_glog_le`, `diagInterleavingDist_approx_glog_half_le` |
| Reusable textbook background | `PaperLib/AlgebraicTopology/Singular/ExcisiveMayerVietoris.lean` | `TopCat.excisiveSmallSingularHomologyIso`, `TopCat.excisiveMayerVietoris_exact₁`, `TopCat.excisiveMayerVietoris_exact₂`, `TopCat.excisiveMayerVietoris_exact₃`, `TopCat.excisiveMayerVietorisIso`, `TopCat.mayerVietorisToBiprod_inclusion_naturality` |
| Umbrella re-export | `Papers/arxiv_2602_18329.lean` | Public re-export of all modules for `arXiv:2602.18329v1` |
