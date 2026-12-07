# A $0.41275$ Lower Bound for the Three-Dimensional Blaschke--Lebesgue Problem (`arXiv:2610.13964`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
- **Author(s)**: Yunjiang Jiang
- **Copyright**: Copyright © 2026 Yunjiang Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13964v1 (`arXiv:2610.13964v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes Yunjiang Jiang's computer-free analytic lower bound for the three-dimensional Blaschke--Lebesgue problem: every convex body $K \subset \mathbb{R}^3$ of constant width $w > 0$ satisfies

$$\operatorname{Vol}(K) \ge \frac{1651}{4000}\,w^3 = 0.41275\,w^3.$$

All definitions, intermediate inequalities, geometric decompositions, rational bounds, and main theorems of `arXiv:2610.13964` (`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems

- `Papers.arxiv_2610_13964.volume_ge_blaschke_lebesgue_bound` (Theorem 1.1): for every convex body $K \subset \mathbb{R}^3$ of constant width $w > 0$, $(1651 / 4000)\,w^3 \le \operatorname{Vol}(K)$ (together with the strict inequality `volume_gt_blaschke_lebesgue_bound`).
- `Papers.arxiv_2610_13964.infVolumeConstantWidth_ge` (Section 1): homogeneity `infVolumeConstantWidth_scaling` and the lower bound $(1651 / 4000)\,w^3 \le m_3(w)$ for the infimum volume $m_3(w)$ over width-$w$ convex bodies in $\mathbb{R}^3$.
- `Papers.arxiv_2610_13964.nearJung_geometric_estimate` (Theorem 2.1): for a width-one convex body $K \subset \mathbb{R}^3$ with circumradius $R \ge 0.609$ centered at the origin and a balanced contact tetrahedron $T$ with total squared-edge deficit $D \le 0.06$, $\operatorname{Vol}(K) \ge B(D)$.
- `Papers.arxiv_2610_13964.volume_gt_target_of_RZero_le_circumradius` (Section 6.5, near-Jung endpoint bound): for $R \ge R_0 = 152597 / 250000$, $\operatorname{Vol}(K) > 1651 / 4000$.
- `Papers.arxiv_2610_13964.volume_gt_target_of_circumradius_le_ROne` (Section 6.1, small-radius bound): for $R \le R_1 = 151 / 250$, $\operatorname{Vol}(K) > 1651 / 4000$.
- `Papers.arxiv_2610_13964.volume_gt_target_of_ROne_le_circumradius_le_RZero` (Section 6.5, intermediate-radius bound): for $R_1 \le R \le R_0$, $\operatorname{Vol}(K) > 1651 / 4000$.

## Section-to-Module Map

- **Section 1 & Section 2** (definitions, constants, Lemma 6.3, Theorem 2.1):
  - `Papers/arxiv_2610_13964/Constants.lean` — exact rational constants ($R_1, R_0, c, D_0, I_*$), geometric constants ($b_0, k_0, \phi_0, \beta_0, J_0, j_0, E_0$), near-Jung lower bound function $B(D)$, monotonicity of $B(D)$ on $[0, 0.06]$, Machin/Taylor rational bounds for $\pi, \sqrt{3}, \sqrt{2/3}, \arcsin(1/3)$, and endpoint rational comparisons.
  - `Papers/arxiv_2610_13964/MainTheorem.lean` — assembly of Theorem 2.1, the $R \ge R_0$ regime, scaling from unit width to arbitrary width $w > 0$ (Theorem 1.1), and the infimum volume function $m_3(w)$.
- **Section 3 & Section 4** (constant-width properties, balanced contacts, Lemma 3.1, Lemma 4.1, Lemma 4.2, face symmetrization, regular-face comparison):
  - `PaperLib/Geometry/Convex/ConstantWidth/Basic.lean` — diameter, ball-intersection characterization, opposite-point identity, outer-normal flux inequalities, and Carathéodory balanced circumsphere contacts (`ConvexBody.HasConstantWidth.exists_balanced_circumcenterContactSet_fin_three`).
  - `PaperLib/Geometry/Convex/ConstantWidth/Completion.lean` — scaling/Minkowski preservation of constant width, circumradius continuity, and Pál's constant-width completion theorem.
  - `Papers/arxiv_2610_13964/SharpDeficit.lean` — sphere-deficit identity, barycenter offset bound $|b| \le 6d$, matrix-convexity comparison (Lemma 3.1), sharp deficit bound, equality witness, and $\log\det$ concavity volume bound (Lemma 4.1).
  - `Papers/arxiv_2610_13964/FaceMoments.lean` — Schur's degree-three inequality, circumradius bound $q \ge s/3$, area bounds, uniform barycentric moments on the standard $2$-simplex, permutation symmetry, anisotropy variance, and five-moment expansion of $Q = 1/3 - W_0$.
  - `Papers/arxiv_2610_13964/FaceSymmetrization.lean` — second-order Taylor anisotropy estimate, convexity of $s \mapsto s f(\kappa_s, s W_0)$, Jensen symmetrization, regular-face comparison, and five-moment bound $I_{\mathrm{reg}} > I_*$.
  - `Papers/arxiv_2610_13964/TetrahedronAndFaces.lean` — circumradius-aware face region inclusion (Lemma 4.2), exact face-region volume formula, combined tetrahedron-plus-faces bound, and unique nearest-point projection disjointness of $\operatorname{int} T$, the four face regions, and the six edge wedges.
- **Section 5** (edge spindles, dihedral angle bounds, face-edge flank sectors):
  - `Papers/arxiv_2610_13964/EdgeCalculus.lean` — spindle profile $t_0(z)$, closed-form integral $J(\ell)$, derivative bounds for $J(\sqrt{q})$, and flank integral simplification.
  - `Papers/arxiv_2610_13964/EdgeAngles.lean` — exterior dihedral angles via Cayley--Menger deficit polynomials, derivative bounds along deficit interpolation, Euclidean Schläfli identity, and quantitative dihedral-angle and edge-spindle bounds.
  - `Papers/arxiv_2610_13964/EdgeSpindles.lean` — 3D unit-ball spindle containment in $K$, edge orthonormal frame $(e, n_1, n_2)$, cylindrical wedge membership, and planar face circumcenter decomposition.
  - `Papers/arxiv_2610_13964/EdgeWedges.lean` — spherical triangle radial-projection inclusion of face-edge flanks in $K$, cylindrical polar Lebesgue integration, and total six-edge wedge volume lower bound.
- **Section 6** (radial transport inequality, small and intermediate circumradius regimes):
  - `Papers/arxiv_2610_13964/RadialBaseline.lean` — tangent-majorant decomposition, polynomial factorization, small-radius bound, antipodal primitive, monotonicity (Lemma 6.1), and endpoint evaluation.
  - `Papers/arxiv_2610_13964/RadialCapCalculus.lean` — second-order concavity Jacobian estimate, pointwise monotonicity (Lemma 6.2), and four-term Taylor endpoint bound.
  - `Papers/arxiv_2610_13964/RadialTransport.lean` — concentric inner ball $B(0, 1 - R) \subset K$, reduced-boundary outer normal flux bound, analytic radial transport inequality, and closed-form contact lower profile $L(\theta)$ and antipodal upper profile $U(\theta)$.
  - `Papers/arxiv_2610_13964/RadialIntermediate.lean` — cap separation, zonal spherical-cap integration on $\mathbb{S}^2$, and volume lower bounds for $R \le R_1$ and $R_1 \le R \le R_0$.
- **Root re-export**:
  - `Papers/arxiv_2610_13964.lean` — imports and re-exports all modules of `Papers.arxiv_2610_13964`.
