# `arxiv-2606.27191` — On the Parabolic Hausdorff Dimension of Orthogonal Projections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Terence L. J. Harris, Pertti Mattila, *On the parabolic Hausdorff dimension of orthogonal projections*, `arXiv:2606.27191` (`math.CA`, 2026).

## Formalization Notes

Source paper: Terence L. J. Harris and Pertti Mattila, *On the parabolic Hausdorff dimension of orthogonal projections*, `arXiv:2606.27191` (`https://arxiv.org/abs/2606.27191`), `main.tex` (914 compiled lines).

All compiled theorems and lemmas (Theorems 1.1, 1.2, 1.3, 4.1, 4.2, 5.1, 5.3; Lemmas 2.1, 2.2, and 5.2; and Remark 6.1) formalize faithfully as stated under **standard Lean axioms**. One remark in Section 5 exhibits two statement discrepancies documented and resolved below.

---

### Remark 5.4: Grassmannian Index Transposition and Overbroad Subset Sharpness Condition

1. **Source location and quote (`main.tex`, Section 5, Remarks 5.4, lines 607–613)**:
   > Under the restrictions $\dim A\leq 2$ and $\dim_E A\leq 1$, (1) and (2) of Theorem 1.3 are sharp. What would be the sharp inequalities in general? Probably for (1), $\dim P_V(A)\geq \dim A$ for almost all $V\in G(n,m+1)$ could hold always when $\dim A\leq m+1$. This is open when $n \geq 3$ and $m \geq 2$, and would be sharp because if $A\subset W$ for some non-horizontal $W\in G(n+1,m)$, then $\dim P_V(A)=\dim A$ for almost all $V\in G(n+1,m)$.

2. **Mathematical analysis of the two discrepancies**:
   - **Typographical Grassmannian index transposition ($G(n, m + 1)$ vs. $G(n + 1, m)$)**: In ambient parabolic space $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R} \cong \mathbb{R}^{n + 1}$, projections are onto $m$-dimensional linear subspaces $V \in G(n + 1, m)$, as in Theorem 1.3 (Section 1, lines 172–180) and at the end of the very next clause ($G(n + 1, m)$). Writing $G(n, m + 1)$ transposes the ambient and subspace parameters (for $m = n$, $G(n, n + 1)$ is empty, and for $m < n$ its subspaces have ambient dimension $n$ and linear dimension $m + 1$ rather than $m$ in $\mathbb{R}^{n + 1}$).
   - **Overbroad arbitrary-subset sharpness condition ($A \subset W$ vs. $A = W$ or vertical lines)**: For $2 \le m \le n$, every non-horizontal $m$-plane $W \in G(n + 1, m)$ intersects the horizontal hyperplane $H_n = \mathbb{R}^n \times \{0\}$ in a nontrivial linear subspace $W \cap H_n$ of dimension $m - 1 \ge 1$. Consequently, one can take $A \subset W \cap H_n \subset W$ to be a compact horizontal unit segment. Such a set $A$ satisfies $\dim_E A = 1$ and lies inside $H_n$, so $\dim A = \dim_E A = 1$ (`parabolicDim_eq_dimH_of_isHorizontalSubspace`). However, by Theorem 1.3(2) (`projplanesint_part2`), $\gamma_{n + 1, m}$-almost every $V \in G(n + 1, m)$ is non-horizontal and gives
     $$\dim P_V(A) = 2 \dim_E P_V(A) = 2 \dim_E A = 2 \ne 1 = \dim A.$$
     Thus the general subset hypothesis $A \subset W$ is insufficient for $\dim P_V(A) = \dim A$ when $2 \le m \le n$. Sharpness holds when $A = W$ is the **full** non-horizontal $m$-plane (so $\dim A = m + 1$) or when $A$ is a Borel subset of the vertical $t$-axis $T = \{(0, t) : t \in \mathbb{R}\}$ (where $\dim A = 2 \dim_E A \le 2$).

3. **Compiling genuine-carrier Lean counterexample (`Papers/arxiv_2606_27191/GeneralPlaneProjections.lean`)**:
   - `Papers.arxiv_2606_27191.remark54_subspace_counterexample`: for every $n, m$ with $2 \le m \le n$, constructs a concrete non-horizontal projection `W_proj : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m` and a compact Borel horizontal line segment `A ⊆ LinearMap.range W_proj.1.toLinearMap` with `parabolicDim A = 1`, proving that for $\gamma_{n + 1, m}$-almost every `V`, `parabolicDim (V.1 '' A) = 2` and `parabolicDim (V.1 '' A) ≠ parabolicDim A`.

4. **Sharp amended theorems (`Papers/arxiv_2606_27191/GeneralPlaneProjections.lean`)**:
   - `Papers.arxiv_2606_27191.remark54_valid_full_subspace`: for all $1 \le m \le n$ and every non-horizontal $W \in G(n + 1, m)$, taking $A = W$ gives $\dim A = m + 1$ and $\dim P_V(A) = \dim A$ for $\gamma_{n + 1, m}$-almost every $V \in G(n + 1, m)$.
   - `Papers.arxiv_2606_27191.remark54_sharpness_vertical_line`: for all $1 \le m \le n$ and any Borel subset $A \subseteq T$ of the vertical $t$-axis, $\dim A \le 2$, $\dim_E A \le 1$, $\dim A = 2 \dim_E A$, and $\dim P_V(A) = \dim A$ for $\gamma_{n + 1, m}$-almost every $V \in G(n + 1, m)$.

## Source & Attribution

- **Title**: *On the parabolic Hausdorff dimension of orthogonal projections*
- **Author(s)**: Terence L. J. Harris, Pertti Mattila
- **Copyright**: Copyright © 2026 Terence L. J. Harris, Pertti Mattila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27191 (`arXiv:2606.27191v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled theorems, lemmas, dimension comparisons, homogeneous and general subspace projection bounds, Fourier-analytic estimates in $\mathbb{P}^2$, sharpness examples, and remarks in `main.tex` (`arXiv:2606.27191`, 914 compiled lines). Every theorem in `Papers.arxiv_2606_27191` and in the companion library module `PaperLib.MeasureTheory.Geometric.MarstrandProjection` is verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero megatheorems, and zero open conjecture hypotheses.

All declarations in `Papers/arxiv_2606_27191/` reside strictly inside `namespace Papers.arxiv_2606_27191` and build on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Ambient Euclidean space `EuclideanSpace ℝ (Fin (n + 1))`, Euclidean Hausdorff measure `μH[s]` and dimension `dimH`, and Lebesgue measure `volume` (`Mathlib`).
- Orthogonal projection Grassmannian `MeasureTheory.projectionGrassmannian`, $O(N)$-invariant Haar probability measure `MeasureTheory.grassmannianMeasure`, and orthogonal complement equivalence `MeasureTheory.orthComplProjEquiv` (`PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian`, `GrassmannianMeasure`).
- Marstrand's projection theorem and Grassmannian small-ball / negative-moment bounds (`PaperLib.MeasureTheory.Geometric.MarstrandProjection`).
- Uniform sphere probability measure `TauCeti.Probability.uniformSphereMeasure`, spherical polar disintegration `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`, and Beta distribution identities (`TauCeti`).
- Borel/analytic Frostman lemmas, weighted symbolic metric spaces `PiNat.weightedSymMetricSpace`, and spectral Fourier measures `MeasureTheory.fourierMeasure` (`PaperLib`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib/MeasureTheory/Geometric/MarstrandProjection.lean` | Paper-independent Grassmannian small-ball and negative-moment bounds (Equations (2.5)–(2.6)), Beta projection law, subcritical negative moments, and Marstrand's projection theorem (`ae_dimH_image_proj_eq`, `ae_hausdorffMeasure_image_proj_pos`) for analytic and Borel sets. |
| `Papers/arxiv_2606_27191.lean` | Pure re-export umbrella for all 20 paper modules. |
| `Defs.lean` | Spatial/time splitting (`spatialPart`, `timePart`, `mkSpaceTime`), parabolic gauge `parabolicNorm`, metric space `ParabolicSpace n`, canonical homeomorphism `toParabolic`, parabolic balls, diameter `parabolicDiam`, dimension `parabolicDim`, and anisotropic dilations `parabolicDilate`. |
| `ParabolicPotentials.lean` | Horizontal plane `horizontalPlane`, vertical axis `verticalAxis`, `IsHorizontalSubspace`, `IsVerticalSubspace`, `IsParabolicHomogeneous`, Grassmannian lifts `liftHorizontalProj` / `verticalLiftProj`, Frostman measure class `IsSupportedFiniteMeasure`, `parabolicGrowth`, `parabolicKernel`, `parabolicEnergy`, `euclideanEnergy`, and `quarticKernel`. |
| `DimensionComparison.lean` | Covering infimum formula `parabolicDim_eq_iInf_covering`, small-scale metric/diameter bounds (Equation (3.1)), and ambient Euclidean–parabolic Hausdorff dimension inequalities (Equations (3.2)–(3.4)). |
| `SubspaceDimension.lean` | Exact dimensions `parabolicDim_univ` ($\dim \mathbb{P}^n = n + 2$), horizontal and non-horizontal $m$-plane dimensions ($\dim V \in \{m, m + 1\}$), local parabolic bi-Lipschitz coordinate splitting `nonHorizontalCoordEquiv`, and $\dim B = 2 \dim_E B$ on non-horizontal lines. |
| `ParabolicFrostman.lean` | Parabolic Borel Frostman lemma via `PiNat.weightedSymMetricSpace`, energy finiteness bounds, and the three supremum characterizations `parabolicDim_eq_iSup_parabolicGrowth` (Equation (2.1)), `parabolicDim_eq_iSup_parabolicEnergy` (Equation (2.2)), and `parabolicDim_eq_iSup_parabolicGrowth_and_energy` (Equation (2.3)). |
| `GrassmannianLemmas.lean` | Bridges to `MarstrandProjection`, orthogonal complement symmetry (Equation (2.4)), sphere tail bound (Equation (2.7)), Lemma 2.1 (`gamma1_inv_norm_proj_add_le`, `gamma1_inv_norm_proj_le`), and Lemma 2.2 meridian disintegration (`spherele_collarSphere`). |
| `HomogeneousProjections.lean` | Characterization `isParabolicHomogeneous_iff_horizontal_or_vertical`, `1`-Lipschitz and deterministic dimension bounds, Theorem 4.1 (`projhom1_parabolicDim_ge`, `projhom1_volume_pos`), and Theorem 4.2 (`projhom2_part1`, `projhom2_part2`, `projhom2_part3`). |
| `HomogeneousSharpness.lean` | Vertical product formula `parabolicDim_timeSet_eq`, cylinder sharpness `projhom1_sharp_cylinder`, horizontal sharpness `projhom2_sharp_horizontal`, and product sharpness with Lebesgue-null full-dimension witness `projhom2_sharp_product_null`. |
| `GeneralLineAndBundle.lean` | Almost-everywhere non-horizontality `ae_not_isHorizontalSubspace`, Theorem 5.1 (`projlines_parabolicDim_ge`, `projlines_volume_pos`), vertical orthogonal complement `orthSubspaceIso`, and sphere-bundle plane parameterization `planeFromPair`. |
| `GrassmannianBundle.lean` | Construction of the sphere-bundle Grassmannian measure `bundleGrassmannianMeasure` ($\lambda_{n+1,m}$, Equation (5.1)), open collars `bundleCollar` ($G_c$), and $\gamma_{n+1, m}$-collar exhaustion (Equation (5.2)). |
| `GrassmannianBundleEquiv.lean` | Exact $\mathrm{Beta}$ laws under $\gamma_{n+1,m}$ and $\lambda_{n+1,m}$, $\lambda_{n+1,m}$-collar exhaustion, and Lemma 5.2 mutual absolute continuity (`bundleGrassmannianMeasure_eq_zero_iff`, `ae_bundleGrassmannianMeasure_iff`). |
| `GeneralPlaneSublevel.lean` | Collar sublevel inclusion `bundleCollar_sublevel_subset` (Equation (5.3)), Euclidean-denominator sublevel estimate `bundleGrassmannianMeasure_parabolicNorm_lt_le` (Equation (5.4)), and parabolic-denominator estimate (Equation (5.5)). |
| `GeneralPlaneProjections.lean` | Negative-moment layer-cake bounds, Theorem 5.3 (`projplanes`), Theorem 1.3 (`projplanesint`), sharpness of $\dim A > m + 1$ (`projplanesint_part3_sharp`), and Remarks 5.4 counterexample and repairs. |
| `QuarticFourierIntegrals.lean` | Heat-quartic Schwartz profile `realFourierH1Schwartz`, Gamma subordination definition of `quarticFourierKernel`, local integrability of `quarticKernel`, and distributional Fourier transform identity `integral_quarticKernel_mul_fourier`. |
| `QuarticFourierKernel.lean` | Proof of Remark 6.1 and Equation (6.20): smoothness away from $0$, anisotropic homogeneity, Gressman–Stein upper bound `exists_abs_quarticFourierKernel_le`, and $n = 1$ strict positivity `quarticFourierKernel_pos` and equivalence `exists_quarticFourierKernel_equiv`. |
| `PlanarSurfaceCoords.lean` | Hemisphere collar `planarSphereCollar`, Grassmannian collar `planarGrassmannianCollar`, pushforward identity `map_normalPlaneProj_uniformSphereMeasure`, rotating frame `(frameV1, frameV2)`, coordinate map `planarCoordMap`, and bounded parabolic-quartic equivalence. |
| `PlanarSurfaceBounds.lean` | Meridian frame evaluation, single-slab and joint two-slab spherical measure bounds (`planarSphereCollar_abs_inner_frameV2_le`, `planarSphereCollar_abs_inner_frameV1_frameV2_le`), integrated dyadic inverse-max bounds, and cylinder covering measure bound `measure_cylinder_le_of_parabolicGrowth`. |
| `PlanarFourierReduction.lean` | Scaling invariance `parabolicDim_image_smul`, normalized Frostman measure `exists_rescaled_frostman_measure`, Gaussian Schwartz mollification `quarticEnergy_le_fourierEnergy`, dyadic frequency decomposition `fourier_collar_le_dyadic_sum`, oscillatory box decay, and small-scale bound. |
| `PlanarDyadicSummation.lean` | Four-case dyadic summation over parabolic and Euclidean scales (Equations (6.9), (6.10), (6.14), (6.16), and (6.17)), proving `lintegral_planarSphereCollar_planarFreqBox_growth_le` and collar energy finiteness `lintegral_planarGrassmannianCollar_parabolicEnergy_lt_top`. |
| `PlanarParabolicProjections.lean` | Complete proof of Theorem 1.2 (`projn2_part1_planar`, `projn2_part1`, `projn2_part2`, `projn2`) and joint intended-domain non-vacuity witnesses (`projn2_part1_witness_fractal`, `projn2_part2_witness_ball`). |

## Source Correspondence Table

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (lines 147–151) | `MeasureTheory.ae_dimH_image_proj_eq`, `MeasureTheory.ae_hausdorffMeasure_image_proj_pos`, `marstrand_projection_dimH`, `marstrand_projection_volume_pos` | Marstrand's projection theorem in `MarstrandProjection.lean` and paper bridges in `GrassmannianLemmas.lean`. |
| Section 1, Theorem 1.2 (lines 162–168) | `projn2_part1_planar`, `projn2_part1`, `projn2_part2`, `projn2`, `projn2_part1_witness_fractal`, `projn2_part2_witness_ball` | Full dichotomy for $m \in \{1, 2\}$ in $\mathbb{P}^2$, plus compact $2 < \dim A < 3$ fractal witness and unit-ball witness. |
| Section 1, Theorem 1.3 (lines 172–180) | `projplanesint_part1`, `projplanesint_part2`, `projplanesint_part3`, `projplanesint` | General $1 \le m \le n$ bounds for $\dim A \le 2$, $\dim_E A \le 1$, and $\dim A > m + 1$. |
| Section 1, sharpness of $\dim A > m + 1$ (line 184) | `projplanesint_part3_sharp` | Borel set $A \subset \mathbb{P}^n$ with $\dim A = m + 1$ and $\mathcal{L}^m(P_V(A)) = 0$ for every $V \in G(n+1, m)$. |
| Sections 1 & 2, ambient & subspace dimensions (lines 158–159, 227, 262) | `parabolicDim_univ`, `parabolicDim_range_of_isHorizontalSubspace`, `parabolicDim_range_of_not_isHorizontalSubspace` | $\dim \mathbb{P}^n = n + 2$; $\dim V = m$ for horizontal $V$ and $\dim V = m + 1$ for non-horizontal $V$. |
| Section 2, parabolic metric, $\mathcal{M}(A)$, energies (lines 211–268) | `parabolicNorm`, `ParabolicSpace`, `parabolicDim`, `IsSupportedFiniteMeasure`, `parabolicGrowth`, `parabolicKernel`, `parabolicEnergy`, `euclideanEnergy` | Core metric, Frostman measure class, growth constant $c_s(\mu)$, and Riesz energies $I_s(\mu)$, $I_{E, s}(\mu)$. |
| Section 2, Equations (2.1)–(2.3) (lines 238–245) | `parabolicDim_eq_iSup_parabolicGrowth`, `parabolicDim_eq_iSup_parabolicEnergy`, `parabolicDim_eq_iSup_parabolicGrowth_and_energy` | Three-way Frostman and energy characterizations of `parabolicDim` for Borel sets. |
| Section 2, Equations (2.4)–(2.7) (lines 263–284) | `grassmannianMeasure_orthCompl_preimage`, `grassmannian_norm_proj_lt_le`, `lintegral_grassmannian_norm_proj_rpow_neg_le`, `sphere_abs_inner_lt_le` | Grassmannian duality, small-ball bounds, and subcritical negative-moment estimates. |
| Section 2, Lemma 2.1 (lines 288–320) | `gamma1_inv_norm_proj_add_le`, `integral_gamma1_inv_norm_proj_add_le`, `gamma1_inv_norm_proj_le` | Shifted inverse projection integral bound for $1 \le k \le n - 1$ and critical bound for $k \ge 2$. |
| Section 2, Lemma 2.2 (lines 324–337) | `collarSphere`, `meridianCircle`, `lintegral_uniformSphereMeasure_meridian`, `spherele_collarSphere` | Polar meridian disintegration on $S^k_c \subset \mathbb{R}^k \times \mathbb{R}$. |
| Section 3, Equations (3.1)–(3.4) and subspace bounds (lines 341–367) | `norm_le_parabolicNorm_of_lt_one`, `parabolicNorm_le_two_mul_sqrt_norm`, `diam_le_parabolicDiam`, `parabolicDiam_le_two_mul_sqrt_diam`, `dimH_le_parabolicDim`, `parabolicDim_le_two_mul_dimH`, `parabolicDim_le_dimH_add_one`, `two_mul_dimH_sub_le_parabolicDim`, `two_mul_dimH_sub_le_parabolicDim_of_not_isHorizontalSubspace` | Small-scale distance/diameter bounds and ambient/subspace Euclidean–parabolic dimension comparison inequalities. |
| Section 4, homogeneous subspaces & deterministic bounds (lines 370–383) | `isParabolicHomogeneous_iff_horizontal_or_vertical`, `lipschitz_toParabolic_of_isParabolicHomogeneous`, `parabolicDim_image_ge_of_isParabolicHomogeneous`, `parabolicDim_sub_two_le_parabolicDim_horizontalProj` | Classification of dilation-invariant subspaces, `1`-Lipschitz property, and codimension lower bounds. |
| Section 4, Theorem 4.1 (lines 385–395) | `projhom1_parabolicDim_ge`, `projhom1_hausdorffMeasure_pos`, `projhom1_volume_pos`, `projhom1_sharp_cylinder` | Projections onto horizontal $m$-planes $G(H_n, m)$ and cylinder sharpness $A = B \times \mathbb{R}$. |
| Section 4, Theorem 4.2 (lines 397–428) | `projhom2_part1`, `projhom2_part2`, `projhom2_part3`, `projhom2_sharp_horizontal`, `projhom2_sharp_product`, `projhom2_sharp_product_null` | Projections onto vertical $(m+1)$-planes $V_W$ and sharpness examples including Lebesgue-null full-dimension witness. |
| Section 5, Theorem 5.1 (lines 434–454) | `parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line`, `projlines_parabolicDim_ge`, `projlines_volume_pos` | Non-horizontal line doubling and generic line projections ($m = 1$). |
| Section 5, bundle parameterization and Equations (5.1)–(5.2) (lines 456–472) | `planeFromPair`, `bundleGrassmannianMeasure`, `bundleCollar`, `grassmannianMeasure_compl_iUnion_bundleCollar_eq_zero`, `bundleGrassmannianMeasure_compl_iUnion_bundleCollar_eq_zero` | Sphere-bundle measure $\lambda_{n+1,m}$, open collars $G_c$, and collar exhaustion. |
| Section 5, Lemma 5.2 (lines 474–482) | `bundleGrassmannianMeasure_eq_zero_iff`, `ae_bundleGrassmannianMeasure_iff` | Mutual absolute continuity $\lambda_{n+1,m} \sim \gamma_{n+1,m}$. |
| Section 5, Equations (5.3)–(5.5) (lines 498–581) | `bundleCollar_sublevel_subset`, `bundleGrassmannianMeasure_parabolicNorm_lt_le`, `bundleGrassmannianMeasure_parabolicNorm_lt_le_parabolicNorm_sq` | Collar sublevel inclusion and Euclidean/parabolic sublevel measure bounds on $G_c$. |
| Section 5, Theorem 5.3 (lines 486–605) | `lintegral_bundleCollar_parabolicKernel_le`, `lintegral_bundleCollar_parabolicKernel_two_mul_le`, `projplanes_part1`, `projplanes_part2`, `projplanes_part3`, `projplanes` | Layer-cake collar negative moments and $2 \le m \le n$ orthogonal projection theorem. |
| Section 5, Remarks 5.4 (lines 607–613) | `remark54_subspace_counterexample`, `remark54_valid_full_subspace`, `remark54_sharpness_vertical_line` | Counterexample to arbitrary $A \subset W$ claim and adjusted formulations ($A = W$ and $A \subseteq T$). |
| Section 6, collar geometry & frame (lines 622–643) | `planarSphereCollar`, `planarGrassmannianCollar`, `frameV1`, `frameV2`, `planarCoordMap`, `parabolicNorm_normalPlaneProj_equiv` | Planar sphere/Grassmannian collars, rotating frame $(v_1, v_2)$, and parabolic-quartic equivalence. |
| Section 6, Remark 6.1 and Equation (6.20) (lines 644–653, 797–803) | `quarticKernel`, `quarticFourierKernel`, `integral_quarticKernel_mul_fourier`, `contDiffOn_quarticFourierKernel`, `quarticFourierKernel_anisotropicDilate`, `exists_abs_quarticFourierKernel_le`, `quarticFourierKernel_pos`, `exists_quarticFourierKernel_equiv` | Gamma subordination, distributional Fourier identity, Gressman–Stein upper bound ($0 < s < n+2$), and $n=1$ positivity/equivalence ($1 < s < 3$). |
| Section 6, Fourier reduction, dyadic cases & proof of Theorem 1.2 (lines 622–795) | `exists_rescaled_frostman_measure`, `quarticEnergy_le_fourierEnergy`, `fourier_collar_le_dyadic_sum`, `norm_integral_planarFreqBox_le`, `planarSphereCollar_abs_inner_frameV1_frameV2_le`, `measure_cylinder_le_of_parabolicGrowth`, `lintegral_planarSphereCollar_planarFreqBox_growth_le`, `lintegral_planarGrassmannianCollar_parabolicEnergy_lt_top` | Scaling reduction, Gaussian mollification, spherical slab & cylinder covering bounds, and four-case dyadic summation (Equations (6.9), (6.10), (6.14), (6.16), and (6.17)). |
