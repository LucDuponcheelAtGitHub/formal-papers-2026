# Sharp Antipode–Neighbor Bounds in Every Dimension (`arXiv:2610.14037`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: Samuel Korsky, *"Sharp Antipode–Neighbor Bounds in Every Dimension"* (`arXiv:2610.14037v1`, submitted `2026-10-02`, updated `2026-10-14`; compiled source `Antipodes_3.tex`, manuscript `\date{August 17, 2026}`, lines 1–1191 through `\end{document}` at line 1190).

None. All definitions, lemmas, propositions, theorems, corollaries, and sharpness statements in the compiled manuscript formalized directly under standard Lean axioms without mathematical discrepancies.

## Source & Attribution

- **Title**: *Sharp Antipode-Neighbor Bounds in Every Dimension*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14037v1 (`arXiv:2610.14037v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory contains a complete Lean 4 formalization—verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s—of Samuel Korsky's preprint *"Sharp Antipode–Neighbor Bounds in Every Dimension"* (`arXiv:2610.14037v1`, submitted `2026-10-02`, updated `2026-10-14`; compiled LaTeX source `Antipodes_3.tex`, dated `August 17, 2026`).

All paper-specific definitions, lemmas, theorems, and witnesses live in `namespace Papers.arxiv_2610_14037` and are re-exported by [`Papers/arxiv-2610.14037.lean`](Papers/arxiv_2610_14037/). Every formalizable theorem, proposition, lemma, corollary, and sharpness construction from Sections 1–5 of `Antipodes_3.tex` is mechanized faithfully:

- **Main Weighted & Discrete Bounds (Sections 1 & 5)**: For every $d \ge 1$, there exists $c_d > 0$ depending only on $d$ such that for every finite Borel measure $\mu$ on $\mathbb{R}^d$ with compact support satisfying $\mathrm{diam}(\mathrm{supp}\,\mu) \le 1$ and every $0 < \varepsilon < 1$,
  $$\mathcal{N}_\varepsilon(\mu) \ge c_d\,\varepsilon^{(d-1)/2}\,\mathcal{A}_\varepsilon(\mu),$$
  and in particular for every finite $P \subset \mathbb{R}^d$ with $\mathrm{diam}(P) \le 1$,
  $$\mathcal{N}_\varepsilon(P) \ge c_d\,\varepsilon^{(d-1)/2}\,\mathcal{A}_\varepsilon(P).$$
- **Biconvex Schur Estimate (Section 2)**: Weighted Schur $L^2$ operator bound (`4 √R`) for biconvex $\{0,1\}$-kernels on a compact interval times a finite linear order under a rectangle-measure condition.
- **Fenchel–Young Incidence Bounds (Section 3)**: 1D cross-difference identity and multidimensional inductive $L^2$ operator bound (`8^m (1 + η/δ)^{m/2}`) for small restricted Fenchel–Young gaps on $[-1, 1]^m$ against a finite $\delta\mathbb{Z}^m$ lattice.
- **Gnomonic Coordinates & Supporting-Cap Bound (Section 4)**: Exact spherical Jacobian across the $2d$ signed coordinate sectors away from the tie set, and the uniform $L^2(S^{d-1})$ operator bound (`C_d (1 + τ/δ)^{d/2}`) for supporting-direction caps $\Omega_K(z, \tau)$.
- **Sharpness & U-Statistic SLLN (Section 1)**: Explicit sharpness on $\{-1/2, 1/2\}$ ($d = 1$) and the radius-$1/2$ sphere measure ($d \ge 2$), exponent optimality for every $\alpha < (d - 1)/2$, distance-level set nullity, almost-sure distinctness, and $U$-statistic strong law yielding finite optimal point sets.

## Section-to-Module Map

| Source section / label | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (counts, measures, counting bridge) | [`CommonDirections.lean`](Papers/arxiv_2610_14037/CommonDirections.lean) | `neighborCount`, `antipodeCount`, `neighborMeasure`, `antipodeMeasure`, `countingMeasure`, `neighborMeasure_countingMeasure`, `antipodeMeasure_countingMeasure` |
| Section 1 (`thm:weighted`, `cor:main`) & Section 5 proof | [`MainTheorem.lean`](Papers/arxiv_2610_14037/MainTheorem.lean) | `weighted_antipode_neighbor_bound`, `sharp_antipode_neighbor_bound`, `mainTheorem_witnesses` |
| Section 1 (*Sharpness*, `eq:spherical-sharpness`) | [`Sharpness.lean`](Papers/arxiv_2610_14037/Sharpness.lean) | `sharpOneDimFinset`, `sharpOneDimMeasure`, `sharpSphereMeasure`, `sharpSphereMeasure_neighbor_asymptotics`, `sharpSphereMeasure_antipode_asymptotics`, `sharpSphereMeasure_exponent_optimal`, `sharpSphereMeasure_prod_dist_eq_zero`, `ae_tendsto_neighborCount_div_sq`, `ae_tendsto_antipodeCount_div_sq`, `exists_finset_sharp_antipode_neighbor` |
| Section 2 (`lem:biconvex`, `eq:biconvex-norm`) | [`BiconvexSchur.lean`](Papers/arxiv_2610_14037/BiconvexSchur.lean) | `IsBiconvexKernel`, `biconvexOp`, `biconvex_schur_sq_le`, `biconvex_schur_norm_le`, `biconvex_witness_two_by_two` |
| Section 3 (`prop:one-dimensional`, `thm:fenchel-bound`, `eq:cross-difference`) | [`FenchelYoung.lean`](Papers/arxiv_2610_14037/FenchelYoung.lean) | `isGridPoint`, `restrictedConj`, `fenchelGap`, `fenchelGapReal_cross_diff`, `one_dim_fenchel_bound`, `fenchel_bound_sq`, `fenchel_bound_norm`, `fenchel_witness_dim_two` |
| Section 4 (gnomonic charts, `eq:gnomonic-chart`) | [`GnomonicChart.lean`](Papers/arxiv_2610_14037/GnomonicChart.lean) | `openUnitCube`, `closedUnitCube`, `gnomonicCoord`, `posLastSector`, `signedCoordSector`, `tieSet`, `signedCoordPermEquiv`, `toSphere_volume_tieSet_eq_zero`, `toSphere_gnomonicCoord_image`, `integral_toSphere_le_sum_closedUnitCube` |
| Section 4 (`prop:cap-bound`, `eq:cap-bound`) | [`SupportingCaps.lean`](Papers/arxiv_2610_14037/SupportingCaps.lean) | `supportingCapOp`, `continuous_supportFun`, `supporting_cap_l2_bound_sq`, `supporting_cap_l2_bound`, `supportingCap_witness_dim_two` |
| Section 5 (`lem:common-directions`, $\varepsilon \ge 1/10$, $d = 1$) | [`CommonDirections.lean`](Papers/arxiv_2610_14037/CommonDirections.lean) | `supportFun`, `directionalWidth`, `supportingCap`, `directionalWidth_le_diam`, `angle_ball_subset_supportingCap_inter_neg`, `weighted_antipode_neighbor_of_one_tenth_le`, `weighted_antipode_neighbor_dim_one` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_14037'
lake exe axioms --module 'Papers.arxiv_2610_14037'
```
