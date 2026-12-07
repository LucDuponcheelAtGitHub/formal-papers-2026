# Formalization of *Cosmological Correlators from Generating Potentials and Projective Geometry* (`arXiv:2610.08915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes on statement discrepancies observed against the compiled LaTeX source of
Aswini Bala, Sachin Jain, and Deep Mazumdar, *Cosmological Correlators from Generating Potentials
and Projective Geometry* (`arXiv:2610.08915v1`, `main.tex`).

### 1. Missing $2^{s-1}$ Normalization Factor in the Two-Point Generating Formula

- **Source location**: Section 3, Footnote 1 (`main.tex:201-208`, `arXiv:2610.08915v1`).
- **Source statement**: For two points with $\Phi_2 = -\log \mathcal{K}_2$ and $D_2 = -\frac{1}{c_{12}}\partial_{c_{12}}$, Footnote 1 states
  $$f_2^{(s)} = \frac{\mathcal{K}_2}{(s-1)!}\,(D_2)^s\,\Phi_2 = \left(\frac{1}{\mathcal{K}_2}\right)^{2s-1}, \qquad F_2^{++}(C) = \frac{(\bar{1}\bar{2})^{2s}}{\mathcal{K}_2^{2s-1}}.$$
- **Note**: Writing $x = \mathcal{K}_2 = c_{12} > 0$, one finds
  $$D_2 \Phi_2 = x^{-2}, \qquad D_2^2 \Phi_2 = \left(-\frac{1}{x}\partial_x\right)(x^{-2}) = 2 x^{-4},$$
  and by induction on $s \ge 1$ (`Papers.arxiv_2610_08915.twoPointDeriv_iterate_phi`),
  $$(D_2^s \Phi_2)(x) = 2^{s-1}(s-1)!\, x^{-2s}.$$
  Multiplying by $x / (s - 1)!$ yields $2^{s-1} x^{-(2s-1)}$, which equals $x^{-(2s-1)}$ at $s = 1$ ($2^0 = 1$) but omits a factor of $2^{s-1}$ for all $s \ge 2$. (In addition, under the right-branch gauge convention $C_2 = (\mathbf{1}_{2\times 2} \mid -c_{2\times 2})$ from `main.tex:181`, the minor $(1\,\bar{1})$ equals $-c_{12}$ by `Papers.arxiv_2610_08915.twoPointKMatrix_swap_eq_of_skew`, whereas $(\bar{1}\,1) = c_{12}$ by `Papers.arxiv_2610_08915.twoPointKMatrix_eq_of_skew`; taking $\mathcal{K}_2 = (\bar{1}\,1) = c_{12} > 0$ keeps $\Phi_2 = -\log \mathcal{K}_2$ real-valued without altering the factor $2^{s-1}$ in $D_2^s \Phi_2$.)
- **Formalized counterexample**: `Papers.arxiv_2610_08915.twoPoint_footnote_counterexample` (proved under standard Lean axioms in `Papers/arxiv_2610_08915/OrthogonalGrassmannian.lean`) shows at $s = 2$ and $x = 1 > 0$ that
  $$\frac{1}{(2-1)!}\,(D_2^2 \Phi_2)(1) = 2 \neq 1 = (1^{-1})^{2\cdot 2 - 1}.$$
- **Amended normalization**: Rescaling by $2^{s-1}$,
  $$f_2^{(s)} = \frac{x}{2^{s-1}(s-1)!}\,(D_2^s \Phi_2)(x)$$
  (`Papers.arxiv_2610_08915.twoPointStripped`), satisfies `twoPointStripped_eq`:
  $$f_2^{(s)} = (x^{-1})^{2s-1}$$
  for all $s \ge 1$ and $x > 0$, restoring $F_2^{++} = (\bar{1}\bar{2})^{2s} / \mathcal{K}_2^{2s-1}$ (`Papers.arxiv_2610_08915.twoPointCorrelator_eq` and `twoPointCorrelator_gauge`).

## Source & Attribution

- **Title**: *Cosmological Correlators from Generating Potentials and Projective Geometry*
- **Author(s)**: Aswini Bala, Sachin Jain, Deep Mazumdar
- **Copyright**: Copyright © 2026 Aswini Bala, Sachin Jain, Deep Mazumdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08915 (`arXiv:2610.08915v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are contained in `namespace Papers.arxiv_2610_08915` and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatizations.

This formalization covers all algebraic, analytic, projective-geometric, and differential-form statements in Sections 2–9 (including Figure 1 and Footnotes 1–7) of the compiled source `main.tex` (`arXiv:2610.08915v1`):

- **Equation (1) (`main.tex:170-172`)**: The path-integral expression $\psi_n(\Lambda) = \int \frac{d^{n\times 2n} C}{\mathrm{Vol}\,GL(n)}\,\delta(C\cdot Q\cdot C^T)\delta(C\cdot\Lambda)F_n(C)$ is formal physics background cited from the cosmological Grassmannian literature rather than a measure-theoretic integral theorem; the underlying orthogonal Grassmannian metric $Q$, right-branch gauge $C_n = (\mathbf{1}_{n\times n} \mid -c_{n\times n})$, orthogonality characterization $C Q C^T = 0 \iff c^T = -c \iff c \in \mathrm{skewAdjoint}$, minors, and all subsequent mathematical constructions and identities in Sections 2–9 are formalized in full.
- **Section 3 Footnote 1 (`main.tex:201-208`)**: As documented in `## Formalization Notes`, the stated two-point normalization $f_2^{(s)} = \frac{\mathcal{K}_2}{(s-1)!} D_2^s \Phi_2 = (1/\mathcal{K}_2)^{2s-1}$ omits a factor of $2^{s-1}$ for $s \ge 2$. Both the explicit $s = 2, x = 1$ counterexample (`twoPoint_footnote_counterexample`) and the sharp amended identity (`twoPointStripped_eq`) are proved under standard Lean axioms, and the minor column-ordering sign `(bar 1 1) = c_{12}` vs. `(1 bar 1) = -c_{12}` under $C_2 = (\mathbf{1} \mid -c)$ is recorded (`twoPointKMatrix_eq_of_skew`, `twoPointKMatrix_swap_eq_of_skew`).
- **Section 4 Footnote 3 (`main.tex:495-497`)**: The parenthetical display for $D_U$ omits the $(\partial_{\widetilde{S}} - \partial_{\widetilde{T}})$ factor that appears in full in Section 8 (`main.tex:651`), and the full relation `channelOp_eq_tildeChannelOp` is proved for all three channels.
- **Section 9 Discussion (`main.tex:660-694`)**: Higher-point ($n \ge 5$) extensions, flat-space gravituhedron analogies, and general master-function kinematic flow $d\mathbf{I} = \sum_\alpha M_\alpha\, d\log L_\alpha\,\mathbf{I}$ are open physics outlook remarks; the concrete four-point associahedron boundary residue and the $d\Phi_4$ expansion into $d\log$ forms are formalized directly.

## Module Map

- [`Papers/arxiv_2610_08915.lean`](Papers/arxiv_2610_08915/): Umbrella module re-exporting the four formalization modules.
- [`Papers/arxiv_2610_08915/OrthogonalGrassmannian.lean`](Papers/arxiv_2610_08915/OrthogonalGrassmannian.lean): Sections 2–3 and Footnote 1.
  - Orthogonal Grassmannian gauge: `kinematicMetric`, `rightBranchGauge`, `rightBranchGauge_mul_metric_mul_transpose`, `rightBranchGauge_orthogonal_iff`, `rightBranchGauge_orthogonal_iff_mem_skewAdjoint`, `minor`, `rightBranchGauge_barred_minor`, and skew-symmetric non-vacuity witnesses `nonvacuity_ogr_two`, `nonvacuity_ogr_three`, `nonvacuity_ogr_four`.
  - Three-point generating potential: `threePointKMatrix`, `threePointKMatrix_eq_of_skew`, `threePointHelicityMinor_gauge`, `threePointK`, `threePointPhi`, `threePointDeriv`, `threePointDeriv_K`, `threePointDeriv_iterate_phi`, `threePointStripped_eq`, `threePointCorrelator_eq`, `threePointYMAllPlus_eq`, `threePointYMAllPlus_gauge`, and the positive-orthant 3-form `threePointOmega_eq_exp_phi3` (`dlogCoord3_eq_extDeriv_log`, `threePointOmega_basis`).
  - Two-point potential & Footnote 1: `twoPointKMatrix`, `twoPointPhi`, `twoPointDeriv`, `twoPointOmega_eq_dlog`, `twoPointDeriv_iterate_phi`, `twoPoint_footnote_counterexample`, `twoPointStripped_eq`, `twoPointCorrelator_eq`, `twoPointCorrelator_gauge`.
- [`Papers/arxiv_2610_08915/ProjectiveTriangle.lean`](Papers/arxiv_2610_08915/ProjectiveTriangle.lean): Section 4, Figure 1, and Footnotes 2–5.
  - Mandelstam parameterization and chamber: `mandelstamFromSkew`, `exists_skewAdjoint_mandelstamFromSkew_eq`, `witnessSkewMatrix`, `sigma`, `delta`, `IsPositiveChamber`, `isPositiveChamber_mandelstamFromSkew_witness`.
  - Projective triangle and Figure 1 dictionary: `barycentricFun`, `barycentricSimplex` (in `Convexity.StdSimplex`), `barycentricFun_eq_one_iff`, `barycentricSimplex_eq_single_iff`, opposite-edge characterizations (`barycentricFun_one_add_two_eq_one_iff`, `barycentricFun_two_add_zero_eq_one_iff`, `barycentricFun_zero_add_one_eq_one_iff`), and relative boundary `barycentricFun_mem_stdSimplexBoundary_iff` via `TauCeti.stdSimplexBoundary`.
  - Generating potential and 2-form: `phi4`, `phi4Triangle`, `phi4_eq_phi4Triangle`, `phi4_smul_eq`, `phi4_perm`, `contDiffAt_phi4`, `hasFDerivAt_phi4`, `openTriangle2D`, `omega4`, `dlogRatio1`, `dlogRatio2`, `dlogRatio_wedge_eq_omega4`, `omega4_eq_exp_two_phi4`.
  - Directional channel operators: `channelDir`, `tildeDir`, `channelOp`, `tildeChannelOp`, `channelOp_eq_tildeChannelOp`, `channelOp_sum_eq_zero`, `hasDerivAt_edgeTranslation`, `edgeTranslation_closure`.
- [`Papers/arxiv_2610_08915/GluonAndGraviton.lean`](Papers/arxiv_2610_08915/GluonAndGraviton.lean): Sections 5–6 and Footnotes 6–7.
  - Yang–Mills correlators and color identities: `gluonNumerator` (`gluonNumerator_zero_eq`, `gluonNumerator_one_eq`, `gluonNumerator_two_eq`), kinematic Jacobi identity `gluonKinJacobi`, `fourPointYM_eq_expanded`, `colorOrderedYM` (`colorOrderedYM_eq_partial_divisors`, `colorOrderedYM_eq_deriv_U`, `colorOrderedYM_cyc1`, `colorOrderedYM_cyc2`), Euler homogeneity operator `eulerOp` (`eulerOp_eq_zero_of_homog`, `eulerOp_phi4_eq_zero`), and Kleiss–Kuijf identity `kleissKuijf_eq_eulerOp` / `kleissKuijf_eq_zero`.
  - Graviton correlators and Hessian metric: `gravitonNumerator` (`gravitonNumerator_zero_eq`, `gravitonNumerator_one_eq`, `gravitonNumerator_two_eq`), separation `gravitonNumerator_ne_sq_ones` from the naive algebraic square, `fourPointGR_eq_expanded`, `openTriangleTU`, `hessianPotential`, `triangleHessian` (via `TauCeti.hessianMatrix`), `triangleHessian_apply`, `det_triangleHessian_pos`, positive definiteness `triangleHessian_posDef` (`Matrix.PosDef`), and `gravitonNumerator_eq_hessian`.
- [`Papers/arxiv_2610_08915/HigherSpinAndBCFW.lean`](Papers/arxiv_2610_08915/HigherSpinAndBCFW.lean): Sections 7–9.
  - Higher-spin numerators: `channelOp_iterate_phi4_zero` / `one` / `two`, `spinSNumerator` (`spinSNumerator_zero_eq` / `one_eq` / `two_eq`), `odd_spin_kinJacobi`, `even_spin_sum_eq`, `even_spin_sum_pos`, and `fourPointSpinS_eq`.
  - Grassmannian BCFW bridge: `bcfwShift13`, `bcfwMatrixShift13`, `bcfwMatrixShift13_skew`, `bcfwShift13_skew`, deformed potential `phi4Hat`, radius `bcfwShiftRadius` (`isPositiveChamber_bcfwShift13_of_bound`), `contDiffOn_phi4Hat_ball`, `iteratedDeriv_phi4Hat_zero`, `iteratedDeriv_one_phi4Hat_zero_eq`, `iteratedDeriv_two_phi4Hat_zero_eq`, Taylor expansions `phi4Hat_taylor_isLittleO` / `phi4Hat_taylor_order2_isBigO` (via `taylor_isLittleO`), and cyclic bridges `bcfwShift14` / `bcfwShift12` (`iteratedDeriv_phi4_bcfwShift14_zero`, `iteratedDeriv_phi4_bcfwShift12_zero`).
  - Boundary associahedron and $d\log$ identity: `associahedronCoord`, boundary projections `barycentricFun_boundary_zero` / `one` / `two`, collar chart `phiAssociahedron`, pullback `pullback_omega4_phiAssociahedron`, residue limit `tendsto_residue_pullback_omega4_phiAssociahedron`, `associahedronForm_eq_dlog`, `dlogFun3_eq_extDeriv_log`, and `extDeriv_phi4_eq` / `extDeriv_phi4_eq_dlog`.
- `## Formalization Notes`: Normalization and sign discrepancy analysis for Section 3 Footnote 1.
