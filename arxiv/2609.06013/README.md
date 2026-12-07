# Remarks on a Liouville-Type Theorem by Chae and Wolf for Stationary Navier–Stokes Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2609.06013v1** (`v1.tex`), establishing the weighted $L^{9/2}(\mathbb{R}^3)$ Liouville theorem for stationary incompressible Navier–Stokes solutions in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, Galdi's unweighted $L^{9/2}$ theorem, all concrete logarithmic, iterated-logarithmic, dyadic, and positive-right-limit weight examples, the conditional implication for the open three-dimensional stationary Liouville problem, and non-vacuity and sharpness witnesses.

## Source & Attribution

- **Title**: *Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes equations*
- **Author(s)**: Raúl Fierro, Gastón Vergara-Hermosilla
- **Copyright**: Copyright © 2026 Raúl Fierro, Gastón Vergara-Hermosilla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06013 (`arXiv:2609.06013v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2609_06013/` and the supporting shared stationary Navier–Stokes infrastructure in `PaperLib/Analysis/PDE/` are `0`-`sorry` and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- The formalization proves the local Caccioppoli energy estimate (`exists_caccioppoli_annulusAR_bound`) directly for all weak solutions $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ by combining smooth solenoidal mollification (`mollifyVec3`) with a scale-invariant real Bogovskiĭ right-inverse on dyadic shells $A_R$ (`exists_real_bogovskii_annulusAR`), yielding the weak, continuous, and classical forms of Theorem 1.1 under standard Lean axioms.
- Problem 1.1 (`problem_1_1_conditional`) is formalized conditionally on the open three-dimensional stationary Navier–Stokes Liouville conjecture `IncompressibleNavierStokes.StationaryNavierStokesLiouvilleConjecture`, and all cited prior literature remarks in Section 1 outside Galdi's $L^{9/2}$ theorem and the Chae–Wolf theorem are expository context not claimed as formal theorems in the paper.

## Formalization Notes

- **Section 3 intermediate convective identity**: In the unnumbered intermediate display preceding the local Caccioppoli estimate of Section 3 (Remark 1.4), line 542 of `v1.tex` prints $|v|^4$ in place of $|v|^2$ in the convective boundary integral $\frac{1}{2}\int_{\mathbb{R}^3} |v|^2 v \cdot \nabla \zeta \, dx$. The formalization proves the exact quadratic boundary identity (`integral_radialCutoff_convection_self_eq`) and derives the local Caccioppoli estimate (`exists_caccioppoli_annulusAR_bound`) directly from the weak solenoidal Navier–Stokes formulation.
- **Section 3.2 subsequential convergence of $I_1$**: In Section 3.2 (lines 753–756 of `v1.tex`), the argument writes $I_1(v, R) \to 0$ as $R \to +\infty$ from the existential radii $R > \varepsilon^{-1}$ provided by Corollary 3.1. Under $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and the weighted $L^{9/2}$ integrability hypothesis of Theorem 1.1 alone (prior to applying the PDE), Corollary 3.1 yields subsequential decay $I_1(v, R_n) \to 0$ along a sequence $R_n \to +\infty$ (`exists_seq_tendsto_atTop_termI1_zero`). Combining this with $I_2(v, R_n) \to 0$ (`tendsto_termI2_atTop_zero`) suffices to pass to the limit in the Dirichlet energy bound of Section 3.2 and establish $v = 0$ in Theorem 1.1 (after which $I_1(v, R) = 0$ identically for all $R > 0$).

## Module Architecture

- `Papers/arxiv_2609_06013.lean`: public root module exporting all 12 submodules.
- `Papers/arxiv_2609_06013/Defs.lean`: $\mathbb{R}^3$ carrier `Vec3`, dyadic shells `annulusAR`, shell volume constant `annulusAvgConst`, `(H1)`–`(H2)` predicate `IsBoundedMonotoneWeight`, full admissibility `IsAdmissibleWeight` (Assumption 1.1), and `truncatedWeight`.
- `Papers/arxiv_2609_06013/Weights.lean`: small-argument power gain $t^\alpha \omega(t)^{-1} \to 0$ (Remark 2.1), positive-right-limit criterion for `(H3)` (Lemma 4.1), admissibility of `truncatedWeight` (Lemma 4.2), bounded-weight $L^p$ domination, positive-limit $L^{9/2}$ equivalence (Remark 1.3), and `(H1)`–`(H2)` non-`(H3)` separation witness `isBoundedMonotoneWeight_inv_log_sq` / `not_isAdmissibleWeight_inv_log_sq`.
- `Papers/arxiv_2609_06013/PhiQ.lean`: Orlicz-type integral transform `phiQ` and inverse `phiQInv` developed strictly under `(H1)`–`(H2)` (`IsBoundedMonotoneWeight`), regularity, convexity, asymptotic divergence, upper bound, and set-average Jensen inequality (Lemma 2.1, Section 5).
- `Papers/arxiv_2609_06013/LogarithmicExamples.lean`: power-logarithmic family `omegaBeta`, Chae–Wolf specialization `chaeWolfWeight`, explicit strict-inclusion witness `exists_weighted_chaeWolf_integrable_not_l92`, and $k$-nested iterated logarithms `omegaNestedLog` (Subsections 4.1–4.2).
- `Papers/arxiv_2609_06013/BoundedAndDyadicExamples.lean`: positive-limit weights `omegaArctan`, `omegaRat`, `omegaTruncExp` and non-logarithmic dyadic weight `omegaDyadic` (Subsections 4.3–4.5).
- `Papers/arxiv_2609_06013/BogovskiiShell.lean`: universal scale-invariant real Bogovskiĭ right-inverse on $A_R$ with simultaneous $L^2$ and $L^3$ gradient estimates.
- `Papers/arxiv_2609_06013/SolenoidalCutoff.lean`: rescaled radial cutoffs `radialCutoff`, smooth solenoidal mollification `mollifyVec3`, $L^6$/$\dot{H}^1$ convergence, and the local cubic convective integration-by-parts identity.
- `Papers/arxiv_2609_06013/WeakEnergyIdentity.lean`: Hilbert–Schmidt pairing `hsInner`, $L^2$–$L^3$ shell Jensen bounds, Young inequalities, and weak cutoff Laplacian identity.
- `Papers/arxiv_2609_06013/MollifierLimits.lean`: $n \to \infty$ strong convergence limits of the mollified viscous and convective terms.
- `Papers/arxiv_2609_06013/CaccioppoliEstimate.lean`: local Caccioppoli gradient estimate (Section 3, Remark 1.4) for weak and classical stationary Navier–Stokes solutions.
- `Papers/arxiv_2609_06013/AnnulusDecay.lean`: $L^p$ interpolation ($p \in (9/2, 6]$, Lemma 3.1), control of $I_2(v, R)$ (Subsection 3.1), Chae–Wolf logarithmic annulus lemma (Lemma 3.2) and Corollary 3.1, Orlicz–Jensen control of $I_1(v, R)$ (Subsection 3.2), and joint subsequential convergence $(I_1(v, R_n), I_2(v, R_n)) \to (0, 0)$.
- `Papers/arxiv_2609_06013/MainTheorem.lean`: Dirichlet energy vanishing (Section 3.2), weak/continuous/classical Theorem 1.1, Galdi's $L^{9/2}$ theorem, all remark/example corollaries, Problem 1.1, strictness, joint non-vacuity, and sharpness witnesses.

Supporting paper-independent PDE infrastructure lives in `PaperLib/Analysis/PDE/HomogeneousNavierStokes.lean` ($\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, classical stationary Navier–Stokes equations, zero-gradient rigidity, `solenoidalBump3D`) and `PaperLib/Analysis/PDE/StationaryNavierStokes.lean` (weak solenoidal formulation, classical–weak consistency, `StationaryNavierStokesLiouvilleConjecture`, `shearFlow3D`).

## Statement-by-Statement Correspondence (`v1.tex`)

| Source item (`arXiv:2609.06013v1`) | Lean declarations |
|:--- |:--- |
| Eq. (1) — Stationary Navier–Stokes system (Section 1) | `IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D`, `.IsWeakStationaryNavierStokes3D` |
| Problem 1.1 (Section 1) | `IncompressibleNavierStokes.StationaryNavierStokesLiouvilleConjecture`, `problem_1_1_conditional` |
| Galdi's $L^{9/2}$ condition (Section 1) | `ae_eq_zero_of_isWeakStationaryNavierStokes3D_l92`, `liouville_of_isClassicalStationaryNavierStokes3D_l92` |
| Chae–Wolf weighted $L^{9/2}$ condition & strictness (Section 1) | `chaeWolfWeight`, `exists_weighted_chaeWolf_integrable_not_l92`, `liouville_of_isClassicalStationaryNavierStokes3D_chaeWolf`, `weighted_l92_chaeWolf_strictly_weaker_than_l92` |
| Assumption 1.1 (Section 1) | `IsBoundedMonotoneWeight`, `IsAdmissibleWeight`, `isAdmissibleWeight_iff` |
| Theorem 1.1 & Dirichlet energy limit (Sections 1 & 3.2) | `integral_weakFDeriv_norm_sq_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`, `ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`, `eq_zero_of_isWeakStationaryNavierStokes3D_of_continuous_weighted_l92`, `liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92` |
| Remark 1.1 & Subsections 4.1–4.2 | `omegaBeta`, `isAdmissibleWeight_omegaBeta`, `liouville_of_isClassicalStationaryNavierStokes3D_omegaBeta`, `omegaNestedLog`, `isAdmissibleWeight_omegaNestedLog`, `liouville_of_isClassicalStationaryNavierStokes3D_omegaNestedLog` |
| Remark 1.2 & Subsection 4.5 (dyadic weight) | `dyadicIndex`, `omegaDyadic`, `isAdmissibleWeight_omegaDyadic`, `tendsto_omegaDyadic_zero`, `liouville_of_isClassicalStationaryNavierStokes3D_omegaDyadic` |
| Remark 1.3, Lemma 4.1, Lemma 4.2 & Subsections 4.3–4.4 | `h3_of_tendsto_nhdsGT_pos`, `isAdmissibleWeight_truncatedWeight`, `weighted_l92_integrable_iff_of_tendsto_pos`, `omegaArctan`, `omegaRat`, `omegaTruncExp` & Liouville corollaries |
| Remark 1.4 & local Caccioppoli estimate (Section 3) | `exists_real_bogovskii_annulusAR`, `exists_caccioppoli_annulusAR_bound`, `exists_caccioppoli_annulusAR_bound_classical` |
| Remark 2.1 (Section 2) | `IsAdmissibleWeight.tendsto_rpow_inv_zero`, `.exists_rpow_inv_le_on_Ioo`, `.exists_rpow_inv_le_on_Ioc` |
| Lemma 2.1 & Section 5 | `IsBoundedMonotoneWeight`, `phiQ`, `phiQ_zero`, `phiQ_hasDerivAt`, `phiQ_contDiffOn`, `phiQ_convexOn`, `tendsto_phiQ_atTop`, `phiQ_le`, `phiQOrderIso`, `phiQInv`, `phiQInv_zero`, `phiQInv_continuousOn`, `exists_isBoundedMonotoneWeight_not_isAdmissibleWeight_phiQInv` |
| Lemma 3.1 & control of $I_2$ (Subsection 3.1) | `integrable_norm_rpow_of_memDotH1Vec3_weighted_l92`, `memLp_of_memDotH1Vec3_weighted_l92`, `ball_integral_norm_cube_le_rpow`, `rpow_neg_seven_sixths_mul_ball_cube_le`, `tendsto_termI2_atTop_zero` |
| Lemma 3.2, Corollary 3.1 & control of $I_1$ (Subsection 3.2) | `phiQ_three_halves_annulusAvgConst_termI1_le`, `exists_annulusAR_integral_norm_le_div_log`, `exists_annulusAR_weighted_l92_le_div_log`, `exists_gt_termI1_le_phiQInv`, `exists_seq_tendsto_atTop_termI1_and_termI2_zero` |

## Verification

Verified with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2609_06013`, and `lake exe axioms --module Papers.arxiv_2609_06013` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
