# A Counterexample to the Fractional Michael–Simon Inequality (`arXiv:2610.27973`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Vesa Julin and Giampiero Palatucci, *"A counterexample to the fractional
Michael--Simon inequality"* (`arXiv:2610.27973`, `Julin-Palatucci_MS-fractional.tex`).

## Source & Attribution

- **Title**: *A counterexample to the fractional Michael-Simon inequality*
- **Author(s)**: Vesa Julin, Giampiero Palatucci
- **Copyright**: Copyright © 2026 Vesa Julin, Giampiero Palatucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27973 (`arXiv:2610.27973v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For ambient dimension $n \ge 2$, integrability exponent $1 \le p < \infty$, and fractional order
$0 < s < \frac{n - 1}{n p}$, Julin and Palatucci construct an explicit sequence of bounded smooth
open domains $A_N \subset B_1(0) \subset \mathbb{R}^n$ ($N = 4, 6, 8, \dots$) formed by concentric
spherical shells whose principal-value nonlocal $s$-mean curvature satisfies $H_s^{A_N} \ge 0$
everywhere on $\partial A_N$, while the ratio
\[
  \frac{P(A_N)^{\frac{n - 1 - s p}{n - 1}}}
       {\int_{\partial A_N} |H_s^{A_N}|^p \,\mathrm{d}\mathcal{H}^{n-1}}
  \longrightarrow +\infty \qquad (N \to \infty).
\]
In particular, testing the fractional Michael--Simon--Allard inequality $(\mathrm{MS})^s_p$ at the
constant function $u \equiv 1$ shows that neither $(\widetilde{\mathrm{MS}})^s_p$ nor
$(\mathrm{MS})^s_p$ can hold with a uniform constant $C = C(n, s, p)$ across all bounded smooth
open sets in $\mathbb{R}^n$, even under the sign condition $H_s^E \ge 0$ on $\partial E$.

All results in this formalization are proved unconditionally from `Mathlib`, `TauCeti`, and
reusable fractional perimeter modules in `PaperLib/Geometry/FractionalPerimeter/`, using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2610_27973.lean`: Root umbrella module re-exporting all formalization components.
- `Papers/arxiv_2610_27973/AnnularFamily.lean`: Euclidean $BV$--$W^{s,1}$ interpolation and
  fractional-classical perimeter interpolation (`lem_interpol`, `eq_interpol`, `eq_BV`), the
  compact radial configuration simplex $\mathbf{J}_R^{(N)}$, concentric annular sets
  $A(\mathbf{r})$ (`eq_annuli`, `ball-rapp`), $L^1$-continuity of fractional perimeter on
  $\mathbf{J}_R^{(N)}$, and existence of maximizers exceeding the single-ball energy (`lemma_max`).
- `Papers/arxiv_2610_27973/MaximizerGeometry.lean`: Smooth open representative
  $A_{N,R} = \operatorname{int}(\overline{A(\mathbf{r})})$, decomposition of $\partial A_{N,R}$
  into at most $N$ concentric spheres with explicit surface measure and outward unit normal, and
  homogeneity proof that the outermost sphere of a maximizer is $\partial B_R(0)$.
- `Papers/arxiv_2610_27973/InnerCurvature.lean`: Smooth radial bump variations on internal boundary
  spheres $\partial B_{\rho_j}(0) \subset B_R(0)$ and proof of the Euler--Lagrange condition
  $H_s^{A_{N,R}} = 0$ on $\partial A_{N,R} \cap B_R(0)$ (`lemma_max`, `eq_zero`).
- `Papers/arxiv_2610_27973/PerimeterEstimates.lean`: Explicit multi-layer competitor $\mathbf{r}^*$
  and Step 1 two-sided asymptotic bounds $c_* N^s R^{n-s} \le P_s(A_{N,R}) \le C_* N^s R^{n-s}$ and
  $c N R^{n-1} \le P(A_{N,R}) \le n \omega_n N R^{n-1}$ (`eq_en_growth`, `ps-r-est-unif`,
  `eq_per-growth`).
- `Papers/arxiv_2610_27973/Counterexample.lean`: Step 2 dilation identity and $L^p$ curvature
  formula (`flow2`, `eq_dilation`, `eq_compli`), Step 3 asymptotic divergence (`teo_controesempio`,
  `eq_contro`), refutation of the fractional Michael--Simon--Allard inequalities (`fractional_MSA`,
  `theMSA2`), and concrete intended-domain non-vacuity checks.
- `## Formalization Notes`: Formalization notes and formalization notes (`None.`).

Supporting general fractional-perimeter modules in `PaperLib`:

- `PaperLib/Geometry/FractionalPerimeter/Interpolation.lean`: Whole-space $W^{s,1}$ Gagliardo
  seminorm, $BV$--$W^{s,1}$ interpolation, and $L^1$-continuity of fractional perimeter.
- `PaperLib/Geometry/FractionalPerimeter/MeanCurvature.lean`: Signed principal-value nonlocal
  $s$-mean curvature, rigid-motion and scaling symmetries, half-space vanishing, and uniform
  boundary convergence on smooth bounded domains.
- `PaperLib/Geometry/FractionalPerimeter/BallCurvature.lean`: Constancy and strict positivity of
  nonlocal $s$-mean curvature on Euclidean balls for $0 < s < 1$ and divergence at $s \ge 1$.
- `PaperLib/Geometry/FractionalPerimeter/FirstVariationRegularized.lean`: Regularized kernel
  divergence splitting and compactly supported $C^1$ ambient deformation families.
- `PaperLib/Geometry/FractionalPerimeter/FirstVariation.lean`: Smooth first variation formula for
  fractional perimeter, fractional dilation identity, and nonlocal Euler--Lagrange equation.
