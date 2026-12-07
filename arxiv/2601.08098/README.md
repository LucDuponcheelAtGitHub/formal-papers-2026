# Generalized Pohozhaev's Identity for Radial Solutions of $p$-Laplace Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2601.08098v1` by Philip Korman, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes the
generalized radial Pohozhaev identities for both semilinear Laplace equations ($p = 2$) and
quasilinear $p$-Laplace equations ($p > 1$) on the unit ball in $\mathbb{R}^n$, together with all
three-dimensional applications, Liouville-type non-existence theorems, the critical radial
Brezis–Nirenberg existence and non-existence characterization on $(\pi^2 / 4, \pi^2)$, the Euler
operator specializations ($\psi(r) = r$, $\psi(r) = r^{n - 1}$, and $\psi(r) = r \ln r$), and
explicit smooth radial solution witnesses across the classical ($p = 2$), degenerate ($p = 4$),
and singular ($p = 3/2$) regimes. Only the two Mathematica numerical bifurcation plots (Figures 1
and 2) are non-mathematical visual illustrations and have no propositional counterpart.

## Source & Attribution

- **Title:** *Generalized Pohozhaev's identity for radial solutions of $p$-Laplace equations*
- **Author:** Philip Korman (Department of Mathematical Sciences, University of Cincinnati)
- **Copyright:** Copyright © 2026 Philip Korman, retained under CC BY 4.0.
- **Source:** https://arxiv.org/abs/2601.08098 (`arXiv:2601.08098v1`, submitted 2026-01-13;
  published in *Georgian Mathematical Journal* 30 (2023), no. 2, 263–267)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original work is provided without warranties of any kind, as
  set forth in Section 5 of the CC BY 4.0 Legal Code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2601_08098.lean` and
  `Papers/arxiv_2601_08098/*.lean` and this `README.md` constitute an AI-generated formalization
  adapted from `arXiv:2601.08098v1`, translating and proving the paper's mathematical definitions,
  identities, and theorems in Lean 4. No endorsement by, or affiliation with, the original author
  or copyright holder is implied.

## Module Overview

- `Papers/arxiv_2601_08098.lean`: Root module re-exporting all submodules under
  `namespace Papers.arxiv_2601_08098`.
- `Papers/arxiv_2601_08098/Defs.lean`: Odd power map $\varphi(t) = t \lvert t \rvert^{p - 2}$
  (`pLaplacePhi`), homogeneity identity $t \varphi'(t) = (p - 1) \varphi(t)$, kinetic-energy chain
  rule, potential $F(u) = \int_0^u f(t)\,dt$ (`primitiveF`), Euler operators `eulerOperatorPLaplace`
  and `eulerOperatorLaplace`, and radial $C^2[0, 1]$ boundary-value predicates
  `IsRadialPLaplaceSolution` and `IsRadialLaplaceSolution`.
- `Papers/arxiv_2601_08098/PLaplaceIdentity.lean`: Origin flux regularity, linearized auxiliary
  equation `(3.4)` (`aux_pLaplace_linearized_eq`), pointwise divergence identity `(3.5)`
  (`pLaplace_divergence_identity`), general-$n \ge 1$ formula (`pohozhaev_pLaplace_general`), and
  the generalized radial Pohozhaev identities for $p > 1$ (`pohozhaev_pLaplace`,
  `pohozhaev_pLaplace_of_psi_zero`) and $p = 2$ (`pohozhaev_laplace`,
  `pohozhaev_laplace_of_psi_zero`).
- `Papers/arxiv_2601_08098/RadialWitnesses.lean`: Smooth non-zero radial witnesses in all three
  regimes ($p = 2$ torsion, $p = 4$ degenerate, $p = 3/2$ singular), together with shared-carrier
  counterexamples for the $n = 1$ origin boundary term and the boundary condition in motivational
  equation `(1.3)`.
- `Papers/arxiv_2601_08098/Applications.lean`: Dimension $n = 3$ integration-by-parts reduction
  (`pohozhaev_laplace_dim3`), semilinear power nonlinearity identity
  (`pohozhaev_semilinear_power_dim3`), trigonometric positivity estimates, and sub-eigenvalue
  radial non-existence for single-power (`eq_zero_of_radial_semilinear_dim3`) and double-power
  (`eq_zero_of_radial_double_power_dim3`) nonlinearities on $(0, \pi^2 / 4]$.
- `Papers/arxiv_2601_08098/EulerIdentities.lean`: Simplification when $L[\psi] = 0$
  (`pohozhaev_laplace_of_euler_eq_zero`), classical radial Pohozhaev identity ($\psi(r) = r$,
  `pohozhaev_laplace_classical`), supercritical non-existence for $p > 5$ and all
  $\lambda \le \pi^2 / 4$ (`eq_zero_of_radial_supercritical_le_quarter_pi_sq`), Peletier–Serrin
  identity ($\psi(r) = r^{n - 1}$, $n \ge 3$, `pohozhaev_laplace_peletier_serrin`), and the
  two-dimensional logarithmic identity ($\psi(r) = r \ln r$, $n = 2$,
  `pohozhaev_laplace_dim2_mul_log`).
- `Papers/arxiv_2601_08098/ShootingODE.lean`: Global $C^2$ radial initial-value solver `shootSol`
  for $v'' + \frac{2}{s} v' + v + v^5 = 0$, $v(0) = a$, $v'(0) = 0$ on $[0, 7/2]$, Volterra
  integral representation, and locally uniform Lipschitz continuous dependence on initial amplitude
  $a > 0$ (`shootSol_lipschitz_on_Icc`).
- `Papers/arxiv_2601_08098/TalentiComparison.lean`: Whole-space radial Talenti profile
  $U(y) = (1 + y^2 / 3)^{-1/2}$ (`talentiProfile`), rescaled family `scaledTalenti`, Wronskian
  upper/lower comparison up to a first zero (`shootSol_le_scaledTalenti_on_Icc`), and quantitative
  large-amplitude slope and integral bounds (`neg_deriv_shootSol_le_three_div`,
  `mul_sin_mul_neg_deriv_shootSol_ge`, `pohozhaev_quintic_integral_le`).
- `Papers/arxiv_2601_08098/BrezisNirenberg.lean`: Shoot-and-scale amplitude equivalence
  (`isRadialLaplaceSolution_brezisNirenberg_scale_iff`), properties, continuity, and $a \to 0^+$ /
  $a \to \infty$ asymptotics of the first zero `firstZeroShoot`, sharp radial Brezis–Nirenberg
  characterization $\lambda \in (\pi^2 / 4, \pi^2)$ (`brezisNirenberg_positive_solution_iff`), and
  a concrete witness at $\lambda = \pi^2 / 2$
  (`witness_positiveBrezisNirenbergSolution_half_pi_sq`).

## Source-to-Lean Correspondence

| Source item (`p-Pohozhaev5.tex`) | Lean declaration(s) in `Papers.arxiv_2601_08098` |
| :--- | :--- |
| Eq. `(1.1)`–`(1.2)`, `(1.4)` (lines 79–88, 99–111): radial Laplace BVP, potential $F$, Euler operator $L[\psi]$ | `IsRadialLaplaceSolution`, `primitiveF`, `eulerOperatorLaplace` |
| Eq. `(1.3)` (lines 90–91): radial dilation PDE for $z = x \cdot \nabla u$ and boundary counterexample | `radial_dilation_pde_interior`, `counterexample_radial_dilation_boundary_zero` |
| Theorem 1.1 & Eq. `(1.5)` (lines 97–112): generalized radial Pohozhaev identity ($p = 2$) | `pohozhaev_laplace`, `pohozhaev_laplace_of_psi_zero`, `pohozhaev_laplace_deriv` |
| Section 2 $n = 3$ reduction (lines 128–137): $L[\psi]' = r^2 \psi'''$ and simplified identity | `eulerOperatorLaplace_dim3_zero`, `hasDerivAt_eulerOperatorLaplace_dim3`, `neg_integral_mul_deriv_eulerOperatorLaplace_dim3`, `pohozhaev_laplace_dim3` |
| Example 1 (lines 139–171): power identity and non-existence for $p \ge 5$, $\lambda \in (0, \pi^2 / 4]$ | `primitiveF_semilinear_power`, `pohozhaev_semilinear_power_dim3`, `sin_sub_mul_cos_pos`, `sin_sub_gamma_mul_cos_pos`, `eq_zero_of_radial_semilinear_dim3` |
| Remark 1 (line 173): double-power non-existence for $q > p \ge 5$, $\lambda \in (0, \pi^2 / 4]$ | `eq_zero_of_radial_double_power_dim3` |
| Remark 2 (line 174): supercritical non-existence for $p > 5$ and all $\lambda \le \pi^2 / 4$ | `eq_zero_of_radial_supercritical_le_quarter_pi_sq` |
| Theorem 2.1 & shoot-and-scale (lines 180–198): positive Brezis–Nirenberg solutions iff $\lambda \in (\pi^2 / 4, \pi^2)$ | `IsPositiveBrezisNirenbergSolution`, `isRadialLaplaceSolution_brezisNirenberg_scale_iff`, `brezisNirenberg_lambda_mem_Ioo`, `exists_positiveBrezisNirenbergSolution_of_mem_Ioo`, `brezisNirenberg_positive_solution_iff`, `witness_positiveBrezisNirenbergSolution_half_pi_sq` |
| Classical Pohozhaev identity, $\psi(r) = r$ (lines 209–217) | `pohozhaev_laplace_of_euler_eq_zero`, `eulerOperatorLaplace_id`, `pohozhaev_laplace_classical` |
| Peletier–Serrin identity, $\psi(r) = r^{n - 1}$, $n \ge 3$ (lines 218–222) | `eulerOperatorLaplace_pow_pred`, `pohozhaev_laplace_peletier_serrin` |
| 2D logarithmic identity, $\psi(r) = r \ln r$, $n = 2$ (lines 223–226) | `eulerOperatorLaplace_dim2_mul_log`, `pohozhaev_laplace_dim2_mul_log` |
| Eq. `(3.1)` & `(3.3)` (lines 236–266): radial $p$-Laplace BVP, $\varphi(t)$, $t \varphi'(t) = (p - 1) \varphi(t)$, $L[\psi]$ | `pLaplacePhi`, `mul_deriv_pLaplacePhi`, `eulerOperatorPLaplace`, `IsRadialPLaplaceSolution` |
| Eq. `(3.4)` & `(3.5)` (lines 271–303): linearized auxiliary equation and divergence identity | `aux_pLaplace_linearized_eq`, `pLaplace_divergence_identity`, `hasDerivAt_pohozhaevAntideriv` |
| Theorem 3.1 & Eq. `(3.2)` (lines 244–260): generalized radial $p$-Laplace Pohozhaev identity | `pohozhaev_pLaplace_general`, `pohozhaev_pLaplace`, `pohozhaev_pLaplace_of_psi_zero`, `pohozhaev_pLaplace_deriv` |
| Smooth non-trivial radial witnesses ($p = 2, 4, 3/2$) & $n = 1$ boundary counterexample | `witness_pohozhaev_torsion`, `witness_pohozhaev_degFour`, `witness_pohozhaev_singThreeHalves`, `counterexample_pohozhaev_dim_one_nonzero_psi0` |

## Formalization Notes

### Dimension One Origin Boundary Term

In equations `(1.5)` (`p-Pohozhaev5.tex:97-112`) and `(3.2)` (`p-Pohozhaev5.tex:244-260`), the
antiderivative built from the pointwise divergence identity `(3.5)` contains the term
$p \psi(r) r^{n - 1} F(u(r))$. For spatial dimensions $n \ge 2$ (the standing PDE setting on balls
in $\mathbb{R}^n$), the factor $r^{n - 1}$ vanishes at $r = 0$, and the same vanishing holds in
dimension $n = 1$ whenever $\psi(0) = 0$. When $n = 1$ and $\psi(0) \neq 0$, however,
$r^{n - 1} = r^0 = 1$ leaves the extra origin contribution $-p \psi(0) F(u(0))$ on the right-hand
side.

- `Papers.arxiv_2601_08098.pohozhaev_pLaplace_general` proves the exact identity valid for all
  $n \ge 1$, keeping the boundary term
  $(0 : \mathbb{R})^{n - 1} p \psi(0) F(u(0))$.
- `Papers.arxiv_2601_08098.pohozhaev_pLaplace` and `Papers.arxiv_2601_08098.pohozhaev_laplace`
  state the literal `(3.2)` and `(1.5)` formulas for $n \ge 2$, while
  `Papers.arxiv_2601_08098.pohozhaev_pLaplace_of_psi_zero` and
  `Papers.arxiv_2601_08098.pohozhaev_laplace_of_psi_zero` establish them for all $n \ge 1$ under
  $\psi(0) = 0$.
- `Papers.arxiv_2601_08098.counterexample_pohozhaev_dim_one_nonzero_psi0` exhibits the smooth
  radial torsion solution $u(r) = 1 - r^2$ in dimension $n = 1$ ($f(u) = 2$, $p = 2$) with constant
  weight $\psi(r) = 1$, where the left-hand side of `(1.5)` equals $0$ whereas
  $\psi(1) u'(1)^2 = 4 \neq 0$.

### Boundary Condition in Motivational Equation (1.3)

In the introductory discussion (`p-Pohozhaev5.tex:90-91`), equation `(1.3)` writes that for a
solution of $\Delta u + f(u) = 0$ in $D$ with $u = 0$ on $\partial D$, the radial dilation
derivative $z = x \cdot \nabla u$ solves $\Delta z + f'(u) z = -2 f(u)$ in $D$ together with
$z = 0$ on $\partial D$. The interior PDE holds identically, whereas on $\partial B_1$ one has
$z(x) = u'(1)$ rather than $0$ whenever $u'(1) \neq 0$ (which is precisely what yields the boundary
term $u'(1)^2$ in Pohozhaev's identity).

- `Papers.arxiv_2601_08098.radial_dilation_pde_interior` proves the exact interior radial PDE
  $z''(r) + \frac{n - 1}{r} z'(r) + f'(u(r)) z(r) = -2 f(u(r))$ on $(0, 1)$ for $u \in C^3[0, 1]$.
- `Papers.arxiv_2601_08098.counterexample_radial_dilation_boundary_zero` verifies on the radial
  torsion solution $u(r) = 1 - r^2$ ($f(u) = 2n$) that $z(r) = r u'(r) = -2 r^2$ satisfies
  $z(1) = -2 \neq 0$.

### Two-Dimensional Logarithmic Weight Regularity

In Section 2 (`p-Pohozhaev5.tex:223-226`), the two-dimensional Euler basis function
$\psi(r) = r \ln r$ satisfies $L[\psi](r) = 0$ for $r > 0$, while $\psi'(r) = \ln r + 1$ diverges
logarithmically as $r \to 0^+$, so $\psi \notin C^2[0, 1]$. Because the integrand of `(1.5)` in
dimension $n = 2$ multiplies $\psi'(r)$ by $r^{n - 1} = r$, the product
$r \psi'(r) = r \ln r + r$ remains bounded and integrable on $(0, 1]$, and the boundary product
$r \psi(r)$ vanishes as $r \to 0^+$. `Papers.arxiv_2601_08098.pohozhaev_laplace_dim2_mul_log`
proves the unnumbered two-dimensional $\psi(r) = r \ln r$ identity discussed at
`p-Pohozhaev5.tex:223-226` directly on $(0, 1]$ for all $u \in C^2[0, 1]$ by applying the improper
fundamental theorem of calculus on $(0, 1)$ with limit analysis as $r \to 0^+$.

### Numerical Solution Curve Figures

Figures 1 and 2 (`p-Pohozhaev5.tex:189,229`) are numerical bifurcation diagrams generated in
Mathematica (`bnir1.eps` at line 189 and `bnir2.eps` at line 229, omitted from the arXiv source
bundle) illustrating the Brezis–Nirenberg solution curve of equation `(2.2)` on
$\lambda \in (\pi^2 / 4, \pi^2)$ and the supercritical $p = 6$ solution curve of equation `(2.3)`.
Every analytical claim in Section 2 surrounding those figures — including the shoot-and-scale
equivalence `isRadialLaplaceSolution_brezisNirenberg_scale_iff` and the necessary and sufficient
existence theorem `brezisNirenberg_positive_solution_iff` — is proved in full in
`BrezisNirenberg.lean`.
