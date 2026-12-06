module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.Defs
public import Papers.arxiv_2601_08098.PLaplaceIdentity
public import Papers.arxiv_2601_08098.RadialWitnesses
public import Papers.arxiv_2601_08098.Applications
public import Papers.arxiv_2601_08098.EulerIdentities
public import Papers.arxiv_2601_08098.ShootingODE
public import Papers.arxiv_2601_08098.TalentiComparison
public import Papers.arxiv_2601_08098.BrezisNirenberg

/-!
# Generalized Pohozhaev's Identity for Radial Solutions of $p$-Laplace Equations

This root module re-exports the Lean 4 formalization of Philip Korman,
*"Generalized Pohozhaev's identity for radial solutions of $p$-Laplace equations"*,
`arXiv:2601.08098v1` (Georgian Math. J. 30 (2023), no. 2, 263–267), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.

## Submodules

* `Papers.arxiv_2601_08098.Defs`: $p$-Laplace power map $\varphi_p(t) = t \lvert t \rvert^{p-2}$,
  nonlinearity primitive $F(u) = \int_0^u f(t)\,dt$, Euler operators $L_p[\psi]$ and $L[\psi]$,
  and classical $C^2[0, 1]$ radial Dirichlet solution predicates `IsRadialPLaplaceSolution` and
  `IsRadialLaplaceSolution`.
* `Papers.arxiv_2601_08098.PLaplaceIdentity`: generalized radial Pohozhaev identity for
  $p$-Laplace equations (Section 3, Theorem 3.1: `pohozhaev_pLaplace`,
  `pohozhaev_pLaplace_general`) and its specialization $p = 2$ (Section 1, Theorem 1.1:
  `pohozhaev_laplace`).
* `Papers.arxiv_2601_08098.RadialWitnesses`: smooth non-trivial radial solution witnesses across
  classical ($p = 2$), degenerate ($p = 4$), and singular ($p = 3/2$) regimes, together with
  compiled shared-carrier boundary counterexamples for dimension $n = 1$ with $\psi(0) \neq 0$
  and motivational equation `(1.3)`.
* `Papers.arxiv_2601_08098.Applications`: three-dimensional ($n = 3$) reduction
  `pohozhaev_laplace_dim3` and non-existence results for supercritical power and double-power
  problems on $(0, \pi^2 / 4]$ (Example 1: `eq_zero_of_radial_semilinear_dim3`, Remark 1:
  `eq_zero_of_radial_double_power_dim3`).
* `Papers.arxiv_2601_08098.EulerIdentities`: Euler-weight reductions $L[\psi] = 0$, classical
  Pohozhaev identity ($\psi = r$), supercritical non-existence for all $\lambda \le \pi^2 / 4$
  (Remark 2: `eq_zero_of_radial_supercritical_le_quarter_pi_sq`), Peletier–Serrin identity
  ($\psi = r^{n-1}$), and two-dimensional logarithmic identity ($\psi = r \ln r$).
* `Papers.arxiv_2601_08098.ShootingODE`: global $C^2(\mathbb{R})$ radial shooting family
  `shootSol` for $v'' + \frac{2}{s} v' + v + v^5 = 0$, $v(0) = a$, $v'(0) = 0$.
* `Papers.arxiv_2601_08098.TalentiComparison`: whole-space Talenti extremal profile
  `talentiProfile` and radial Wronskian comparison estimates for `shootSol`.
* `Papers.arxiv_2601_08098.BrezisNirenberg`: sharp existence and non-existence theorem
  `brezisNirenberg_positive_solution_iff` ($\pi^2 / 4 < \lambda < \pi^2$, Theorem 2.1),
  shoot-and-scale amplitude equivalence `isRadialLaplaceSolution_brezisNirenberg_scale_iff`, and
  concrete witness `witness_positiveBrezisNirenbergSolution_half_pi_sq`.

## Formalization Notes

1. In dimension $n = 1$ with $\psi(0) \neq 0$, equations `(1.5)` and `(3.2)` require the origin
   boundary term $-p \psi(0) F(u(0))$ (`pohozhaev_pLaplace_general`,
   `counterexample_pohozhaev_dim_one_nonzero_psi0`).
2. In motivational equation `(1.3)` (`p-Pohozhaev5.tex:91`), $z = x \cdot \nabla u$ satisfies
   $\Delta z + f'(u) z = -2 f(u)$ in $D$ (`radial_dilation_pde_interior`), whereas $z \neq 0$ on
   $\partial D$ in general (`counterexample_radial_dilation_boundary_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

end Papers.arxiv_2601_08098

end
