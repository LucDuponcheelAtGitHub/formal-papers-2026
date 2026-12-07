# Time Integration as Filtering: A Space–Time Discretization-Aware LES Formulation (`arXiv:2606.17759v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical and discrete mathematical theory of Syver Døving Agdestein,
*"Time integration as filtering: a space–time discretization-aware LES formulation"*
(`arXiv:2606.17759v1`).

## Source & Attribution

- **Title**: *Time integration as filtering: a space–time discretization-aware LES formulation*
- **Author**: Syver Døving Agdestein (Centrum Wiskunde & Informatica, Science Park 123, 1098 XG
  Amsterdam, The Netherlands)
- **Source**: https://arxiv.org/abs/2606.17759v1 (`arXiv:2606.17759v1`, dated 2026-06-16)
- **Copyright**: Copyright © 2026 Syver Døving Agdestein (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2606_17759.lean`
  and `Papers/arxiv_2606_17759/*.lean`) and companion documentation (`README.md`)
  constitute an AI-generated formalization adapted from `arXiv:2606.17759v1` by translating its
  mathematical definitions, operator identities, asymptotic expansions, and discrete conservation
  laws into machine-checked Lean 4 statements and proofs. No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Scope

- **Formalized scope**: Covers the mathematical theory across Sections 1–5 of `arXiv:2606.17759v1`:
  1. Spatial and forward-Euler temporal top-hat filters, difference operators, exact filter-swap
     identities (Eqs. (1) and (4)), and Fubini/Leibniz space–time commutations.
  2. Spatially and space–time filtered scalar conservation laws (Eqs. (2), (3), and (5)) for
     general flux-balance laws, classical scalar conservation laws, and the one-dimensional viscous
     Burgers equation $f(u) = u^2 / 2 - \nu\,\partial_x u$, together with exact zero-residual
     forward-Euler reproduction of $\bar{u}^h(x_i, t_n)$ at all time nodes.
  3. Exact four-term decomposition of the space–time residual flux
     $r^{h, \tau} = r^h_{\mathrm{LES}} + r^h_{\mathrm{num}} + r^h_{\mathrm{div}} + r^\tau_{\mathrm{time}}$
     (Eqs. (6)–(7)), $\tau$-independence of the three spatial terms, $O(\tau^p)$ decay of the
     time-quadrature flux error for order-$p$ Runge–Kutta quadrature rules, and the Lax–Wendroff
     $O(\tau^2)$ expansion
     $r^\tau_{\mathrm{time}}(u) = \frac{\tau}{2}\,\partial_t f(u) + O(\tau^2) = -\frac{\tau}{2}\,(f'(u))^2\,\partial_x u + O(\tau^2)$
     (Eq. (9)) with non-negative effective viscosity $\frac{\tau}{2}(f'(u))^2 \ge 0$.
  4. Discretization-aware spatial Smagorinsky (Eq. (8)) and space–time
     Smagorinsky + Lax–Wendroff (Eq. (10)) eddy-viscosity closures, periodic
     continuum-to-grid sampling, exact linear-in-$\tau$ scaling of the Lax–Wendroff dissipation
     rate, large-$\tau$ forward-Euler energy growth for step-agnostic closures, signed dissipation
     matching (including negative fitted spatial coefficients for over-dissipative upwind fluxes),
     and orthogonal Hilbert-style decomposition of any residual flux into eddy-viscosity-matched and
     non-dissipative ($D = 0$) components.
  5. Fully discrete multi-scale coarse-graining (aggregating $K$ fine cells and $M$ fine time steps,
     odd-$K$ cell-center coincidence including $K = 45$ and $13\,500 \to 300$ periodic grids, exact
     discrete spatial and temporal filter-swaps, and exact multi-step coarse forward-Euler
     reproduction of spatially box-filtered fine DNS), periodic kinetic-energy and dissipation
     identities for Jameson–Morinishi energy-conserving central versus Engquist–Osher first-order
     upwind Burgers fluxes, coarse CFL numbers, residual share fractions, and joint smooth viscous
     and $2\pi$-periodic inviscid Burgers realizations.
- **Out-of-scope empirical computations**: Ensemble statistics over 100 randomly initialized
  floating-point Burgers simulations plotted in Figures 1–2 and empirical least-squares parameter
  values (`0.202`, `-0.045`, `0.21`) produced by the companion numerical solver are empirical
  computational experiments rather than formal mathematical theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2606.17759v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2606_17759.lean` | Public export of all submodules |
| Sec. 1–2 (Eqs. 1–5) | `Papers/arxiv_2606_17759/FilterSwap.lean` | Top-hat spatial/temporal/space–time filters, filter-swap theorems, Fubini & Leibniz commutations, exact filtered conservation & viscous Burgers laws, zero-residual forward-Euler node reproduction, Wood viscous Burgers realization |
| Sec. 3 (Eqs. 6–10) | `Papers/arxiv_2606_17759/ResidualDecomp.lean` | Four-term residual flux decomposition, exact target closure reproduction, order-$p$ quadrature error $O(\tau^p)$ bound, Lax–Wendroff $O(\tau^2)$ expansion and non-negative viscosity, spatial & space–time Smagorinsky closures, $2\pi$-periodic pre-breaking Burgers realization |
| Sec. 4 (discrete conservation & fluxes) | `Papers/arxiv_2606_17759/DiscreteGrid.lean` | Multi-scale $K$-cell / $M$-step discrete filter-swaps, odd-$K$ center coincidence ($K = 45$), exact discrete DNS reproduction, periodic kinetic-energy & dissipation balances, energy-conserving central ($D = 0$) vs upwind ($D \ge 0$) Burgers fluxes, coarse CFL number, residual share partition of unity |
| Sec. 3–5 (closure dissipation & synthesis) | `Papers/arxiv_2606_17759/ClosureDissipation.lean` | Periodic continuum-to-grid intertwining, Smagorinsky & linear-in-$\tau$ Lax–Wendroff dissipation rates, large-$\tau$ step-agnostic energy growth, upwind anti-dissipative signed matching, orthogonal non-dissipative residual projection, and unified viscous/inviscid/discrete Burgers benchmarks |
