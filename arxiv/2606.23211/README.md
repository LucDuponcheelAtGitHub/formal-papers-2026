# Turing-Region Preservation in Matrix-Oriented Splitting Methods (`arXiv:2606.23211`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Monti, Diele, and Marangi's matrix-oriented splitting
framework for two-species reaction–diffusion systems and discrete Turing-region preservation.

## Formalization Notes

Staged source: `main_arxiv.tex` (`arXiv:2606.23211`, dated
2026-06-22 in `SOURCE_LICENSE.txt`).

### 1. Homogeneous-mode stability threshold for `EV` schemes (`prop:homogeneous_thresholds`)

- **Source location**: `main_arxiv.tex`, Proposition
  `\ref{prop:homogeneous_thresholds}` and Table `\ref{tab:hom_thresholds}` (lines 1492–1590, proof
  lines 1686–1719), specifically the `EVSE, EVPE, EVASE, EVAPE` row.
- **Note**: The proposition states only kinetic stability `\eqref{eq:conditions_lin}`
  (`τ* = f_u + g_v < 0` and `δ* = f_u g_v - f_v g_u > 0`), and asserts that homogeneous stability
  holds only for `0 < h_t < \bar h_{\mathrm{hom}}^{\mathrm{EV}}` with Table
  `\ref{tab:hom_thresholds}` giving cases solely for `β < 0` and `β = 0` (where
  `β = f_u g_v + f_v g_u`). In the proof (lines 1704–1717), `β > 0` is ruled out by invoking
  `\eqref{eq:cond_fugv_neg}` (`f_u g_v < 0`), which is a consequence of continuous Turing
  instability (`Remark \ref{rem:opposite_signs_eq}`) rather than of kinetic stability
  `\eqref{eq:conditions_lin}` alone. Whenever `f_u` and `g_v` share the same negative sign (as
  typically occurs in Turing-stable kinetic equilibria such as Example 1), `f_u g_v > 0` and
  `β > 0` can arise; then:
  1. if `(τ*)^2 > 4β > 0`, `J₂(0) = β h_t^2 + 2 τ* h_t + 4` has two positive roots `0 < r₋ < r₊`,
     so the homogeneous stability region can be the disconnected union
     `(0, r₋) ∪ (r₊, -τ*/(f_u g_v))` rather than a single interval `(0, \bar h_{\mathrm{hom}})`;
  2. if `(τ*)^2 < 4β`, then `J₂(0) > 0` for all `h_t > 0` and `J₃(0) > 0` gives the active upper
     bound `-τ*/(f_u g_v)`.
- **Compiling Lean counterexamples** (`Papers/arxiv_2606_23211/HomogeneousThresholds.lean`):
  - `errata_ev_beta_pos_disjoint_witness`: for `(f_u, f_v, g_u, g_v) = (-1, 89/10, 1, -9)`,
    kinetic stability holds with `β = 179/10 > 0`, `δ* = 1/10 > 0`, and `(τ*)^2 = 100 > 4β`, and
    `reactionJacobian .evse h_t` is Schur stable at `h_t = 1/20`, unstable at `h_t = 1/2`, and
    Schur stable again at `h_t = 1`.
  - `errata_ev_beta_pos_complex_roots_witness`: for `(f_u, f_v, g_u, g_v) = (-1, 1, 1/2, -1)`,
    kinetic stability holds with `β = 3/2 > 0` and `(τ*)^2 = 4 < 6 = 4β`, and for all `h_t > 0`,
    `reactionJacobian .evse h_t` is Schur stable iff `h_t < -τ*/(f_u g_v) = 2`.
- **Amended formalization**:
  - `ev_homogeneous_jury_iff_general` (`Papers/arxiv_2606_23211/HomogeneousThresholds.lean`) proves
    the exact homogeneous Schur-stability equivalence across all `β ∈ ℝ` under `IsKineticStable`
    alone:
    `0 < β h_t^2 + 2 τ* h_t + 4 ∧ (f_u g_v ≤ 0 ∨ h_t < -τ*/(f_u g_v))`.
  - `homThresholdEVPaper_iff` and `prop_homogeneous_thresholds_EV_sSup` establish the table
    formula under the explicit hypothesis `β ≤ 0` (which `beta_neg_of_kinetic_of_diag_mul_neg`
    derives automatically whenever `f_u g_v < 0`).

### 2. Example 1 `EV` homogeneous stability threshold (`tab:hom_thresholds_section7`)

- **Source location**: `main_arxiv.tex`, Table
  `\ref{tab:hom_thresholds_section7}` (lines 3188–3190), `EVSE/EVPE/EVASE/EVAPE` entry for
  Example 1 (`(D_u, D_v, γ, a, b, c) = (1, 12, 10, 2, 0.15, 0.4)`).
- **Note**: For Example 1 (`exampleOneGM`), the equilibrium Jacobian has `f_u = -148/43 < 0`,
  `g_v = -3/2 < 0`, `τ* = -425/86`, and `β = 186/43 > 0`. Table
  `\ref{tab:hom_thresholds_section7}` lists `4.05 × 10^{-1}`, which matches `-2 / τ* = 172/425 ≈
  0.4047` (the `β = 0` branch of `homThresholdEVPaper` in Table `\ref{tab:hom_thresholds}`).
  Because `β = 186/43 > 0`, `J₂(0)` first vanishes at the smaller positive root
  `r₋ = (-τ* - √((τ*)^2 - 4β))/β ≈ 0.5256 > 0.405` (while `J₃(0) > 0` up to `-τ*/(f_u g_v) =
  425/444 ≈ 0.9572`), so the `EV` families remain homogeneously stable past `h_t = 0.405`.
- **Compiling Lean counterexample and verification**:
  - `errata_exampleOne_ev_threshold_witness` (`Papers/arxiv_2606_23211/HomogeneousThresholds.lean`)
    proves that for `exampleOneGM`, `IsKineticStable` holds, `β = 186/43`,
    `homThresholdEVPaper = 172/425`, `405/1000 < 9/20`, `reactionJacobian .evse (9/20)` is
    Schur stable (`IsStableOnMode`), and `reactionJacobian .evse (11/20)` is unstable.
  - `tab_hom_thresholds_exampleOne` (`Papers/arxiv_2606_23211/BenchmarkThresholds.lean`) verifies
    both the reported value `|homThresholdEVPaper - 0.405| < 10^{-3}`, the true lower root
    `|r₋ - 0.526| < 10^{-3}`, and homogeneous instability at `h_t = 0.67`.

## Source & Attribution

- **Title**: *Turing-region preservation in matrix-oriented splitting methods for reaction–diffusion systems*
- **Author(s)**: Angela Monti, Fasma Diele, Carmela Marangi
- **Copyright**: Copyright © 2026 Angela Monti, Fasma Diele, Carmela Marangi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23211 (`arXiv:2606.23211v1`, staged June 22, 2026 source in `main_arxiv.tex`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across all
14 modules exported by [`Papers/arxiv_2606_23211.lean`](Papers/arxiv_2606_23211/).

The formalization covers every definition, algebraic/spectral equivalence, Fréchet and implicit
linearization, asymptotic expansion, Jury-based stability/instability proposition, homogeneous
threshold characterization, IMEX preservation theorem, benchmark invariant, `IE-S`/`EX-S`
parameter-plane region map and modal margin verification, and two-dimensional Lebesgue
green-coverage theorem in Sections 1–8 of `main_arxiv.tex`. Full nonlinear time-stepping PDE
trajectory simulations and qualitative visualizations of numerical simulation snapshots (Figures
1–5 and 8–11) lie outside the scope of this linear/modal and parameter-plane formalization, while
every analytical quantity, benchmark invariant, uniform neighbourhood box classification, and
green-coverage limit associated with those examples is proved rigorously.

## Module Architecture

| Module | Paper Sections / Labels | Key Results Formalized |
|:--- |:--- |:--- |
| [`ContinuousTuring.lean`](Papers/arxiv_2606_23211/ContinuousTuring.lean) | Sec. 4, 4.1, 4.2, 7.2.1 (`sec:motivating_examples`, `rem:opposite_signs_eq`, `eq:cond_fugv_neg`) | Modal matrix `J_μ = J* - μ D`, continuous Turing polynomial `h(μ)`, Hurwitz/spectral/algebraic equivalences, `f_u g_v < 0`, rectangular Neumann Laplacian modes, Gierer–Meinhardt `P_e`, `J*`, `a_H`, and Example 1–2 witnesses |
| [`TensorDiscretization.lean`](Papers/arxiv_2606_23211/TensorDiscretization.lean) | Sec. 1–5 (`sec:1`, `sec:first_order_families`, `eq:MOLmatricial`, `eq:mu_modes`) | `IE`/`EX` and reaction enumerations, Kronecker-sum vs matrix-oriented MOL equivalence, rank-1 tensor modes, ECDF Neumann eigenpairs, exact & implicit-Euler diffusive Sylvester substeps |
| [`JuryCriteria.lean`](Papers/arxiv_2606_23211/JuryCriteria.lean) | Sec. 5 (`sec:turing`, `prop:jury_turing`, `rem:why_jury`, `def:fully_discrete_turing`) | Discrete Jury quantities `J₁, J₂, J₃`, Schur & spectral-radius equivalences, eigenvalue root-location theorems, and `HasDiscreteTuringInstability` (`On`) |
| [`SplittingSchemes.lean`](Papers/arxiv_2606_23211/SplittingSchemes.lean) | Sec. 6 (`sec:discrete_turing`, `lem:general_modal_matrix`, `tab:reaction_jacobians`) | Diffusive damping factors `b_x^D(μ)`, linearized reaction Jacobians `A_{h_t}^S`, and `G_{h_t}^{D-S}(μ) = B_{h_t}^D(μ) A_{h_t}^S` |
| [`ReactionLinearization.lean`](Papers/arxiv_2606_23211/ReactionLinearization.lean) | Sec. 3, 6 (`tab:reaction_variants`, `tab:reaction_jacobians`) | All nine local reaction substeps (`EE`, `SE`, `EVSE`, `ASE`, `EVASE`, `PE`, `EVPE`, `APE`, `EVAPE`), matrix splitting steps, and strict Fréchet/implicit differentiation around equilibria |
| [`JuryAsymptotics.lean`](Papers/arxiv_2606_23211/JuryAsymptotics.lean) | Sec. 6 (`prop:J3_monotonicity`, `prop:continuous_interpretation`) | Monotonicity of `J₃(μ)` under homogeneous stability and `O(h_t^3)` / `O(h_t^2)` expansions of `G`, `J₁`, `J₂` as `h_t → 0` |
| [`HomogeneousThresholds.lean`](Papers/arxiv_2606_23211/HomogeneousThresholds.lean) | Sec. 6, 7.1 (`prop:homogeneous_thresholds`, `tab:hom_thresholds`) | Exact homogeneous stability thresholds (`EE`, `ASE/APE`, `SE/PE`), `sSup` characterizations, full `β ∈ ℝ` `EV` characterization, and compiling `β > 0` counterexamples |
| [`SchemeAnalysis.lean`](Papers/arxiv_2606_23211/SchemeAnalysis.lean) | Sec. 6.1, 6.2 (`sec:jury_families`, `prop:negative_jury_some_mu`, `subsec:IE_S_instability`) | Compact Jury form `\eqref{eq:J12compact}`, `IE-S` rational quadratics `(B, C, Δ)`, and `EX-S` generalized exponential polynomials `F_i^S(x)` (`\eqref{eq:exponential}`) |
| [`IMEXPreservation.lean`](Papers/arxiv_2606_23211/IMEXPreservation.lean) | Sec. 6.2, 6.3 (`prop:EE_J1_structure`, `subsec:dominance`, `prop:imex_exact_preservation`, `thm:imex_sufficient`) | Exact identity `P_{-1}^{IMEX}(μ) = h_t^2 h(μ)`, sharp IMEX Turing-preservation iff, diagonal dominance threshold `h_t^{dom}`, and Theorem `\ref{thm:imex_sufficient}` |
| [`BenchmarkThresholds.lean`](Papers/arxiv_2606_23211/BenchmarkThresholds.lean) | Sec. 7.1 (`subsec:benchmarks_homogeneous`, `tab:hom_thresholds_section7`) | Exact Example 1 & 2 invariants (`τ*`, `δ*`, `m`, `β`, continuous Turing band) and Table `\ref{tab:hom_thresholds_section7}` checks |
| [`IEAlgebraicDiagnostics.lean`](Papers/arxiv_2606_23211/IEAlgebraicDiagnostics.lean) | Sec. 4.2.1, 7.2 (`subsec:motivating_imex_spurious`, `subsec:IE_algebraic_diagnostics`, `tab:colour_convention`, `tab:IE_algebraic_example1`–`2`) | Mode-free `IE-S` criterion, five-colour parameter-plane maps, Example 1 IMEX `ρ ≈ 1.0387 > 1` and Tables 5–6, plus small-`h_t` asymptotic parameter-plane recovery |
| [`EXModalDiagnostics.lean`](Papers/arxiv_2606_23211/EXModalDiagnostics.lean) | Sec. 7.3 (`subsec:EX_modal_diagnostics`, `eq:EX_margins_example1`–`2`) | Retained ECDF modes `\Lambda_h^M`, fixed-mesh `EX-S` criterion, modal margins `m₁, m_{1,T}, m₂`, and small-`h_t` recovery on retained Turing modes |
| [`EXModalBenchmarks.lean`](Papers/arxiv_2606_23211/EXModalBenchmarks.lean) | Sec. 7.2–7.3 (`subsubsec:EX_margins_benchmarks`, `subsubsec:EX_region_maps`) | `[0, 10]^2` (`h = 0.1`, `M = 500`) modal bounds, Example 1 & 2 `EX-S` diagnostics, and uniform `[0.69, 0.70] × [1.99, 2.01]` box classifications |
| [`GreenCoverage.lean`](Papers/arxiv_2606_23211/GreenCoverage.lean) | Sec. 7.4, 7.5, 8 (`subsec:green_coverage_section7`, `subsec:comparative_summary`, `sec:conclusions`) | Two-dimensional Lebesgue `greenCoverage`, Borel measurability, dominated-convergence limits `G^S(h_t) → 1`, Example 2 box `0`/`1` coverage, and comparative synthesis |
