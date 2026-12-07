# Accelerating Scaling Solutions from Dark Matter Particle Creation (`arXiv:2604.21770v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Accelerating scaling solutions from dark matter particle creation*
- **Author(s)**: Sudip Halder, Jaume de Haro, Supriya Pan, Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty
- **Copyright**: Copyright © 2026 Sudip Halder, Jaume de Haro, Supriya Pan, Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21770 (`arXiv:2604.21770v2`); DOI: https://doi.org/10.1016/j.physletb.2026.140483; Phys. Lett. B 877 (2026) 140483
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the compiled text of
`Matter_Creation+interaction.tex` (lines 1–1521, stopping at
`\end{document}`; uncompiled material after `\end{document}` on lines 1522–2167 is excluded).
Every theorem, definition, ODE derivation, stability proof, instability disproof, and 4D
baryon-and-radiation extension is proved inside `namespace Papers.arxiv_2604_21770`.

Sharp boundary and table discrepancies identified during formalization (such as boundary threshold
collapses in Models A, B, E, and F, table omissions in Models D, E, and F, and two prose
overstatements in Section 4) are formally proved, sharply repaired, and documented in
[Formalization Notes](#formalization-notes). Numerical evolution and phase-portrait plots
(`phase-plot*.pdf`, `Evolution-Plot*.pdf`) are not executed as floating-point ODE integrations;
instead, their underlying dynamical equilibria, invariant manifolds, deceleration regimes, and
exact parameter-value witnesses (`ptA4_hurwitz_regimes_witness`, `ptE5_fig5_fig6_witness`) are
verified analytically.

## Module Structure

- [`Papers/arxiv_2604_21770.lean`](Papers/arxiv_2604_21770/) — Root umbrella module exporting all
  23 submodules organized into the twelve module groups below.
- [`Defs.lean`](Papers/arxiv_2604_21770/Defs.lean) — Compact phase space `physicalDomain` (`[0, 1] × [0, 1]`), cosmological
  parameters (`omegaF`, `decelerationParam`, `creationPressure`, `effectiveEosDm`,
  `effectiveEosF`), six interaction prescriptions (`interactionA`–`interactionF`), and
  autonomous/regularized vector fields (`generalSystem`, `regZ`, `vfA`–`vfF`).
- [`StabilityTools.lean`](Papers/arxiv_2604_21770/StabilityTools.lean) — Reusable analytical ODE tools: boundary and
  exponential barrier invariance, compact rectangle traps, Chetaev/quadratic-wedge/logistic
  instability criteria, local boundary exit, and planar Hurwitz trace/determinant eigenvalue API.
- [`FieldEquations.lean`](Papers/arxiv_2604_21770/FieldEquations.lean) — Section 2–3.0 derivations: total energy
  conservation, FLRW chain-rule ODE (`hasDerivAt_xz_of_flrw`), `(1 - z)` regularization and time
  reparametrization (`hasDerivAt_reparam_generalSystem_vf`), `q → -∞` along `z → 1⁻`, and
  indeterminacy of `q` at `(0, 1)` (`not_tendsto_decelerationParam_at_zero_one`).
- [`ModelA.lean`](Papers/arxiv_2604_21770/ModelA.lean) — Global DM interaction `Q = μ H ρ_dm` (`α > 0, μ > 0`): invariance
  (`μ ≥ 0`) vs. boundary exit (`μ < 0`), full equilibrium classification `A₀`–`A₄`, caption
  eigenvalues `λ₁,₂`, and local asymptotic stability of the accelerating scaling attractor `A₄`
  for `μ > 0`.
- [`ModelB.lean`](Papers/arxiv_2604_21770/ModelB.lean) (with [`ModelBSetup.lean`](Papers/arxiv_2604_21770/ModelBSetup.lean),
  [`ModelBBoundary.lean`](Papers/arxiv_2604_21770/ModelBBoundary.lean), [`ModelBCenter.lean`](Papers/arxiv_2604_21770/ModelBCenter.lean)) — Local
  DM interaction `Q = Γ ρ_dm` (`α > 0, β > 0`): invariance (`β ≥ 0`) vs. exit (`β < 0`),
  equilibria `B₀`–`B₅`, caption eigenvalues `ψ₁,₂` with `psiB_F_pos` and `jacB_ptB4_disc_pos`
  (`eval_charpoly_jacB_ptB4`) confirming `B₄` is a real-eigenvalue stable node, `B₁` stability at
  `α ≤ β`, collapse disproofs at `α = β`, and local asymptotic stability of `B₄` iff `0 < β < α`.
- [`ModelC.lean`](Papers/arxiv_2604_21770/ModelC.lean) — Global second-fluid interaction `Q = ξ H ρ_f` (`α > 0, ξ < 0`):
  global invariance (`ξ ≤ 0`), `C₀`–`C₃`, Hurwitz stability of `C₃` for `ξ < 3(1 + w)`
  (unconditional on `α > 0, ξ < 0, w ≥ 0`), auxiliary invariant curve `ptCcurve` at
  `ξ = 3(1 + w)` (outside `ξ < 0`), and proof that no accelerating scaling attractor exists.
- [`ModelD.lean`](Papers/arxiv_2604_21770/ModelD.lean) — Local second-fluid interaction `Q = Γ̃ ρ_f` (`α > 0, γ < 0`):
  invariance (`γ ≤ 0`), `D₀`–`D₄`, Hurwitz stability of `D₃` for `γ < α(1 + w)` (unconditional on
  `α > 0, γ < 0, w ≥ 0`), `D₁(1, 0)` instability at `w = 0`, auxiliary reversed-flow interior
  saddle `ptD_int` (`0 < γ < α(1 + w)`, outside `γ < 0`), and non-existence of accelerating
  scaling attractors for all `γ : ℝ`.
- [`ModelE.lean`](Papers/arxiv_2604_21770/ModelE.lean) (with [`ModelESetup.lean`](Papers/arxiv_2604_21770/ModelESetup.lean),
  [`ModelEBoundary.lean`](Papers/arxiv_2604_21770/ModelEBoundary.lean), [`ModelECenterAux.lean`](Papers/arxiv_2604_21770/ModelECenterAux.lean),
  [`ModelECenter.lean`](Papers/arxiv_2604_21770/ModelECenter.lean)) — Global mixed interaction
  `Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`: global invariance for all `δ`, `E₀`–`E₆`, caption eigenvalues
  `Ψ₁,₂`, Lyapunov stability of `E₄` for `δ ≤ 3(1 + w)`, collapse of `E₅` at `δ = 3(1 + w)`, and
  local asymptotic stability of `E₅` for `δ > 3(1 + w)` (including Fig. 5–6 witnesses).
- [`ModelF.lean`](Papers/arxiv_2604_21770/ModelF.lean) (with [`ModelFSetup.lean`](Papers/arxiv_2604_21770/ModelFSetup.lean),
  [`ModelFBoundary.lean`](Papers/arxiv_2604_21770/ModelFBoundary.lean)) — Local mixed interaction
  `Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`: global invariance, `F₀`–`F₇`, caption eigenvalues `Φ₁,₂`, omitted
  `w = 0, ν = α` equilibrium curve `ptFcurve`, threshold stability/instability repairs at
  `F₂`/`F₃`/`F₄`/`F₆`, and non-existence of accelerating scaling attractors.
- [`BlockStability.lean`](Papers/arxiv_2604_21770/BlockStability.lean) — Direct 4D quadratic Lyapunov theorem
  (`isLocallyAsymptoticallyStable_blockUpper_of_hurwitz`) for block-upper-triangular Hurwitz
  Jacobians on `(ℝ × ℝ) × (ℝ × ℝ)`.
- [`Comparison.lean`](Papers/arxiv_2604_21770/Comparison.lean) — Unified Section 4–5 and Figure 7 classification
  (`IsAcceleratingScalingAttractor`, `fig7_accelerating_scaling_classification`, necessity of
  `α > 0`, non-interacting limit, Section 4 prose disproofs, and 2D FLRW witness `flrw_nonvacuity_2d`).
- [`Extended4D.lean`](Papers/arxiv_2604_21770/Extended4D.lean) (with [`Extended4DDefs.lean`](Papers/arxiv_2604_21770/Extended4DDefs.lean),
  [`Extended4DEpochs.lean`](Papers/arxiv_2604_21770/Extended4DEpochs.lean)) — Four-dimensional FLRW system with
  independently evolving baryons and radiation (`hasDerivAt_xzybyr_of_flrw`), explicit piecewise
  continuous extensions `qReg4D_E`/`qReg4D_F` with continuity on `physicalDomain4D`
  (`continuousOn_qReg4D_E`, `continuousOn_qReg4D_F`), exact radiation-to-baryon heteroclinic for
  `y_b ∈ [0, 1]` (`isGlobalForwardODESol_radToBaryon`), instability of both early epochs across
  Models A–F (`radiation_baryon_epochs_models_A_to_F`), exact 2D-vs-4D invariance of accelerating
  scaling attractors (`acceleratingScalingAttractor4D_iff_2d`), and 4D FLRW witness `flrw_nonvacuity_4d`.

## Main Highlights & Joint Non-Vacuity

- **Unified classification (`Comparison.fig7_accelerating_scaling_classification`)**: Given
  `α > 0` and `w ≥ 0`, genuine accelerating scaling attractors (`0 < Ω_dm < 1`, `0 < z < 1`,
  `q < 0`, local asymptotic stability) exist if and only if `μ > 0` in Model A, `0 < β < α` in
  Model B, `δ > 3(1 + w)` in Model E, and never in Models C, D, or F.
- **4D Cosmological Sequence & Slice Invariance (`Extended4D`)**: Including baryons and radiation
  preserves the radiation (`q = 1`) → baryon (`q = 1/2`) → dark-matter/scaling transition while
  leaving accelerating scaling attractors invariant (`acceleratingScalingAttractor4D_iff_2d`).
- **Joint FLRW Witnesses**: `Comparison.flrw_nonvacuity_2d` and `Extended4D.flrw_nonvacuity_4d`
  construct smooth time-dependent FLRW Hubble and density trajectories jointly satisfying all
  Friedmann equations, coupled and independent continuity laws, negative creation pressure, and
  the autonomous ODE chain rules.

## Formalization Notes

All entries below refer to the compiled LaTeX source
`Matter_Creation+interaction.tex` (lines 1–1521, stopping at
`\end{document}`; draft material after `\end{document}` on lines 1522–2167 is excluded) for:

> Sudip Halder, Jaume de Haro, Supriya Pan, Emmanuel N. Saridakis, Tapan Saha, and Subenoy
> Chakraborty, *"Accelerating scaling solutions from dark matter particle creation"*,
> `arXiv:2604.21770v2` (*Phys. Lett. B* 877 (2026) 140483, DOI
> `10.1016/j.physletb.2026.140483`).

The paper fixes global standing assumptions `α > 0` and `w ≥ 0`, together with per-model
admissible parameter regions guaranteeing forward invariance of the physical phase space:
`μ > 0` for Model A (`L451–455`), `β > 0` for Model B (`L557–560`), `ξ < 0` for Model C
(`L681–685`), and `γ < 0` for Model D (`L738–742`). Each entry below documents a mathematical
discrepancy inside the corresponding admissible parameter region, together with its formal
disproof theorem and sharp repaired formulation inside `namespace Papers.arxiv_2604_21770`
(verified strictly under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Model A (`Q = μ H ρ_dm`) — Boundary Threshold (`Table 1`, lines 1277–1278)

1. **`A₀(0, 0)` at `μ = 3w` (lines 1277–1278)**: Table 1 classifies `A₀` as `"Saddle if μ ≥ 3w"`.
   At `μ = 3w`, the Jacobian `jacA w α (3 * w) (0, 0)` has eigenvalues `((3/2)(1 + w), 0)` and is
   non-hyperbolic (`Papers.arxiv_2604_21770.jacA_ptA0_degenerate_at_threshold`). It remains
   unstable (`Papers.arxiv_2604_21770.not_isLyapunovStableIn_vfA_ptA0`), while the hyperbolic
   saddle behavior holds strictly for `μ > 3w` (`not_isLyapunovStable_vfA_ptA0_saddle`).
   - *(Note on `A₃`: on Model A's admissible region `α > 0, μ > 0, w ≥ 0`, the Table 1 condition
     `μ ≤ 3w, w ≠ 0` at `L1288` yields `0 < μ ≤ 3w`, so `A₃ ∈ physicalDomain` holds via
     `ptA3_mem_physicalDomain`. `ptA3_not_mem_physicalDomain_of_neg` records the `μ < 0` regime
     outside Model A's admissible region.)*

### 2. Model B (`Q = Γ ρ_dm`) — Boundary Collapse at `α = β` (`Sec. 3.1.2` line 619; `Table 1` lines 1313–1325)

1. **`B₃(1 - β / α, 1)` at `α = β` (lines 1313–1317)**: Table 1 includes `α = β` in the existence
   and `"q → -∞"` acceleration row of `B₃`. At `α = β > 0`, `B₃` collapses onto `B₁ = (0, 1)`
   (`Ω_dm = 0`), where `decelerationParam` is indeterminate (neither converging to any finite limit
   nor diverging to `-∞` along `(0, 1)²`), while `B₁` is Lyapunov stable in `physicalDomain`
   (`Papers.arxiv_2604_21770.ptB3_collapse_erratum_of_eq`).
   - **Sharp repair**: Saddle instability and `q → -∞` hold strictly for `0 ≤ β < α`
     (`not_isLyapunovStableIn_vfB_ptB3`, `tendsto_decelerationParam_ptB3`).
2. **`B₄` at `α = β` (lines 1320–1325)**: Table 1 lists existence `α ≥ β` and stability `"Stable"`
   with `0 < Ω_dm < 1` and `q = -1`. At `α = β > 0`, `ptB4 w α α = B₁ = (0, 1)` (`Ω_dm = 0`), outside
   `(0, 1)²`, with identically zero Jacobian `jacB = 0` and undetermined `q`
   (`Papers.arxiv_2604_21770.ptB4_collapse_of_eq`).
   - **Sharp repair**: `B₄` is a genuine accelerating scaling attractor if and only if
     `0 < β ∧ β < α` (`isLocallyAsymptoticallyStable_vfB_ptB4`,
     `acceleratingScalingAttractor_vfB_iff_eq_ptB4`).

### 3. Model C (`Q = ξ H ρ_f`) — Caption Typo (`Table 2`, line 1403)

1. **Table 2 caption misprint (line 1403)**: The caption reads `$Q = \mu H \rho_f$` rather than
   `$Q = \xi H \rho_f$` (used in line 1357 and Eq. (21)).
   - *(Note on `C₃`: on Model C's admissible region `α > 0, ξ < 0, w ≥ 0` (`L681–685`), `ξ < 3(1 + w)`
     holds unconditionally, so Table 2's `"Stable"` entry for `C₃` at `L1375` is verified in full by
     `isLocallyAsymptoticallyStable_vfC_ptC3_of_nonpos` and `isLocallyAsymptoticallyStable_vfC_ptC3`.)*

### 4. Model D (`Q = Γ̃ ρ_f`) — `D₁` at `w = 0` (`Table 2`, lines 1387–1388)

1. **`D₁(1, 0)` at `w = 0` (lines 1387–1388)**: Table 2 states `"Saddle if w > 0"` and omits `w = 0`,
   where `D₁` lies on the unstable equilibrium line `D₄(x_c, 0)` (`jacD_one_zero_w_zero`,
   `not_isLyapunovStableIn_vfD_ptD1`).
   - *(Note on `D₃` and `ptD_int`: on Model D's admissible region `α > 0, γ < 0, w ≥ 0` (`L738–742`),
     `γ < α(1 + w)` holds unconditionally, so Table 2's `"Stable"` entry for `D₃` at `L1395–1396`
     is verified in full by `isLocallyAsymptoticallyStable_vfD_ptD3_of_nonpos` and
     `isLocallyAsymptoticallyStable_vfD_ptD3`. The auxiliary interior saddle `ptD_int` occurs only
     in the reversed-flow regime `0 < γ < α(1 + w)` outside `γ < 0`.)*

### 5. Model E (`Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`) — Boundary Collapse of `E₅` & `E₆` (`Sec. 3.3.1`, `Sec. 4` line 1024, `Table 3` lines 1442–1452)

1. **`E₅` at `δ = 3(1 + w)` (lines 1024, 1442–1445)**: Sec. 4 and Table 3 state `E₅` is a stable
   accelerating coexistence scaling solution for `δ ≥ 3(1 + w)`. At `δ = 3(1 + w)`, `ptE5`
   collapses onto the DM-dominated boundary point `ptE4 = (1, 3 / (3 + α))` (`Ω_dm = 1`), outside
   `(0, 1)²`, with zero determinant (`Papers.arxiv_2604_21770.ptE5_collapse_of_eq`). At
   `δ = 3(1 + w)`, `E₄` remains Lyapunov stable in `physicalDomain`
   (`isLyapunovStableIn_vfE_ptE4_of_eq`), while no coexistence equilibrium exists
   (`no_scaling_equilibrium_vfE_of_le`).
   - **Sharp repair**: `E₅` is an interior accelerating scaling attractor iff `δ > 3(1 + w)`
     (`isLocallyAsymptoticallyStable_vfE_ptE5`, `acceleratingScalingAttractor_vfE_iff_eq_ptE5`).
2. **`E₆(x_c, 0)` at `w = 0, δ = 0` (line 1447)**: Table 3 states `δ = 3w, w ≠ 0`, omitting the
   `w = 0, δ = 0` equilibrium line (`ptE6_w_zero_erratum`).

### 6. Model F (`Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`) — `F₃` Stability, Boundary Thresholds, and Omitted `w = 0` Curve (`Sec. 3.3.2` lines 905–915, `Sec. 4` line 1033, `Sec. 4.2` lines 1115, 1167, `Table 3` lines 1469–1493)

1. **`F₃(1, 1)` stability claim (lines 908–909, 1033, 1115, 1167)**: Prose claims `F₃` is
   `"stable for ν < α"`, contradicting Table 3 (lines 1473–1475, eigenvalues `(ν - α, α / 2)`).
   For every `ν : ℝ` (`α > 0`), `F₃` is unstable (`Papers.arxiv_2604_21770.not_isLyapunovStableIn_vfF_ptF3`,
   `not_isLyapunovStable_vfF_ptF3`).
2. **`F₄(1, 3 / (3 + α))` at `ν = α(1 + w)` (lines 911, 1480)**: Prose and Table 3 claim `F₄` is
   `"stable for ν ≤ α(1 + w)"`. While locally asymptotically stable for `ν < α(1 + w)`
   (`isLocallyAsymptoticallyStable_vfF_ptF4`), at `ν = α(1 + w)` with `w > 0, α > 0`, `F₄` is
   unstable in `physicalDomain` (`Papers.arxiv_2604_21770.not_isLyapunovStableIn_vfF_ptF4_of_eq_pos`),
   and at `w = 0, ν = α` it sits on the omitted equilibrium curve `ptFcurve α x_c = (x_c, 3 / (3 + α x_c))`
   (`ptFcurve_eq_zero_of_w_zero_eq`), where `F₄` is Lyapunov stable in `physicalDomain`
   (`isLyapunovStableIn_vfF_ptF4_of_eq_w_zero`) but not locally attracting
   (`not_isLocallyAsymptoticallyStable_vfF_ptF4_of_eq_w_zero`).
3. **`F₂(0, 1)` at `ν = α` (lines 906, 1469–1471)**: Table 3 omits `ν = α`, where `F₂` is unstable
   in `physicalDomain` for `w > 0` (`not_isLyapunovStableIn_vfF_ptF2_of_eq_pos`) and Lyapunov stable
   in `physicalDomain` for `w = 0` (`isLyapunovStableIn_vfF_ptF2_of_eq_w_zero`).
4. **`F₅` boundary endpoints (lines 1485–1488)**: Table 3 writes `ν ≥ α, α(1 + w) - ν ≥ 0`, but at
   `ν = α` (`w ≠ 0`), `F₅` collapses to `F₂(0, 1)` (`ptF5_collapse_of_eq_left`), and at
   `ν = α(1 + w)` (`w > 0`), `F₅` collapses to `F₄` (`ptF5_collapse_of_eq_right`).
5. **`F₆(x_c, 1)` at `x_c = 0, w = 0` (line 1490)**: Table 3 states `F₆(x_c, 1)` is `"Unstable"`
   for all `0 ≤ x_c ≤ 1`, whereas `F₆(0, 1) = F₂` is Lyapunov stable in `physicalDomain` when
   `w = 0` (`isLyapunovStableIn_vfF_ptF6_zero_of_w_zero`).

### 7. Section 4 Qualitative Criteria Discrepancies (`Sec. 4.1`, lines 988–991, 1036–1044)

1. **`"only Q = μ H ρ_dm or Q = Γ ρ_dm"` (lines 988–991)**: Contradicts Model E (`lines 1017–1027`
   and Fig. 7), which also produces the accelerating scaling attractor `E₅` for `δ > 3(1 + w)`.
   - **Disproof**: `Papers.arxiv_2604_21770.sec4_not_only_models_A_B_disproof`.
2. **`"if and only if three requirements"` (lines 1036–1044)**: Sufficiency of the three listed
   qualitative conditions fails at the boundary thresholds `α = β > 0` (Model B) and
   `δ = 3(1 + w) > 0` (Model E), where `Q > 0`, `α > 0`, and the DM / global-mixed density forms
   hold yet no accelerating scaling attractor exists.
   - **Disproof and sharp repair**: `Papers.arxiv_2604_21770.sec4_three_conditions_not_sufficient_disproof`
     and `Papers.arxiv_2604_21770.fig7_accelerating_scaling_classification`.

### 8. Evolution Plot Captions (`Figs. 2, 4, 6`, lines 512–514, 599–606, 864–868)

The captions of Figs. 2, 4, and 6 describe plotting the evolution versus e-folding number `N` for the
regularized autonomous systems Eqs. (17)–(18), (19)–(20), and (25)–(26), whose independent variable
is the regularized time `τ` related by `dN / dτ = 1 - z` (`1 - z ≠ 1` whenever `z > 0`). Formalized
in `Papers.arxiv_2604_21770.hasDerivAt_reparam_generalSystem_vf` and
`Papers.arxiv_2604_21770.time_rescaling_factor_ne_one`.
