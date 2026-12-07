# Pressure Beneath a Periodic Travelling Water-Wave in Constant-Vorticity Flow over a Flat Bed

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical analysis in Adrian Constantin, Nicolas Gindrier, and
Otmar Scherzer, *"Pressure beneath a periodic travelling water-wave in constant-vorticity flow
over a flat bed"* (`arXiv:2602.21077v3`, `cgs-revised.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the staged LaTeX source `cgs-revised.tex` of Adrian Constantin, Nicolas
Gindrier, and Otmar Scherzer, *"Pressure beneath a periodic travelling water-wave in
constant-vorticity flow over a flat bed"*, `arXiv:2602.21077v3`.

1. **Threshold inequality direction in the Appendix 2 conclusion (eqs. `(bol)` and `(clp4)` vs. Section 2.1.3 and Section 3.4)**:
   - **Preprint text**: Section 2.1.3 states that the bed-to-surface dynamic pressure ratio lies
     strictly in `(-1, 1)` (eq. `(clp3)`) *unless* eq. `(bol)` holds (`ω² ≥ bedSurfaceVorticitySq(δ)`).
     Appendix 2 proves that for `ω < 0` on the `+` branch (and by `ω ↦ -ω` symmetry for `ω > 0`
     on the `-` branch), the lower bound `-1` in eq. `(clp4)` is equivalent to eq. `(sshear)`
     (`ω² < bedSurfaceVorticitySq(δ)`), which Appendix 2 itself notes is *"precisely the opposite
     of (bol)"*. The concluding sentences of Appendix 2 then invert the direction, writing *"We
     thus verified (clp4) if (bol) holds"* and describing the failure of the lower bound *"if (bol)
     fails"*, whereas Section 3.4 (eqs. `(cl2)` and `(cl1)`) uses the intended direction that
     eq. `(clp3)` holds when eq. `(bol)` fails.
   - **Mathematical resolution**: For `ω < 0` on the `+` dispersion branch and for `ω > 0` on the
     `-` dispersion branch, the ratio lies in `(-1, 1)` if and only if `ω² < bedSurfaceVorticitySq(δ)`
     (eq. `(sshear)`); when eq. `(bol)` holds (`ω² ≥ bedSurfaceVorticitySq(δ)`), the ratio is
     `≤ -1` (and strictly `< -1` when strict inequality holds).
   - **Formalization**: `DynamicPressureIrrotAndNoReversal.lean` proves the exact equivalences
     `neg_one_lt_bedToSurfaceRatio_neg_plus_iff`, `bedToSurfaceRatio_neg_plus_lt_neg_one_iff`,
     `neg_one_lt_bedToSurfaceRatio_pos_minus_iff`, and `bedToSurfaceRatio_pos_minus_lt_neg_one_iff`.
     `ErrataExamples.lean` proves the explicit counterexample `errata_bol_direction_counterexample`
     at `δ = 1 / (2π)` and `ω = 4`, where eq. `(bol)` holds yet the `-` branch ratio is strictly
     less than `-1`.

2. **Negative-vorticity case split and crest/trough extrema wording (Section 3.3)**:
   - **Preprint text**: Section 3.3 considers negative vorticity (`ω < 0`) for stationary or
     right-propagating waves (`ĉ = ĉ_+ ≥ 0`) and splits into two cases according to whether `ω`
     satisfies eq. `(bol)`. In the first bullet it assumes eq. `(bol)` together with `ĉ > 0`; in
     the second bullet (when eq. `(bol)` fails) it writes that eqs. `(lptop)–(lpbed)` imply the
     overall maximum/minimum of `p̂` is at the *"wave trough/crest"*, before showing `p̂_x > 0` on
     `(-1/4, 1/4) × [-1, 0]` for `ĉ > 0` and concluding that Figure 4 (maximum at the wave crest,
     minimum at the wave trough) remains valid.
   - **Mathematical resolution**: For `ω < 0` on the `+` dispersion branch, `0 ≤ ĉ_+` is equivalent
     to `ω² ≤ stationaryVorticitySq(δ) = tanh(2π δ) / (2π δ - tanh(2π δ))` (Sections 2.2.1–2.2.2).
     Since `stationaryVorticitySq(δ) < bedSurfaceVorticitySq(δ)` for every `δ > 0`, every
     stationary or right-propagating negative-vorticity wave automatically satisfies
     `ω² < bedSurfaceVorticitySq(δ)`, so the first bullet's eq. `(bol)` hypothesis cannot occur
     and eq. `(clp3)` always holds. Moreover, since `A > 0` gives `p̂(1/4, 0) = A > -A = p̂(-1/4, 0)`
     and `p̂_x > 0` on `(-1/4, 1/4) × (-1, 0]`, the unique global maximum on `[-1/4, 1/4] × [-1, 0]`
     is always at the wave crest `(1/4, 0)` and the unique global minimum is always at the wave
     trough `(-1/4, 0)`.
   - **Formalization**: `DynamicPressureIrrotAndNoReversal.lean` unifies the negative-vorticity
     analysis under `0 ≤ nondimSpeedPlus δ ω` (`negVorticity_horzFactor_pos`,
     `negVorticity_horzFactor_pos_Ioc`, `negVorticity_partialY_signs`,
     `negVorticity_partialX_signs_of_pos`, `negVorticity_partialX_signs_of_zero`,
     `negVorticity_global_max_unique`, `negVorticity_global_min_unique`), proving unique global
     extrema at `(1/4, 0)` and `(-1/4, 0)`. `ErrataExamples.lean` additionally proves
     `negVorticity_nonnegSpeed_lt_bedSurfaceVorticitySq`, confirming that `0 ≤ ĉ_+` with `ω < 0`
     forces `ω² < bedSurfaceVorticitySq(δ)` and `-1 < bedToSurfaceRatio < 1`.

*Note on manuscript revision history*: `cgs-revised.tex` (`arXiv:2602.21077v3`) already corrects
two typographical slips that appeared in `v1`—eq. `(vort0)` in Section 2.1 already reads
`0 = U_Y - V_X`, and the first eq. `(derpx)` display in Section 3.3 already reads
`p̂_x(x, -1) ≥ 0`. The lemmas `totalVorticity_eq_omega_iff_perturbation_irrotational`,
`errata_vort0_counterexample`, and `errata_negVorticity_surface_px_counterexample` are retained in
`ErrataExamples.lean` as direct verifications of the corrected v3 equations.

## Source & Attribution

- **Title**: *Pressure beneath a periodic travelling water-wave in constant-vorticity flow over a flat bed*
- **Author(s)**: Adrian Constantin, Nicolas Gindrier, Otmar Scherzer
- **Copyright**: Copyright © 2026 Adrian Constantin, Nicolas Gindrier, Otmar Scherzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21077 (`arXiv:2602.21077v3`); arXiv physics.flu-dyn, math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, derivations, and results in Sections 2–4 and
Appendices 1–2 of `arXiv:2602.21077v3` (`cgs-revised.tex`) under standard Lean axioms:

1. **Governing equations, nondimensionalization, Fourier decomposition, and dispersion**
   (Section 2 and Appendix 1):
   - Equivalence between the physical free-boundary Euler system with constant vorticity
     `Ω` over a flat bed `Y = -d` and the nondimensional system in parameters `(δ, ε, ω)`.
   - Verification of the linearized travelling-wave system in a moving frame (`ĉ`), elliptic
     Laplace-type PDE `δ² v̂_{xx} + v̂_{yy} = 0`, stream-function identities (`û = ψ̂_y`,
     `v̂ = -ψ̂_x`), quadratic dispersion relation for each Fourier wavenumber `k ≥ 1`, and
     non-superposition of distinct Fourier modes.
   - Stationary waves (`ĉ = 0`, wave blocking): necessary and sufficient condition
     `ω² = tanh(2π δ) / (2π δ - tanh(2π δ))` and unique solvability for `δ > 0` (given
     `ω ≠ 0`) and for `ω > 0` (given `δ > 0`).
   - Complete classification of right-propagating waves (`ĉ > 0`) for irrotational (`ω = 0`),
     favourable (`ω > 0`, fast and slow waves), and adverse (`ω < 0`) currents, together with
     the flow-reversal criterion `0 < ĉ < ω` and critical layer depth `y₀ = (ĉ - ω)/ω ∈ (-1, 0)`.

2. **Extrema of the dynamic pressure** (Section 2.1.3, Appendix 2, and Section 3):
   - Surface-to-bed dynamic pressure ratios on the periodicity box `[-1/4, 1/4] × [-1, 0]` and
     vertical monotonicity along `x = ±1/4` in the absence of flow reversal.
   - Irrotational flow (`ω = 0`, Section 3.1), positive vorticity without flow reversal
     (`ω > 0`, `+` branch, Section 3.2), and negative vorticity (`ω < 0`, `+` branch, both
     `ĉ > 0` and stationary `ĉ = 0`, Section 3.3): partial derivative signs and unique global
     maximum at the wave crest `(1/4, 0)` and unique global minimum at the wave trough `(-1/4, 0)`.
   - Positive vorticity with flow reversal (`ω > 0`, `-` branch,
     `ω² > tanh(2π δ)/(2π δ - tanh(2π δ))`, Section 3.4):
     sign partition of `p̂_y` across `x = 0` and `y = y₀`, unique depth level `y_+ ∈ (y₀, 0)`
     where `p̂_x` changes sign, corner vs. critical-line ordering, and complete classification
     of global extrema across the strong-vorticity regime (attained on the critical line at
     `(-1/4, y₀)` and `(1/4, y₀)`) and the moderate-vorticity regime (crest/trough vs. critical
     line governed by the exact threshold inequality in `ω²`, monotonicity of `y₀(ω)`, and
     non-emptiness of both sub-regimes).

3. **Hydrodynamic pressure** (Section 4):
   - Strict increase of total pressure `P(x, y) = P_atm - ρ g d y + ε ρ g d p̂(x, y)` with
     depth (`P_y < 0` on `ℝ × [-1, 0]`) for sufficiently small amplitude parameter `ε > 0`.
   - Fixed-depth horizontal monotonicity and extrema along `[-1/4, 1/4]`: without flow reversal,
     maximum below the crest (`x = 1/4`) and minimum below the trough (`x = -1/4`) at every
     depth level `y ∈ [-1, 0]`; with flow reversal, sign reversal across `y = y_+ ∈ (y₀, 0)`
     so that the maximum lies below the crest for `y > y_+` and below the trough for `y < y_+`
     (including along the flat bed `y = -1`), with global extrema on the periodicity box at
     `(1/4, -1)` / `(-1/4, 0)` without flow reversal and `(-1/4, -1)` / `(-1/4, 0)` with flow
     reversal.

Physical reference data (Section 2.1.1, e.g. ocean densities and wind-drift empirical estimates)
and numerical plot illustrations are descriptive background and not theorem statements. Minor
statement discrepancies in `cgs-revised.tex` are documented in `## Formalization Notes` with
compiling verifications in `ErrataExamples.lean`.

## Module Map

- `Papers/arxiv_2602_21077.lean`: root module importing all formalization files.
- `Papers/arxiv_2602_21077/Defs.lean`: governing PDE predicates, Fourier modes, dispersion
  branches, critical layer, vorticity thresholds, and dynamic/hydrodynamic pressure definitions.
- `Papers/arxiv_2602_21077/HyperbolicHelpers.lean`: positivity, bounds, derivatives, strict
  monotonicity, and bijection theorems for hyperbolic and dispersion functions.
- `Papers/arxiv_2602_21077/GoverningAndDispersion.lean`: nondimensionalization, Fourier mode
  solvability, non-superposition of modes, stationary-wave blocking, right-propagating wave
  classification, and flow-reversal criteria (Section 2 and Appendix 1).
- `Papers/arxiv_2602_21077/DynamicPressureIrrotAndNoReversal.lean`: surface-to-bed pressure
  ratios and global dynamic-pressure extrema for irrotational, positive-vorticity non-reversing,
  and negative-vorticity flows (Section 2.1.3, Appendix 2, and Sections 3.1–3.3).
- `Papers/arxiv_2602_21077/DynamicPressureReversal.lean`: derivative sign partitions, level
  `y_+`, and complete global dynamic-pressure extrema classification in the flow-reversal
  regime (Section 3.4).
- `Papers/arxiv_2602_21077/HydrodynamicPressure.lean`: depth monotonicity, fixed-depth
  horizontal extrema, sign flip across `y_+`, and global extrema of the total hydrodynamic
  pressure (Section 4).
- `Papers/arxiv_2602_21077/ErrataExamples.lean`: compiling counterexample and threshold
  verification for the Appendix 2 direction slip and Section 3.3 negative-vorticity case split,
  together with retained verifications of equations corrected between v1 and v3.
