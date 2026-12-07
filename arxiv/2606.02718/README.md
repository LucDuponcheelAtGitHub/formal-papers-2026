# Resonant Delay in a Stationary Quantum Clock (`arXiv:2606.02718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul C. W. Davies and Damien A. Easson, *"Resonant delay in a stationary
quantum clock: Lifting the threshold mask"*, `arXiv:2606.02718v1`
(`main.tex`). All declarations live in
`namespace Papers.arxiv_2606_02718` and are verified with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to compiled source lines in `main.tex`
(`arXiv:2606.02718v1`). Discrepancies are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and repaired locally (Case 1) so that every downstream theorem in
the paper holds cleanly.

### 1. Free-phase convention in the barrier–well–barrier cavity (`eq:deltaP-bwb`, `eq:delta-sm-bwb`)

* **Location**: `main.tex:930–1020` and `L1161–L1172` (Section 7
  `sec:bwb`, `arXiv:2606.02718v1`).
* **Note**: In the general compact-support formulation (`eq:scatt-ansatz-app`,
  `main.tex:1299`) and square-well section (`eq:t-squarewell`, `main.tex:158`), the transmission
  amplitude `t(k)` is defined via `ψ(x) = t(k) e^{ikx}` for `x > L`, so restoring the free phase
  across `[0, L]` multiplies by `e^{ikL}` to form `t(k) e^{ikL}`. By contrast, in the cavity
  composition of Section 7 (`sec:bwb`), the far-right exterior amplitudes `(b_R, a_R)` are
  defined at the outer edge `x = L := 2b + a` (`main.tex:930–943`), so for left incidence (`a_L = 1`,
  `a_R = 0`), the outgoing right amplitude `b_R = t_bwb(E)` in `eq:t-bwb-exact` (`main.tex:975–979`)
  is already equal to the phase-restored factor `t(k) e^{ikL}` (proved in
  `Papers.arxiv_2606_02718.transFactor_bwb_eq_bwbTransComp`).
  Consequently, multiplying `t_bwb(E)` by `e^{ikL}` in `eq:deltaP-bwb` (`main.tex:1005`) and adding
  `k(E) L` to `δ_sm(E)` in `eq:delta-sm-bwb` (`main.tex:1017`) double-counts the free phase `+k L`.
  With that extra factor present, the phase derivative gains `+L / (2 √E)`, and the generic
  subtraction `τ_P^{bwb}(E) + ℓ_thr^{bwb} / √E` in Section 7 (`sec:bwb`, `main.tex:1163–1168`)
  retains an uncancelled `L / (2 √E)` singularity rather than being `O(√E)` as `E → 0⁺`.
* **Formally proved counterexamples (`standard Lean axioms` only)**:
  * `Papers.arxiv_2606_02718.bwb_literal_phaseDeriv_eq_peresClock_add` (`Cavity.lean`): for all
    `U > 0`, `V₀ > 0`, `a ≥ 0`, `b ≥ 0`, and `0 < E < U`, the phase derivative of
    `t_bwb(E) exp(i √E (2b + a))` equals `peresClock (2b + a) V_bwb E + (2b + a) / (2 √E)`.
  * `Papers.arxiv_2606_02718.bwb_literal_deltaP_erratum` (`Cavity.lean`): for any `U, V₀, a, b > 0`
    in the generic sector (`bwbZeroC U V₀ a b ≠ 0`), adding `bwbThrLength U V₀ a b / √E` to the
    literal `eq:deltaP-bwb` phase derivative fails to be `O(√E)` as `E → 0⁺`.
  * `Papers.arxiv_2606_02718.bwbZeroC_4_1_1_1_pos` and
    `Papers.arxiv_2606_02718.bwb_literal_deltaP_erratum_witness` (`Cavity.lean`): explicit generic
    witness at `U = 4`, `V₀ = 1`, `a = 1`, `b = 1` exhibiting the failure.
* **Repair and downstream formalization**:
  Defining `δ_P^{bwb}(E) := arg[t_bwb(E)]` and `δ_sm(E) := χ(E) + q(E) a` removes the duplicate
  `+k L` term (`bwb_repaired_phaseDeriv_eq_peresClock`, `bwb_repaired_delta_sm_phaseDeriv_eq_peresClock`).
  Under this repair, the local Breit–Wigner form (`bwb_peresClock_local_breitWigner`,
  `bwb_subPeresClock_local_breitWigner`) and the generic and exceptional threshold laws
  (`bwb_subPeresClock_isBigO_sqrt`, `tendsto_bwb_subPeresClock_zero`, `bwb_exceptional_asymptotics`)
  hold verbatim as stated.

## Source & Attribution

- **Title**: *Resonant delay in a stationary quantum clock: Lifting the threshold mask*
- **Author(s)**: Paul C. W. Davies, Damien A. Easson
- **Copyright**: Copyright © 2026 Paul C. W. Davies, Damien A. Easson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02718 (`arXiv:2606.02718v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

* **Canonical carriers**: Compactly supported `L¹` potentials on `[0, L]` use canonical
  Carathéodory Schrödinger solutions `TitchmarshWeyl.IsSchrodingerSolOn` and fundamental
  solutions `TitchmarshWeyl.{thetaSol, thetaDeriv, phiSol, phiDeriv}` from
  `PaperLib.Analysis.Spectral.TitchmarshWeyl.Fundamental`; under-barrier asymptotics reuse
  `Real.coth` from `PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`, and complex
  logarithmic phase derivatives reuse `TauCeti.Analysis.SpecialFunctions.Complex.Arg`.
* **Section 7 (`sec:bwb`) phase-convention repair**: As detailed in
  `## Formalization Notes`, the cavity transmission amplitude `t_bwb(E)` in `eq:t-bwb-exact` already
  equals the phase-restored factor `t(k) e^{ikL}`, so multiplying by `e^{ikL}` in `eq:deltaP-bwb`
  (and adding `kL` in `eq:delta-sm-bwb`) double-counts the free phase `+kL`. Both the literal
  disproof (`bwb_literal_deltaP_erratum`, `bwb_literal_deltaP_erratum_witness`) and the repaired
  decomposition (`bwb_repaired_phaseDeriv_eq_peresClock`, `bwb_repaired_delta_sm_phaseDeriv_eq_peresClock`)
  together with all downstream cavity Breit–Wigner and threshold-subtraction results are proved.
* **Numerical figures and outlook remarks**: For Section 8 (`sec:numerics`), the exact two-step
  transfer matrix, unitarity, threshold asymptotics, and rigorous interval bounds on the default
  benchmark `(V₁, V₂, a₁, a₂) = (5.5, 2.3, 0.75, 1.30)` (`C₀ > 0`, `A₀ ≠ D₀`,
  `|-ℓ_thr - (-0.792222)| < 10⁻⁴` within `10⁻²` of `C_thr^fit = -0.783184`) are proved formally;
  numerical grid discretization, plotting (`Fig. 1`, `Fig. 2`), regression quality (`R²`), and the
  informal 3D partial-wave discussion in Section 9 (`sec:discussion`) are outside formal theorem
  scope.

## Module Map

* [`Papers/arxiv_2606_02718.lean`](Papers/arxiv_2606_02718/): Root umbrella importing all paper
  modules.
* [`Papers/arxiv_2606_02718/Defs.lean`](Papers/arxiv_2606_02718/Defs.lean): Compactly supported potentials, transfer
  matrices via `TitchmarshWeyl` fundamental solutions, scattering amplitudes, phase branches, Peres
  clock and Wigner delay definitions, and square-well, square-barrier, BWB cavity, and two-step
  well models.
* [`Papers/arxiv_2606_02718/TransferMatrix.lean`](Papers/arxiv_2606_02718/TransferMatrix.lean): Compact-support
  integrability and `TitchmarshWeyl.IsSchrodingerSolOn` propagation, global existence/uniqueness,
  unit Wronskian (`A D - B C = 1`), left-incidence scattering states, nonvanishing denominator
  (`Δ(k) ≠ 0`), and flux conservation (`|t(k)|² + |r(k)|² = 1`).
* [`Papers/arxiv_2606_02718/LowEnergyAsymptotics.lean`](Papers/arxiv_2606_02718/LowEnergyAsymptotics.lean): Entire
  analyticity in `λ = k²`, even `O(k⁶)` expansions (`eq:abcd-even`), zero-energy boundedness
  criterion (`C₀ = 0 ↔ ∃ bounded nontrivial solution`), phase-branch derivative identity, and smooth
  phase-branch existence.
* [`Papers/arxiv_2606_02718/ThresholdTheorem.lean`](Papers/arxiv_2606_02718/ThresholdTheorem.lean): General Wigner–Peres
  relation (`eq:tauW-tauP`), Theorem 1 (`thm:general-threshold-body`: generic `C₀ ≠ 0` and
  exceptional `C₀ = 0` sectors), Corollary 1 (`cor:general-threshold-body`: `τ_sub = O(√E)`),
  Section 3 `ℓ_thr = 0` and barrier-tunneling remarks, and transfer-matrix concatenation.
* [`Papers/arxiv_2606_02718/SquareWell.lean`](Papers/arxiv_2606_02718/SquareWell.lean): Exact square-well transfer matrix
  and `eq:t-squarewell` match, exact `τ_P(E)` (`eq:tauP-exact`), generic and half-bound threshold
  laws (`eq:tauP-threshold`, `eq:tausub-vanish`, `eq:tauP-halfbound`, `eq:amp-threshold-expansion`),
  interior dwell integral (`eq:tauD-exact`, `eq:tauD-threshold`, `eq:tauD-halfbound`), and
  `eq:tauW-tauP`.
* [`Papers/arxiv_2606_02718/SquareWellResonances.lean`](Papers/arxiv_2606_02718/SquareWellResonances.lean): Exact
  transmission probability (`eq:T-exact`), resonance energies (`eq:En-def`), local Lorentzian and
  arctangent phase expansions (`eq:tausub-Lorentz`, `eq:Hn-def`, `eq:Gamma-def`), dwell-time width
  ratios (`eq:peak-relations`), quantitative near-threshold masking (`eq:masking`) in both fixed-`V₀`
  and fixed-`a` parameterizations, and concrete resonance witness.
* [`Papers/arxiv_2606_02718/Cavity.lean`](Papers/arxiv_2606_02718/Cavity.lean): Symmetric barrier–well–barrier cavity
  single-barrier scattering step matching, unitarity, Fabry–Pérot composition (`eq:t-bwb-exact`),
  Case-1 phase-convention disproof and repair (`eq:deltaP-bwb`, `eq:delta-sm-bwb`), local
  Breit–Wigner expansion (`eq:tauP-bwb-BW-safe`, `eq:Gamma-bwb-safe`), zero-energy matrix
  `T₀ = M_B M_W M_B`, generic/exceptional threshold laws, and joint non-vacuity witness.
* [`Papers/arxiv_2606_02718/TwoStepWell.lean`](Papers/arxiv_2606_02718/TwoStepWell.lean): Asymmetric two-step attractive
  well exact transfer matrix, asymmetry `A₀ ≠ D₀`, square-well calibration, unitarity, generic
  threshold subtraction, and rigorous benchmark bounds at `(V₁, V₂, a₁, a₂) = (5.5, 2.3, 0.75, 1.30)`.
