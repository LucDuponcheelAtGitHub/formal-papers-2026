# `arxiv-2610.07598`: Stability Threshold of the Poiseuille Flow in 2D Navier–Stokes Boussinesq Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
- **Author(s)**: Nangao Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.07598 (`arXiv:2610.07598`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory (`Papers.arxiv_2610_07598`) formalizes the compiled definitions, lemmas,
propositions, and theorems of Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D
Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`) across all three
vertical domains `D ∈ {ℝ, [0, ∞), [-1, 1]}` (`𝕋 × D`, `𝕋 = ℝ / 2πℤ`) under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external axioms, and
explicit non-vacuity witnesses confirming joint satisfiability of all solution and small-data
hypotheses.

Two mathematical inaccuracies present in `arXiv:2610.07598v1` (the zero-mode vorticity dissipation
definition in Section 2 affecting Propositions 2.1 and 2.3, and the finite-channel boundary trace
in Lemma 4.2, Eq. (4.213)) are documented in [Formalization Notes](#formalization-notes),
accompanied by machine-checked counterexamples to the literal source statements and complete proofs
of the corrected identities and main stability theorems.

## Main Results Formalized

| Paper Result | Lean Declaration(s) | Module |
| --- | --- | --- |
| Full system (1.1), (1.2), Poiseuille steady state | `IsFullNSBSolution`, `IsVorticityStreamNSBSolution`, `isFullNSBSolution_poiseuille`, `isVorticityStreamNSBSolution_poiseuille` | [`Defs.lean`](Papers/arxiv_2610_07598/Defs.lean) |
| Perturbation system (1.3), Section 2 functionals, norms (1.4)–(1.13) | `IsPoiseuilleNSBSolution`, `zeroOmegaEnergy`, `nonzeroOmegaEnergy`, `totalOmegaEnergy`, `channelOmegaEnergy`, `initialOmegaNorm`, `initialThetaNorm` | [`Functionals.lean`](Papers/arxiv_2610_07598/Functionals.lean) |
| Zero-mode system (Section 3) and nonzero-mode PDEs (Section 4) | `IsPoiseuilleNSBSolution.u01_eq`, `ω0_eq`, `θ0_eq`, `isSingleModeEvolution` | [`FourierModes.lean`](Papers/arxiv_2610_07598/FourierModes.lean) |
| Proposition 2.1 (unbounded zero-mode velocity, vorticity, temperature balances) | `prop2_1_u01`, `prop2_1_omega`, `prop2_1_theta` | [`ZeroMode.lean`](Papers/arxiv_2610_07598/ZeroMode.lean) |
| Proposition 2.3 (channel zero-mode velocity, vorticity Eq. (2.43), temperature balances) | `prop2_3_u01`, `prop2_3_omega`, `prop2_3_omega_literal`, `prop2_3_theta`, `prop2_3_theta_literal` | [`ZeroMode.lean`](Papers/arxiv_2610_07598/ZeroMode.lean) |
| Lemma 4.1 (single-mode temperature balances and linear estimate) | `modeThetaEnergy_eq_4_2`–`modeThetaEnergy_eq_4_5`, `modeThetaEnergy_linear_le`, `nonzeroThetaEnergy_linear_balance` | [`NonzeroThetaLinear.lean`](Papers/arxiv_2610_07598/NonzeroThetaLinear.lean) |
| Lemma 4.2 (single-mode vorticity balances including Eq. (4.213), elliptic & linear estimates) | `modeOmegaEnergy_eq_4_46`–`modeOmegaEnergy_eq_4_50`, `modeStream_4_59`, `modeOmegaEnergy_linear_le`, `nonzeroOmegaEnergy_linear_balance` | [`NonzeroOmegaLinear.lean`](Papers/arxiv_2610_07598/NonzeroOmegaLinear.lean) |
| Proposition 2.2 (nonzero-mode vorticity & temperature energy estimates) | `prop2_2_omega`, `prop2_2_theta` | [`MainTheorems.lean`](Papers/arxiv_2610_07598/MainTheorems.lean) |
| Proposition 2.4 (Proposition 2.2 on `[-1, 1]`) | `prop2_4_omega`, `prop2_4_theta` | [`MainTheorems.lean`](Papers/arxiv_2610_07598/MainTheorems.lean) |
| Section 2 bootstrap velocity bound & global closure | `yNorm_u01_sq_le`, `ySupNorm_u01_le`, `totalOmegaThetaEnergy_global_bound`, `channelOmegaThetaEnergy_global_bound` | [`BootstrapBounds.lean`](Papers/arxiv_2610_07598/BootstrapBounds.lean), [`Bootstrap.lean`](Papers/arxiv_2610_07598/Bootstrap.lean) |
| Theorem 1.1 ((1.4)–(1.7)) | `thm1_1`, `thm1_1_bound`, `thm1_1_nonvacuous` | [`MainTheorems.lean`](Papers/arxiv_2610_07598/MainTheorems.lean) |
| Theorem 1.2 ((1.8)–(1.13)) | `thm1_2`, `thm1_2_bound`, `thm1_2_nonvacuous` | [`MainTheorems.lean`](Papers/arxiv_2610_07598/MainTheorems.lean) |
| Joint non-vacuity & literal source counterexamples | `exists_nondegenerate_poiseuilleNSBSolution`, `exists_unbounded_counterexample_literal_zeroOmega`, `exists_channel_counterexample_literal_zeroOmega`, `exists_channel_counterexample_literal_modeCross` | [`CounterexamplesUnbounded.lean`](Papers/arxiv_2610_07598/CounterexamplesUnbounded.lean), [`Counterexamples.lean`](Papers/arxiv_2610_07598/Counterexamples.lean), [`ModeCounterexample.lean`](Papers/arxiv_2610_07598/ModeCounterexample.lean) |

## Module Inventory

Top-level entry point: [`../arxiv-2610.07598.lean`](Papers/arxiv_2610_07598/) re-exports `MainTheorems` and `ModeCounterexample`.

| Module | Summary |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2610_07598/Defs.lean) | Horizontal torus `Torus2Pi`, vertical domains `ℝ`, `[0, ∞)`, `[-1, 1]`, differential operators, (1.1)–(1.2), Poiseuille steady state, Fourier modes, `A₁ / A₂` frequency partition. |
| [`Functionals.lean`](Papers/arxiv_2610_07598/Functionals.lean) | Energy/dissipation functionals (Section 2), anisotropic Sobolev norms (1.4)–(1.13), and `IsPoiseuilleNSBSolution`. |
| [`FourierModes.lean`](Papers/arxiv_2610_07598/FourierModes.lean) | Horizontal Fourier calculus, differentiation under Haar integration, convolution identity for advection, and derivation of the zero-mode (Section 3) and nonzero-mode (Section 4) PDEs from (1.3). |
| [`FunctionalInequalities.lean`](Papers/arxiv_2610_07598/FunctionalInequalities.lean) | Vertical `L²(D)` and `L^∞(D)` inner-product algebra, endpoint-limit vanishing, and integration by parts. |
| [`SobolevBounds.lean`](Papers/arxiv_2610_07598/SobolevBounds.lean) | 1D Gagliardo–Nirenberg and `L^∞(D)` Sobolev inequalities on `ℝ`, `[0, ∞)`, and `[-1, 1]`. |
| [`TimeDiffAndPoincare.lean`](Papers/arxiv_2610_07598/TimeDiffAndPoincare.lean) | Dominated time differentiation of vertical `L²` inner products and sharp Poincaré inequality on `[-1, 1]`. |
| [`DiscreteHarmonic.lean`](Papers/arxiv_2610_07598/DiscreteHarmonic.lean) | `A₁ / A₂` frequency partition bounds, weighted `p`-series summability (`m > 1 / 2`), and discrete Young convolutions. |
| [`EllipticBounds.lean`](Papers/arxiv_2610_07598/EllipticBounds.lean) | Unweighted and `y`-weighted elliptic estimates for `(\partial_{yy} - k^2) φ_k = ω_k` and `L^∞` mode bounds. |
| [`ModeEnergyCoercivity.lean`](Papers/arxiv_2610_07598/ModeEnergyCoercivity.lean) | Hypocoercive coercivity and upper bounds for `modeOmegaEnergy`, `modeThetaEnergy`, and dissipation functionals. |
| [`ExpModeInfra.lean`](Papers/arxiv_2610_07598/ExpModeInfra.lean) | Exponentially weighted mode series sums, coercivity, and Section 4 differential-inequality bridges. |
| [`ModeEnergyBounds.lean`](Papers/arxiv_2610_07598/ModeEnergyBounds.lean) | Exponentially weighted `L²` energy and dissipation series bounds across `A₁` and `A₂`. |
| [`SobolevModeBounds.lean`](Papers/arxiv_2610_07598/SobolevModeBounds.lean) | Exponentially weighted `L^∞(D)` and `ℓ¹` streamfunction Fourier series bounds (Section 4). |
| [`ZeroModeFlux.lean`](Papers/arxiv_2610_07598/ZeroModeFlux.lean) | Zero-mode flux divergence, `L^∞–L²–L²` flux series estimates, and channel Poincaré bound (Section 3). |
| [`ZeroModeConvective.lean`](Papers/arxiv_2610_07598/ZeroModeConvective.lean) | Zero-mode convective bounds (Section 3) and domain-uniform scalar balance. |
| [`ZeroMode.lean`](Papers/arxiv_2610_07598/ZeroMode.lean) | Zero-mode energy estimates: Propositions 2.1 and 2.3 (including Eq. (2.43)). |
| [`NonzeroThetaLinear.lean`](Papers/arxiv_2610_07598/NonzeroThetaLinear.lean) | Lemma 4.1 single-mode temperature balances and linear nonzero-mode temperature balance. |
| [`NonzeroOmegaLinear.lean`](Papers/arxiv_2610_07598/NonzeroOmegaLinear.lean) | Lemma 4.2 single-mode vorticity balances (including Eq. (4.213) with channel trace), elliptic estimate, domain-split, and linear balance. |
| [`NonzeroThetaConvective.lean`](Papers/arxiv_2610_07598/NonzeroThetaConvective.lean) | Shared advective harmonic analysis and generic estimates `advect_term1_bound` (`I₁ / J₇`) and `I₂ / J₈` scaffolding. |
| [`NonzeroThetaAdvective.lean`](Papers/arxiv_2610_07598/NonzeroThetaAdvective.lean) | Generic second advective estimate `advect_term2_bound` (`I₂ / J₈`). |
| [`NonzeroThetaTerm3.lean`](Papers/arxiv_2610_07598/NonzeroThetaTerm3.lean) | Generic third advective estimate `advect_term3_bound` (`I₃ / J₉`). |
| [`NonzeroThetaTerm4.lean`](Papers/arxiv_2610_07598/NonzeroThetaTerm4.lean) | Generic fourth advective estimate `advect_term4_bound` (`I₄ / J₁₀`). |
| [`NonzeroTheta.lean`](Papers/arxiv_2610_07598/NonzeroTheta.lean) | Generic fifth advective estimate `advect_term5_bound` (`I₅ / J₁₁`) and full nonzero-mode temperature balance (Proposition 2.2). |
| [`NonzeroOmegaConvective.lean`](Papers/arxiv_2610_07598/NonzeroOmegaConvective.lean) | Nonzero-mode vorticity buoyancy bounds `J₁`–`J₆` and streamfunction advection bound `J₁₂`. |
| [`NonzeroOmega.lean`](Papers/arxiv_2610_07598/NonzeroOmega.lean) | Combination of `NonzeroOmegaLinear`, `J₁`–`J₁₂`, and generic advection bounds into the nonzero-mode vorticity balance (Proposition 2.2). |
| [`EnergyNorms.lean`](Papers/arxiv_2610_07598/EnergyNorms.lean) | Continuity of integrated energies, time-integration Cauchy–Schwarz, and decay/channel norm equivalences. |
| [`InitialEnergy.lean`](Papers/arxiv_2610_07598/InitialEnergy.lean) | `t = 0` bounds relating `total{Omega,Theta}Energy(0)` and `channelOmegaEnergy(0)` / `channelThetaEnergySharp(0)` to initial norms. |
| [`BootstrapBounds.lean`](Papers/arxiv_2610_07598/BootstrapBounds.lean) | Threshold diffusivity interpolation bounds, two-energy continuity bootstrap on `[0, ∞)`, and Section 2 velocity bound. |
| [`Bootstrap.lean`](Papers/arxiv_2610_07598/Bootstrap.lean) | Integrated bootstrap inequalities (Section 2) and global-in-time closure on unbounded and channel domains. |
| [`UnboundedHeatKernels.lean`](Papers/arxiv_2610_07598/UnboundedHeatKernels.lean) | Odd heat-kernel global solutions on `ℝ` and `[0, ∞)` with verified `TimeDiffL2Real` and `ZeroModeRegular` bounds. |
| [`CounterexamplesUnbounded.lean`](Papers/arxiv_2610_07598/CounterexamplesUnbounded.lean) | Global non-degenerate witnesses on all domains and counterexample to the literal Proposition 2.1 vorticity balance under the unscaled Section 2 dissipation. |
| [`Counterexamples.lean`](Papers/arxiv_2610_07598/Counterexamples.lean) | Explicit `sin(π y)` channel solutions and counterexample to literal Eq. (2.43) in Proposition 2.3 under the unscaled Section 2 dissipation. |
| [`ModeCounterexamplePoincare.lean`](Papers/arxiv_2610_07598/ModeCounterexamplePoincare.lean) | Dirichlet resolvent `(∂_{yy} - 1)⁻¹` and spectral Poincaré constant on `[-1, 1]` orthogonal to `\cos(π y / 2)`. |
| [`ModeCounterexample.lean`](Papers/arxiv_2610_07598/ModeCounterexample.lean) | Fixed-point global single-mode solution refuting boundary-free literal Lemma 4.2 Eq. (4.213) on `[-1, 1]`. |
| [`MainTheorems.lean`](Papers/arxiv_2610_07598/MainTheorems.lean) | Final statements and proofs of Propositions 2.2 & 2.4, Theorems 1.1 & 1.2, and joint non-vacuity witnesses. |

## Formalization Notes

This section records the mathematical issues found in the compiled LaTeX source of
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq
equations* (`arXiv:2610.07598v1`), together with machine-checked counterexamples and exact
repairs in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Summary

1. **Zero-mode vorticity dissipation `\mathcal{D}_{\omega,0}` (Section 2)**: Including the
   unscaled `\|\partial_y u_0^1\|_{L^2}^2` term in `\mathcal{D}_{\omega,0}` makes the zero-mode
   vorticity energy inequality in Proposition 2.1 (unbounded domains `D ∈ {ℝ, [0, ∞)}`) and
   Eq. (2.43) in Proposition 2.3 (finite channel `D = [-1, 1]`) false for explicit `x`-independent
   solutions as `ν → 0⁺`. Omitting that unscaled term from `\mathcal{D}_{\omega,0}` repairs both
   inequalities without affecting Theorem 1.1 or Theorem 1.2.
2. **Boundary trace in Lemma 4.2, Eq. (4.213) on `D = [-1, 1]`**: In the proof of Lemma 4.2
   Eq. (4.213), integrating the streamfunction term
   `-2 Re ⟨2iky ∂_y ω_k + ik ω_k, ik φ_k⟩` by parts on `[-1, 1]` omits the non-vanishing boundary
   trace `+ 2|k|^2 (|∂_y φ_k(1)|^2 + |∂_y φ_k(-1)|^2)` on the right-hand side (arising from
   `∂_y φ_k(±1) ≠ 0`). An explicit single-mode solution on `[-1, 1]` refutes literal Eq. (4.213),
   while rewriting `‖y ω_k‖^2 + 2‖∂_y φ_k‖^2 - (|∂_y φ_k(1)|^2 + |∂_y φ_k(-1)|^2)` as
   `‖y ω_k - ∂_y φ_k‖^2 + |k|^2 ‖φ_k‖^2` with `channel_coercivity_bound` preserves the downstream
   channel linear estimate, Proposition 2.4, and Theorem 1.2.

---

### Note 1: Unscaled `\|\partial_y u_0^1\|_{L^2}^2` Term in `\mathcal{D}_{\omega,0}` (Section 2)

- **Source location**: `arXiv:2610.07598v1`, Section 2, definition of `\mathcal{D}_{\omega,0}` and Propositions 2.1 and 2.3 (Eq. (2.43)).
- **Mathematical diagnosis**: In Section 2, the paper defines
  $$\mathcal{D}_{\omega,0} = \|\partial_y u_0^1\|_{L^2}^2 + \nu \|\partial_y \omega_0\|_{L^2}^2 + \nu \|y \partial_{yy} \omega_0\|_{L^2}^2 + \nu^{3/2} \|\partial_{yy} \omega_0\|_{L^2}^2,$$
  whereas the companion temperature dissipation `\mathcal{D}_{\theta,0}` contains no unscaled `L²`
  term and the Section 3 zero-mode vorticity energy estimate only produces dissipation terms with
  prefactors `ν` and `ν^{3/2}`. Because any `x`-independent perturbation (`ω_≠ = φ_≠ = θ_≠ = 0`)
  solves the nonlinear perturbation system (1.3) with vanishing convective right-hand side and zero
  nonlinear forcing in Proposition 2.1 and Proposition 2.3 Eq. (2.43), the left-hand side
  `d/dt \mathcal{E}_{\omega,0} + \frac{1}{2} \mathcal{D}_{\omega,0}` (or
  `d/dt (e^{2δ_0 κ t} \mathcal{E}_{\omega,0}) + \frac{1}{3} e^{2δ_0 κ t} \mathcal{D}_{\omega,0}`)
  must be `≤ 0`. Yet for the linear heat/Stokes profile,
  `d/dt \mathcal{E}_{\omega,0} = O(ν) ‖ω_0‖_{H^2}^2` while the literal term
  `‖∂_y u_0^1‖_{L^2}^2 = ‖ω_0‖_{L^2}^2` is of order `1` as `ν → 0⁺`, forcing strict positivity of
  the left-hand side at `t = 0`.
- **Lean counterexamples**:
  - Literal definition `zeroOmegaDissipationLiteral` in
    [`Functionals.lean`](Papers/arxiv_2610_07598/Functionals.lean).
  - Unbounded domains (`D ∈ {ℝ, [0, ∞)}`, refuting literal Proposition 2.1):
    [`exists_unbounded_counterexample_literal_zeroOmega`](Papers/arxiv_2610_07598/CounterexamplesUnbounded.lean) constructs
    global smooth odd heat-kernel solutions (`u_0^1, ω_0` decaying exponentially in `y^2 / (3 + 4ν t)`)
    satisfying (1.3) and arbitrarily small initial norms (1.4)–(1.5) for which the weighted
    derivative plus `\frac{1}{3} \mathcal{D}_{\omega,0}^{\mathrm{lit}}` exceeds any multiple of
    the nonlinear RHS at `t = 0`.
  - Finite channel (`D = [-1, 1]`, refuting literal Eq. (2.43) in Proposition 2.3):
    [`exists_channel_counterexample_literal_zeroOmega`](Papers/arxiv_2610_07598/Counterexamples.lean) exhibits the same
    strict violation using explicit exponentially decaying `sin(π y)` / `cos(π y)` eigenmodes
    satisfying (1.3) and (1.8)–(1.9).
- **Repair**: Define `zeroOmegaDissipation` without the unscaled `‖∂_y u_0^1‖_{L^2}^2` term
  (`ν ‖∂_y ω_0‖_{L^2}^2 + ν ‖y ∂_{yy} ω_0‖_{L^2}^2 + ν^{3/2} ‖∂_{yy} ω_0‖_{L^2}^2`), yielding the
  proved balances `prop2_1_omega`, `prop2_3_omega`, and `prop2_3_omega_literal` in
  [`ZeroMode.lean`](Papers/arxiv_2610_07598/ZeroMode.lean). The `‖∂_y u_0^1‖_{L^2}^2` dissipation instead belongs to the
  zero-mode velocity energy balance in Propositions 2.1 and 2.3 (proved in `prop2_1_u01` and
  `prop2_3_u01`) used in the Section 2 velocity bootstrap bound (`BootstrapBounds.lean`).

---

### Note 2: Missing Boundary Trace in Lemma 4.2, Eq. (4.213) on `D = [-1, 1]`

- **Source location**: `arXiv:2610.07598v1`, Section 4, Lemma 4.2, Eq. (4.213) (statement and streamfunction integration by parts on `D = [-1, 1]`).
- **Mathematical diagnosis**: Lemma 4.2 states Eq. (4.213) verbatim as
  $$\frac{d}{dt}\operatorname{Re}\langle i k y \omega_k, \partial_y\omega_k\rangle + 2|k|^2\|y\omega_k\|_{L^2}^2 + 4|k|^2\|\partial_y\phi_k\|_{L^2}^2 = -2\nu\operatorname{Re}\langle i k y\partial_y\omega_k, \Delta_k\omega_k\rangle - 2\operatorname{Re}\langle i k y\partial_y\omega_k, ik\theta_k - (u\cdot\nabla\omega)_k\rangle - \operatorname{Re}\langle ik\omega_k, ik\theta_k - (u\cdot\nabla\omega)_k\rangle.$$
  In its proof, substituting `ω_k = Δ_k φ_k = (∂_{yy} - k^2) φ_k` into the streamfunction
  contribution `-2 Re ⟨2iky ∂_y ω_k + ik ω_k, ik φ_k⟩` is claimed to equal `-4|k|^2 ‖∂_y φ_k‖_{L^2}^2`
  via
  $$-2|k|^2\operatorname{Re}\langle \partial_y\Delta_k\phi_k, y\phi_k\rangle + 2|k|^2\operatorname{Re}\langle y\Delta_k\phi_k, \partial_y\phi_k\rangle = 2|k|^2\operatorname{Re}\langle y\Delta_k\phi_k, \partial_y\phi_k\rangle - 2|k|^2\operatorname{Re}\langle \Delta_k(y\phi_k), \partial_y\phi_k\rangle = -4|k|^2\|\partial_y\phi_k\|_{L^2}^2.$$
  On the finite channel `D = [-1, 1]`, however, homogeneous Dirichlet conditions
  `ω_k(±1) = φ_k(±1) = 0` do not imply `∂_y φ_k(±1) = 0`. Integrating
  `Re ⟨∂_y φ_k, y ∂_{yy} φ_k⟩` by parts on `[-1, 1]` leaves the boundary trace
  `+ \frac{1}{2} (|∂_y φ_k(1)|^2 + |∂_y φ_k(-1)|^2)` (and `Re ⟨∂_y φ_k, y (-k^2 φ_k)⟩` cancels the
  `-2|k|^2 Re ⟨ω_k, φ_k⟩` term since `φ_k(±1) = 0`), giving the exact streamfunction contribution
  $$-2\operatorname{Re}\langle 2iky\partial_y\omega_k + ik\omega_k, ik\phi_k\rangle = -4|k|^2\|\partial_y\phi_k\|_{L^2}^2 + 2|k|^2\bigl(|\partial_y\phi_k(1)|^2 + |\partial_y\phi_k(-1)|^2\bigr).$$
  This adds `+ 2|k|^2 (|∂_y φ_k(1)|^2 + |∂_y φ_k(-1)|^2)` to the right-hand side of Eq. (4.213)
  (`NonzeroOmegaLinear.lean`, `modeOmegaEnergy_eq_4_48`). On `ℝ` and `[0, ∞)` the boundary trace
  vanishes (at `y = 0` the weight `y` annihilates the endpoint contribution).
- **Lean counterexample**:
  - [`exists_channel_counterexample_literal_modeCross`](Papers/arxiv_2610_07598/ModeCounterexample.lean) constructs an
    explicit global classical single-mode solution `(ω₁, φ₁)` of
    `IsSingleModeEvolution .channel 1 1 1 ω₁ φ₁ 0 0 0` (`k = 1`, `ν = μ = 1`, exponentially
    evolving eigenmode `ω₁(t, y) = e^{λ_* t} ω_*(y)` obtained by Banach contraction around
    `\cos(π y / 2)` in `ModeCounterexamplePoincare.lean` and `ModeCounterexample.lean`), proves
    `0 < VerticalDomain.channel.channelBdrySq (dyFun (φ₁ 0))`, and proves that the literal
    boundary-free equality Eq. (4.213) is strictly false at `t = 0`.
- **Repair**: Formalize Eq. (4.213) with the exact domain-dependent RHS trace
  `+ 2 * |(k : ℝ)| ^ 2 * D.channelBdrySq (dyFun (φk t))` (`modeOmegaEnergy_eq_4_48` in
  [`NonzeroOmegaLinear.lean`](Papers/arxiv_2610_07598/NonzeroOmegaLinear.lean), where `D.channelBdrySq` vanishes
  definitionally for `D ∈ {.wholeLine, .halfLine}` and equals `‖g 1‖^2 + ‖g (-1)‖^2` for
  `D = .channel`). In the proof of the channel linear energy inequality
  (`modeOmegaEnergy_linear_le` in [`NonzeroOmegaLinear.lean`](Papers/arxiv_2610_07598/NonzeroOmegaLinear.lean)), the
  boundary trace enters the exact identity
  `‖y ω_k‖^2 + 2‖∂_y φ_k‖^2 - (|∂_y φ_k(1)|^2 + |∂_y φ_k(-1)|^2) = ‖y ω_k - ∂_y φ_k‖^2 + |k|^2 ‖φ_k‖^2`,
  which together with `channel_coercivity_bound` yields the full linear energy estimate without any
  loss, leaving Proposition 2.4 and Theorem 1.2 unaffected.
