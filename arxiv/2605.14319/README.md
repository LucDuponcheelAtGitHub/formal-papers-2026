# Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the Transport Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wilten Nicola and Sue Ann Campbell, *Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the Transport Equation* (`arXiv:2605.14319v1`).

## Formalization Notes

All citations below refer to the compiled source `main.tex` (`arXiv:2605.14319v1`). Counterexamples under the paper's standing assumptions are formalized in `Papers/arxiv_2605_14319/ErrataExamples.lean`.

### 1. LIF Oscillation Rate Sign in Threshold Logarithm (`main.tex:292`)

- **Source statement**: For the leaky integrate-and-fire neuron $F(v) = -v$ in the excitation-driven regime $v_{\text{reset}} < v_{\text{thr}} < I$, the closed-form oscillation frequency is written as
  $$\Omega(I) = \left(\log(-v_{\text{reset}} + I) - \log(v_{\text{thr}} + I)\right)^{-1}.$$
- **Note**: Integrating $(F(v') + I)^{-1} = (-v' + I)^{-1}$ from $v_{\text{reset}}$ to $v_{\text{thr}}$ yields $[-\log(-v' + I)]_{v_{\text{reset}}}^{v_{\text{thr}}} = \log(-v_{\text{reset}} + I) - \log(-v_{\text{thr}} + I)$. The second term in `main.tex:292` omits the minus sign on $v_{\text{thr}}$.
- **Counterexample (`paperLifOscillationRate_counterexample`)**: At the paper's simulation parameters $(v_{\text{reset}}, v_{\text{thr}}, I) = (-60, -40, -35)$, the excitation-driven hypothesis $-v + I > 0$ holds on $[-60, -40]$, and the true frequency is $\Omega_{\text{LIF}}(-35) = (\log 25 - \log 5)^{-1} = (\log 5)^{-1} > 0$, whereas `main.tex:292` evaluates $\log(v_{\text{thr}} + I) = \log(-75)$ outside $(0, \infty)$ (and gives $(\log 25 - \log 75)^{-1} < 0$ under real logarithm extension).
- **Resolution**: `lifOscillationRate` (`Papers/arxiv_2605_14319/NeuronModels.lean`) uses $(\log(-v_{\text{reset}} + I) - \log(-v_{\text{thr}} + I))^{-1}$, which is proved equal to `oscillationRate lifDrift` in `oscillationRate_lif`.

### 2. LIF Inverse Phase Map Exponent Sign (`main.tex:284`, `main.tex:291`)

- **Source statement**: The LIF inverse probability integral transform and boundary characteristic are written as
  $$g^{-1}(u) = I - \exp\left(\frac{u}{\Omega(I)}\right)(-v_{\text{reset}} + I), \qquad \tilde{v}(t) = I - \exp\left(\frac{\mathrm{mod}(-\Omega(I)t, 1)}{\Omega(I)}\right)(-v_{\text{reset}} + I).$$
- **Note**: Inverting $g(v) = \Omega(I)(\log(-v_{\text{reset}} + I) - \log(-v + I)) = u$ gives $\log(-v + I) = \log(-v_{\text{reset}} + I) - u / \Omega(I)$, which requires a negative sign in the exponent: $g^{-1}(u) = I - \exp(-u / \Omega(I))(-v_{\text{reset}} + I)$.
- **Counterexample (`paperLifInvPhaseTransform_counterexample`)**: At $(v_{\text{reset}}, v_{\text{thr}}, I) = (-60, -40, -35)$ and $u = 1/2$, $\exp((1/2)/\Omega_{\text{LIF}}(-35)) > 1$, so the expression in `main.tex:284` satisfies $g_{\text{paper}}^{-1}(1/2) < -60 = v_{\text{reset}}$ and lies outside $[v_{\text{reset}}, v_{\text{thr}}]$.
- **Resolution**: `lifInvPhaseTransform` and `lifBoundaryCharacteristic` (`Papers/arxiv_2605_14319/NeuronModels.lean`) use $\exp(-u / \Omega_{\text{LIF}}(I))$ and are proved to invert `lifPhaseTransform` and match `invPhaseTransform lifDrift` on $[0, 1]$ (`invPhaseTransform_lif`).

### 3. QIF Oscillation Rate Reciprocal (`main.tex:299`)

- **Source statement**: For the quadratic integrate-and-fire neuron $F(v) = v^2$ with $I > 0$, the oscillation frequency is written as
  $$\Omega(I) = \frac{\arctan(v_{\text{thr}} / \sqrt{I}) - \arctan(v_{\text{reset}} / \sqrt{I})}{\sqrt{I}}.$$
- **Note**: The right-hand side is the oscillation period $\int_{v_{\text{reset}}}^{v_{\text{thr}}} (v'^2 + I)^{-1}\,dv' = \Omega(I)^{-1}$ rather than its reciprocal $\Omega(I) = \sqrt{I} / (\arctan(v_{\text{thr}} / \sqrt{I}) - \arctan(v_{\text{reset}} / \sqrt{I}))$ (consistent with `main.tex:280`, where $g(v_{\text{thr}}) = 1$).
- **Counterexample (`paperQifOscillationRate_counterexample`)**: At $(v_{\text{reset}}, v_{\text{thr}}, I) = (-1, 1, 1)$, the true frequency is $\Omega_{\text{QIF}}(1) = 2 / \pi$, whereas `main.tex:299` evaluates to $\pi / 2 \neq 2 / \pi$.
- **Resolution**: `qifOscillationRate` (`Papers/arxiv_2605_14319/NeuronModels.lean`) uses the reciprocal expression and is proved equal to `oscillationRate qifDrift` in `oscillationRate_qif`.

### 4. QIF Boundary Characteristic Sign (`main.tex:298`)

- **Source statement**: The QIF boundary characteristic is written as
  $$\tilde{v}(t) = \sqrt{I}\tan\left(\frac{-\mathrm{mod}(-\Omega(I)t, 1)\sqrt{I}}{\Omega(I)} + \arctan\left(\frac{v_{\text{reset}}}{\sqrt{I}}\right)\right).$$
- **Note**: Substituting $u = \mathrm{mod}(-\Omega(I)t, 1)$ into `main.tex:285`, $g^{-1}(u) = \sqrt{I}\tan(u\sqrt{I}/\Omega(I) + \arctan(v_{\text{reset}}/\sqrt{I}))$, carries a positive sign on $\mathrm{mod}(-\Omega(I)t, 1)$; the leading minus sign inside $\tan(\cdot)$ in `main.tex:298` is extraneous.
- **Counterexample (`paperQifBoundaryCharacteristic_counterexample`)**: At $(v_{\text{reset}}, v_{\text{thr}}, I) = (-1, 1, 1)$ and $t = \pi / 8$, $\mathrm{mod}(-\Omega_{\text{QIF}}(1)t, 1) = 3/4$, so `main.tex:298` evaluates to $\tan(-5\pi / 8) = \tan(3\pi / 8) > 1 \notin [-1, 1]$, whereas the true boundary characteristic equals $\tan(\pi / 8) \in (0, 1)$.
- **Resolution**: `qifBoundaryCharacteristic` (`Papers/arxiv_2605_14319/NeuronModels.lean`) omits the extraneous minus sign and is proved equal to `invPhaseTransform qifDrift` composed with `modOne (-oscillationRate qifDrift * t)` (`qifBoundaryCharacteristic_eq`).

### 5. Inverse Characteristic Time Map Sign (`main.tex:321`, `main.tex:431`)

- **Source statement**: In the constant-current flux operator inversion $R^{-1}(z)(\tilde{v}) = z(t^{-1}(\tilde{v})) / (F(\tilde{v}) + I)$, the inverse characteristic time map is written as
  $$t^{-1}(\tilde{v}) = \frac{g(\tilde{v}) - 1}{\Omega(I)}.$$
- **Note**: For $t \in (0, \Omega(I)^{-1})$, $\mathrm{mod}(-\Omega(I)t, 1) = 1 - \Omega(I)t$, so solving $g(\tilde{v}) = 1 - \Omega(I)t$ for $t$ yields $t^{-1}(\tilde{v}) = (1 - g(\tilde{v})) / \Omega(I) \in (0, \Omega(I)^{-1})$. Because $g(\tilde{v}) \in (0, 1)$, the formula $(g(\tilde{v}) - 1) / \Omega(I)$ takes values in $(-\Omega(I)^{-1}, 0)$ rather than $(0, \Omega(I)^{-1})$.
- **Counterexample (`paperInvTimeMap_neg_counterexample`, `paperInvFluxOperator_right_inv_counterexample`)**: At $(v_{\text{reset}}, v_{\text{thr}}, I) = (-60, -40, -35)$ and $v = -50$, $(g(-50) - 1) / \Omega(-35) < 0$; consequently, for a target firing rate $z(s) = \mathbf{1}_{(0, \infty)}(s)$ supported on $(0, \Omega(I)^{-1})$, $R(R_{\text{paper}}^{-1}(z))(t) = 0 \neq 1 = z(t)$ for every $t \in (0, \Omega(I)^{-1})$.
- **Resolution**: `invTimeMap` and `invFluxOperator` (`Papers/arxiv_2605_14319/FluxInversion.lean`) use $(1 - g(v)) / \Omega(I)$ and are proved to satisfy $R(R^{-1}(z))(t) = z(t)$ on $(0, \Omega(I)^{-1})$ (`fluxOperator_invFluxOperator`) and $R^{-1}(R(\rho_0))(v) = \rho_0(v)$ on $(v_{\text{reset}}, v_{\text{thr}})$ (`invFluxOperator_fluxOperator`).

## Source & Attribution

- **Title**: *Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the Transport Equation*
- **Author(s)**: Wilten Nicola, Sue Ann Campbell
- **Copyright**: Copyright © 2026 Wilten Nicola, Sue Ann Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14319 (`arXiv:2605.14319v1`); arXiv q-bio.NC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs in `Papers/arxiv_2605_14319/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Formalized analytical content**: Every analytical definition, equation, derivation, operator inversion identity, coupled mean-field system, and closed-form leaky integrate-and-fire (LIF) and quadratic integrate-and-fire (QIF) specialization in `main.tex` (`arXiv:2605.14319v1`) is formalized.
- **Discrepancy repairs**: Five sign and reciprocal discrepancies in the source preprint's closed-form LIF, QIF, and inverse-flux formulas are amended in the main definitions and disproved on genuine parameter instances in `Papers/arxiv_2605_14319/ErrataExamples.lean` (see `## Formalization Notes`).
- **Numerical simulations**: Finite-network Monte Carlo simulations, histogram discretizations, and numerical ODE plots (Figures 1–5 and Materials and Methods simulation protocols) are empirical numerical illustrations rather than mathematical theorems and are not part of the formalization.

## Module Map

- `Papers/arxiv_2605_14319.lean`: Root export module importing all submodules.
- `Papers/arxiv_2605_14319/Basic.lean`: Excitation-driven regime (`IsExcitationDriven`), instantaneous single-neuron oscillation frequency `Ω(I)`, asynchronous stationary voltage density `ρ^v_{AS}(v)`, probability integral transform `g(v)`, inverse phase transform `g⁻¹(u)`, and unit-interval wraparound `mod(x, 1) = x - ⌊x⌋`, including continuity, strict monotonicity, bijection onto `[0, 1]`, and derivative formulas.
- `Papers/arxiv_2605_14319/TransportPDE.lean`: Phase-velocity chain rule `du/dt = Ω(Ī(t)) + (∂g/∂Ī)(dĪ/dt)`, weak-coupling (`w = O(ε)`) and slow-synapse (`1/τ_s = O(ε)`) timescale bounds, phase-domain advection PDE `∂_t ρ^u = -Ω(t) ∂_u ρ^u` with periodic boundary conditions and mass conservation, pullback voltage density `ρ^v(v, t)`, voltage flux `J^v(v, t)`, firing rate `ν(t)`, constant-input continuity PDE `∂_t ρ^v = -∂_v J^v`, and total probability mass conservation on `[vReset, vThr]`.
- `Papers/arxiv_2605_14319/NeuronModels.lean`: Exact closed-form oscillation rates, phase transforms, inverse phase transforms, boundary characteristics, and firing rates for LIF (`F(v) = -v`) and QIF (`F(v) = v^2`) neurons under constant input current, proved equal to the general integral and inverse-function definitions.
- `Papers/arxiv_2605_14319/FluxInversion.lean`: Constant-current boundary flux operator `R`, repaired inverse characteristic time map `t⁻¹(v) = (1 - g(v)) / Ω(I)`, inverse flux operator `R⁻¹`, periodicity, open-interval bijection between `(0, Ω(I)⁻¹)` and `(vReset, vThr)`, mutual inversion `R(R⁻¹(z)) = z` and `R⁻¹(R(ρ₀)) = ρ₀`, linearity, nonnegativity, and total integral preservation.
- `Papers/arxiv_2605_14319/CoupledSystems.lean`: Single-coupled and two-coupled excitatory/inhibitory (`E`/`I`) transport mean-field systems, asynchronous mean-field ODE reductions, asynchronous equilibrium consistency, total probability mass conservation, boundary flux matching, and LIF specializations.
- `Papers/arxiv_2605_14319/ErrataExamples.lean`: Compiling counterexamples under the paper's standing assumptions for the five closed-form formula discrepancies in `arXiv:2605.14319v1`.
