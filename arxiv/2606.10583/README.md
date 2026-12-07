# NOVA: Symbolic Regression Discovery of Interpretable Car-Following and Lane-Change Models with Driver Heterogeneity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, car-following and lane-change models, and
linearized platoon stability theory from *NOVA: Symbolic Regression Discovery of Interpretable
Car-Following and Lane-Change Models with Driver Heterogeneity* (`arXiv:2606.10583v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
`main.tex` (`arXiv:2606.10583v1`).

### 1. Omitted ego-velocity partial derivative in the linearization of Proposition 1 (`Section 4.10`, lines 1236–1269)

- **Compiled location**: `main.tex` (`arXiv:2606.10583v1`),
  Section 4.10, Proposition 1 (lines 1236–1241) and its proof sketch
  (lines 1243–1269), together with Eq. (`\label{eq:rank4}`, line 463).
- **Note**:
  In Eq., the Rank-4 car-following law is defined by
  $$a = \beta_0 + \beta_1 \tanh(\Delta v) + \beta_2 \, \mathrm{THW}, \qquad \mathrm{THW} = \frac{\mathrm{gap}}{v}.$$
  When linearizing around the equilibrium $(\Delta v, v, \mathrm{gap}) = (0, v^*, v^* \mathrm{THW}^*)$
  with $\mathrm{THW}^* = -\beta_0 / \beta_2$, the proof sketch writes
  $\delta a_n = c_1 \delta(\Delta v_n) + c_2 \delta(\mathrm{gap}_n)$ with $c_1 = \beta_1$ and
  $c_2 = \beta_2 / v^*$ (Eq.), differentiating $\mathrm{THW} = \mathrm{gap}/v$
  with respect to $\mathrm{gap}$ while omitting the partial derivative with respect to ego velocity $v$:
  $$\left.\frac{\partial (\mathrm{gap}/v)}{\partial v}\right|_{(v^*, g^*)} = -\frac{g^*}{(v^*)^2} = -\frac{\mathrm{THW}^*}{v^*}.$$
  Including this derivative adds an ego-velocity damping term $-d \, \delta v_n$ with
  $d = c_2 \mathrm{THW}^* = -\beta_0 / v^*$ to the linearized dynamics:
  $$\delta \dot{g}_n = \delta v_{n-1} - \delta v_n, \qquad \delta \dot{v}_n = c_1(\delta v_{n-1} - \delta v_n) + c_2 \, \delta g_n - d \, \delta v_n.$$
  While local asymptotic stability still holds (the characteristic polynomial becomes
  $\lambda^2 + (c_1 + d)\lambda + c_2 = 0$ with $c_1 + d > 0$ and $c_2 > 0$), the exact
  Newell–Bando transfer function becomes
  $$H_{\mathrm{exact}}(s) = \frac{c_1 s + c_2}{s^2 + (c_1 + d)s + c_2},$$
  which satisfies $|H_{\mathrm{exact}}(i\omega)| \le 1$ if and only if
  $\omega^2 + d(2 c_1 + d) \ge 2 c_2$.
- **Compiling counterexample**:
  In `Papers/arxiv_2606_10583/Errata.lean` (`erratum_exact_linearization_unconditionally_string_stable`),
  at the paper's exact fitted parameters $(\beta_0, \beta_1, \beta_2, v^*) = (-0.468, 1.266, 0.194, 15)$,
  we obtain $d = 0.0312 > 0$ and
  $$d(2 c_1 + d) = 0.0312 \times (2 \times 1.266 + 0.0312) = 0.07997184 > 2 c_2 = \frac{0.388}{15} \approx 0.0258667.$$
  Hence $\|H_{\mathrm{exact}}(i\omega)\| \le 1$ holds for **every** real frequency $\omega \in \mathbb{R}$
  and **every** perturbation period $T > 0$ — in particular at the phantom-jam period $T = 90\text{ s} > 39\text{ s}$,
  where $\|H_{\mathrm{exact}}(i \cdot 2\pi / 90)\| \le 1$ rather than $> 1$.
- **Formalization resolution**:
  - `Papers/arxiv_2606_10583/Stability.lean` (`proposition_1_rank4_stability` and
    `nova_cutoff_and_phantom_jam_bounds`) formalizes Proposition 1 completely under the paper's
    two-gain linearization $\delta a_n = c_1 \delta(\Delta v_n) + c_2 \delta(\mathrm{gap}_n)$
    (Eqs.–).
  - `Papers/arxiv_2606_10583/Errata.lean` (`norm_exactLinearizedTransfer_le_one_iff` and
    `erratum_exact_linearization_unconditionally_string_stable`) proves the sharp stability
    criterion and unconditional string stability for the exact Fréchet linearization of Eq..

## Source & Attribution

- **Title**: *NOVA: Symbolic Regression Discovery of Interpretable Car-Following and Lane-Change Models with Driver Heterogeneity*
- **Author(s)**: Ishak Abassi, Nassim Ali Bouazzouni, Farah Ibelaiden, Nadir Farhi
- **Copyright**: Copyright © 2026 Ishak Abassi, Nassim Ali Bouazzouni, Farah Ibelaiden, Nadir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10583 (`arXiv:2606.10583v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, model equations, and analytical propositions in
  `main.tex` (`arXiv:2606.10583v1`): kinematic state definitions,
  NOVA Rank-4 car-following law, speed-regime partition and continuous
  aggressiveness index $\kappa_i$, 3-pass TTC residual cascade,
  aggressive-driver law, platoon stability ratio $\Lambda$ and IDM analytical
  string-stability condition, three-class multinomial logit lane-change model and log-odds
  identifiability, Proposition 1 (equilibrium headway, Routh–Hurwitz local asymptotic stability,
  Newell–Bando transfer function, and frequency/period string-stability cutoff), and the exact
  Fréchet linearization correction in `Errata.lean`. Empirical NGSIM dataset regressions and
  numerical simulation tables are outside the scope of deductive proof.

## Module Map

- [`Papers/arxiv_2606_10583.lean`](Papers/arxiv_2606_10583/): Root umbrella importing all modules below.
- [`Papers/arxiv_2606_10583/Models.lean`](Papers/arxiv_2606_10583/Models.lean): Traffic kinematics (`relativeVelocity`,
  `timeHeadway`, `timeToCollision`, `opticalLoomingRate`, `IsActiveHighwayState`), car-following
  laws (`rank4Accel`, `novaRank4Accel`, `regimeKappaAccel`, `threePassAccel`, `aggressiveLawAccel`),
  speed regimes (`SpeedRegime`), driver aggressiveness index (`aggressivenessIndex`), platoon
  stability ratio (`platoonStabilityRatio`), IDM string-stability criterion (`IsIdmStringStable`),
  and multinomial logit lane-change model (`LaneAction`, `laneChangeProb`, `leftLaneUtility`,
  `rightLaneUtility`).
- [`Papers/arxiv_2606_10583/Stability.lean`](Papers/arxiv_2606_10583/Stability.lean): Equilibrium time headway
  (`equilibriumTHW`), exact partial derivatives (`hasDerivAt_rank4Accel_*`), local asymptotic
  stability (`rank4_locally_asymptotically_stable`), Newell–Bando transfer function
  (`newellBandoTransfer`), frequency/period string-stability characterization
  (`norm_newellBandoTransfer_le_one_iff`, `one_lt_norm_newellBandoTransfer_period`), numerical
  bounds (`nova_cutoff_and_phantom_jam_bounds`), and Proposition 1 (`proposition_1_rank4_stability`).
- [`Papers/arxiv_2606_10583/Errata.lean`](Papers/arxiv_2606_10583/Errata.lean): Exact linearization including the
  ego-velocity headway derivative (`velocityHeadwayDamping`, `exactLinearizedTransfer`), sharp
  string-stability criterion (`norm_exactLinearizedTransfer_le_one_iff`), and counterexample at
  the fitted parameters (`erratum_exact_linearization_unconditionally_string_stable`).
- `## Formalization Notes`: Mathematical analysis of the omitted
  $\partial(\mathrm{gap}/v)/\partial v$ term in the proof sketch of Proposition 1.
