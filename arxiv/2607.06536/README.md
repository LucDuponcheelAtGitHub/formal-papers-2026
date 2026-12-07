# Formalization of *The Right Space for Dynamics: Numerics with Diffeomorphism Equivariance*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Wolf-Juergen Beyn, Michail E. Kavousanakis, and Yannis G. Kevrekidis,
*The Right Space for Dynamics: Numerics with Diffeomorphism Equivariance*
(`arXiv:2607.06536v1`, `math.DS`, 2026-07-07) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five mathematical discrepancies observed in the compiled source
`diffeoequivariance_new.tex` (`arXiv:2607.06536v1`), comprising
one typographical discrepancy in a summary display (Item 1, reconciled against Eq. (3.12))
and four analytical/sign discrepancies accompanied by machine-checked counterexamples and repaired
statements under `Papers.arxiv_2607_06536` (Items 2–5).

### 1. Missing tangent vector argument in the Section 3.2 summary display for $\psi_4$

In the unnumbered four-line summary display at the end of Section 3.2
(`diffeoequivariance_new.tex:963`), the fourth phase condition $\psi_4(v, \mu, g) = 0$ is printed
with $\partial_x v(x)$ in place of the directional derivative $\partial_x v(x)\,X$ that appears
in the derived variational equation (3.12) (`diffeoequivariance_new.tex:941-949`):
$$\psi_4(v, \mu, g)(x, X) = \big(\partial_x v(x)\,X,\; \Delta_M\big(v + \Delta t\,(F(v) + \partial_x v\,\mu)\big)(x)\big)_{\mathbb{R}^d}.$$
Without the tangent vector argument $X \in T_x M$, $\partial_x v(x)$ is a linear map on $T_x M$
rather than a vector in $\mathbb{R}^d$ compatible with the $\mathbb{R}^d$ inner product for
$\dim M > 1$.

- **Formalized definition**: `semiDiscreteEnergyPhaseFunc` in [`Defs.lean`](Papers/arxiv_2607_06536/Defs.lean) implements
  Eq. (3.12) faithfully with explicit tangent vector argument $X \in T_x M$, and
  `semiDiscreteEnergyPhaseFunctional_stationary_iff` and
  `semiDiscreteEnergyPhaseFunctional_le_of_eq_zero` in [`EnergyPhase.lean`](Papers/arxiv_2607_06536/EnergyPhase.lean)
  verify its variational equivalence and global minimality (no counterexample is needed for this
  typographical omission of $X$).

### 2. Omitted first-order drift term in the elliptic equation (3.11) (Section 3.2)

For the hidden index-2 energy phase condition (3.10) (`diffeoequivariance_new.tex:916-922`),
Section 3.2 writes Eq. (3.11) (`diffeoequivariance_new.tex:927-930`) as
$[\partial_x v^\top \partial_x v]\,\Delta_M \mu = a\,\mu + b$ with no first-order spatial
derivatives of $\mu$ (in contrast to Eq. (3.12)).
On $M = \mathbb{R}$, expanding Eq. (3.10) yields an additional first-order drift
term $3\langle \partial_x v, \partial_x^2 v\rangle\,\partial_x \mu$; when Eq. (3.9)
(`diffeoequivariance_new.tex:912-914`) holds at $x$, $\langle \partial_x v(x), \partial_x^2 v(x)\rangle = 0$
directly makes this drift vanish (and when Eq. (3.9) holds identically in $x$, differentiating it
also eliminates the $\langle \partial_x v, \partial_x^3 v\rangle + \|\partial_x^2 v\|^2$ term),
whereas when Eq. (3.9) fails, Eq. (3.10) depends genuinely on the first derivative of $\mu$.
Likewise on $M = S^1$ with an elliptic curve where Eq. (3.9) is nonzero, changing $\mu$ by a
smooth vector field satisfying $\mu_2(p_0) = 0$ and $(\Delta_{S^1}\varphi)(p_0) = 0$ changes the
value of `energyPhaseHiddenFunc` at $p_0$.

- **Counterexamples**:
  - `exists_energyPhaseConstraint_ellipseOnCircle_ne_zero` in [`EnergyPhase.lean`](Papers/arxiv_2607_06536/EnergyPhase.lean):
    constructs the smooth regular immersion `ellipseOnCircle` ($p \mapsto (p_1, 2p_2)$) on $S^1$
    where Eq. (3.9) (`energyPhaseConstraint`) does not vanish.
  - `exists_smooth_vectorField_energyPhaseHiddenFunc_drift_ne` in [`EnergyPhase.lean`](Papers/arxiv_2607_06536/EnergyPhase.lean):
    constructs $p_0 \in S^1$, smooth $\varphi$, and $\mu_2 = \varphi\,\mathrm{circleUnitTangent}$
    with $\varphi(p_0) = 0$, $\mu_2(p_0) = 0$, and $(\Delta_{S^1}\varphi)(p_0) = 0$ where
    `energyPhaseHiddenFunc` at $p_0$ differs strictly from its value at $\mu = 0$.
- **Exact identity and conditional repair**: `energyPhaseHiddenFunc_real_eq` and
  `energyPhaseHiddenFunc_real_eq_zero_iff_of_constraint` in [`EnergyPhase.lean`](Papers/arxiv_2607_06536/EnergyPhase.lean).

### 3. Omitted factor $\mu_i^n$ in the Lax–Wendroff discretization (4.4) (Section 4.2)

Equation (4.4) (`diffeoequivariance_new.tex:1070-1079`) prints the first-order bracket as
$\Delta t\,(\partial_{\Delta x} v_i^n + f(v_i^n))$, omitting the wave speed factor $\mu_i^n$
multiplying $\partial_{\Delta x} v_i^n$. As a result, setting $\mu^n = \mu^{n+1} \equiv 0$ leaves
an extraneous drift $\Delta t\,\partial_{\Delta x} v_i^n$ instead of collapsing to the
second-order Taylor method for $\dot{u} = f(u)$.

- **Counterexample**: `laxWendroffStepLiteral_ne_taylorOrder2Step` in [`ClosedCurves.lean`](Papers/arxiv_2607_06536/ClosedCurves.lean)
  proves that for every vector field $f$ and Jacobian $Df$, the literal formula
  `laxWendroffStepLiteral` differs from `taylorOrder2Step` on the $4$-node regular circle grid
  when $\mu^n = \mu^{n+1} = 0$.
- **Amended formula and second-order consistency**: `laxWendroffStep`,
  `laxWendroffStep_zero_mu`, `second_time_deriv_freezing_1d`, and `laxWendroff_imex_decomp` in
  [`ClosedCurves.lean`](Papers/arxiv_2607_06536/ClosedCurves.lean).

### 4. Swapped state coordinates in the cubic oscillator energy invariant (Section 5.3)

For the planar Hamiltonian cubic oscillator system in Section 5.3
(`diffeoequivariance_new.tex:1498-1501`),
$$\dot{u}_1 = u_2, \qquad \dot{u}_2 = -4u_1^3 + 2u_1,$$
the unnumbered energy display in Section 5.3 (`diffeoequivariance_new.tex:1503-1505`) swaps $u_1$
and $u_2$ in the invariant, writing $E(u_1, u_2) = \frac{1}{2} u_1^2 + V(u_2)$ with
$V(s) = s^2(s^2 - 1)$ instead of $\frac{1}{2} u_2^2 + V(u_1)$.

- **Counterexample**: `exists_cubicOscillator_not_conserving_printed_energy` in
  [`ClosedCurves.lean`](Papers/arxiv_2607_06536/ClosedCurves.lean) shows that the local ODE trajectory through $(1, 1)$
  satisfies $\frac{d}{dt}(\text{printed energy})(0) = -3 \neq 0$, so `cubicEnergyPrinted` is not
  conserved.
- **Amended invariant**: `cubicEnergy`, `hasDerivAt_cubicEnergy_eq_zero`, and
  `cubicEnergy_eq_initial` in [`ClosedCurves.lean`](Papers/arxiv_2607_06536/ClosedCurves.lean).

### 5. Orientation sign in diffeomorphism transformation of the vortex filament equation (Section 6)

Section 6 (`diffeoequivariance_new.tex:1670-1677`) introduces the unnumbered vortex filament
right-hand side $F(u) = |u_x|^{-3}\,(u_x \times u_{xx})$ for regular closed space curves
$u : S^1 \to \mathbb{R}^3$ and states full $\mathrm{Diff}(S^1)$-equivariance
(`F(u ∘ γ⁻¹) = F(u) ∘ γ⁻¹`). However, under reparameterization $u \circ \gamma$, the numerator
$(u \circ \gamma)_x \times (u \circ \gamma)_{xx} = (\gamma_x)^3\,(u_x \times u_{xx}) \circ \gamma$
carries the signed cube $(\gamma_x)^3$, while the denominator $|(u \circ \gamma)_x|^3 = |\gamma_x|^3\,|u_x \circ \gamma|^3$
carries $|\gamma_x|^3$. Thus $F$ transforms by $\mathrm{sgn}(\gamma_x)$: it is equivariant with
respect to orientation-preserving diffeomorphisms $\mathrm{Diff}^+(S^1)$ and flips sign under
orientation-reversing diffeomorphisms.

- **Counterexample**: `not_isDiffeoEquivariantOn_vortexFilamentCircle` in
  [`GeometricFlows.lean`](Papers/arxiv_2607_06536/GeometricFlows.lean) exhibits the unit circle embedded in $\mathbb{R}^3$
  and reflection $x \mapsto -x$ on $S^1$, where `vortexFilamentCircle` negates rather than
  preserves sign.
- **Sharp positive result**: `vortexFilamentCircle_comp_diffeomorph` and
  `vortexFilamentCircle_diffeoAction_of_orientationPreserving` (and
  `isOrientationPreservingCircleDiffeo_reconstructionDiffeomorph`) in
  [`GeometricFlows.lean`](Papers/arxiv_2607_06536/GeometricFlows.lean).

## Source & Attribution

- **Title**: *The Right Space for Dynamics: Numerics with Diffeomorphism Equivariance*
- **Author(s)**: Wolf-Juergen Beyn, Michail E. Kavousanakis, Yannis G. Kevrekidis
- **Copyright**: Copyright © 2026 Wolf-Juergen Beyn, Michail E. Kavousanakis, Yannis G. Kevrekidis
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06536 (`arXiv:2607.06536v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, theorem, lemma, remark, and analytical example in the compiled
source (`diffeoequivariance_new.tex`, `arXiv:2607.06536v1`) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
custom axioms or external axiomatizations. Empirical numerical plots and computational
illustrations (Figures 1.1–5.11) are non-theorem experimental illustrations outside
the formal proof scope.

Five compiled-source statement discrepancies discovered during formalization are documented in
`## Formalization Notes`: a missing tangent argument in the Section 3.2 unnumbered summary display
for $\psi_4$ (reconciled directly against Eq. (3.12)), together with four analytical/sign
discrepancies—an omitted first-order drift term in Eq. (3.11) when the phase
constraint (3.9) fails, an omitted $\mu_i^n$ factor in Eq. (4.4), swapped state coordinates in
the Section 5.3 cubic oscillator energy display, and the orientation-sign factor in the Section 6
vortex filament equation—each accompanied by a machine-checked counterexample and amended theorem.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_06536/Defs.lean) | Sec. 1–3 | Diffeomorphism group action, equivariance predicates, Nemytskii operators, original/reduced/extended Freezing systems, and phase functionals/constraints $\rho_1$–$\rho_4$, $\psi_1$–$\psi_4$ |
| [`Freezing.lean`](Papers/arxiv_2607_06536/Freezing.lean) | Sec. 1, 2.1, 2.2 | Linearity and group homomorphism laws, Nemytskii ODE flow characterization, manifold-target tangent-lift equivariance, time-dependent inverse derivative theorem, and two-way equivalence between evolution and Freezing systems |
| [`Reconstruction.lean`](Papers/arxiv_2607_06536/Reconstruction.lean) | Sec. 2.2, 3.1, App. A | Constructive reconstruction diffeomorphism on compact boundaryless manifolds via time-dependent flows, lifting of reduced Freezing solutions, compact-support coincidence, infinitesimal generators, and generator form of Freezing |
| [`VariationalPhase.lean`](Papers/arxiv_2607_06536/VariationalPhase.lean) | Sec. 3.1, 3.2 (1–2) | Frobenius identity, fundamental lemma of calculus of variations on $TM$, orthogonal phase condition (type I) with local basis normal equations and index-1 solvability, and fixed phase condition (type II) with hidden index-2 propagation |
| [`EnergyPhase.lean`](Papers/arxiv_2607_06536/EnergyPhase.lean) | Sec. 3.1, 3.2 (3–4) | Energy phase condition (type II), semi-discrete energy phase condition (type I), Taylor justification, exact 1D elliptic expansions with drift cancellation, and compact-manifold $S^1$ counterexamples |
| [`ClosedCurves.lean`](Papers/arxiv_2607_06536/ClosedCurves.lean) | Sec. 4, 5 | Quasi-periodic circle lifts on $S^1 = \mathbb{R}/\mathbb{Z}$, method of characteristics, Lax–Wendroff/IMEX schemes and cyclic tridiagonal energy matrix, Andronov–Hopf periodic orbit and global radial attraction, and cubic oscillator |
| [`GeometricFlows.lean`](Papers/arxiv_2607_06536/GeometricFlows.lean) | Sec. 6 | Curve shortening flow and arclength reduction, vortex filament equation ($\mathrm{Diff}^+(S^1)$-equivariance and orientation-reversal counterexample), mean curvature flow on pullback Riemannian metrics, Gramian positivity, local divergence identity, and joint non-vacuity check |
