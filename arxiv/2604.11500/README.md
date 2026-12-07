# Reparametrizing the Relativistic Kepler Equation: A Bridge to Levi-Civita-Type Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Boscaggin and Walter Dambrosio, *Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models* (`arXiv:2604.11500v1`, submitted 2026-04-13, updated 2026-04-14), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source (`BoDa-13-04-2026.tex`, strictly prior to `\end{document}`) of Alberto Boscaggin and Walter Dambrosio, *Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models* (`arXiv:2604.11500v1`, submitted 2026-04-13, updated 2026-04-14), together with compiling Lean 4 counterexamples and proved repairs.

---

### 1. Deduction of the Vector Equations of Motion from Scalar Energy Conservation in the Proof of Theorem 2.1

- **Source location**: `BoDa-13-04-2026.tex`, Section 2, Proof of Theorem 2.1, lines 294–296 and line 329 (`arXiv:2604.11500v1`).
- **Note**:
  In the proof of the first part of Theorem 2.1 (lines 294–296), after establishing the scalar energy identity
  $$\frac{1}{2} m |z'(s)|^2 = Z_h(z(s)) + h,$$
  the text states: *"thus proving the validity of the conservation law (2.5). From this relation, we immediately deduce (2.4) and this completes the proof of the first statement."*
  Symmetrically, in the proof of the second part (line 329), after verifying the scalar relativistic energy relation (2.2), the text states: *"From this relation we plainly deduce that the conservation law (2.2) is satisfied. From this relation, we immediately deduce (2.1) and this completes the proof."*

  Under the paper's standing assumptions ($n \ge 1$, $\Omega \subset \mathbb{R}^n$ open, $V \in C^1(\Omega, \mathbb{R})$), differentiating the scalar energy law $\frac{1}{2} m |z'(s)|^2 - Z_h(z(s)) = h$ with respect to $s$ yields only the tangential inner-product condition
  $$\langle m z''(s) - \nabla Z_h(z(s)),\, z'(s) \rangle = 0,$$
  which does not imply the vector equation $m z''(s) = \nabla Z_h(z(s))$ when $n \ge 2$ (including the three-dimensional Kepler setting $n = 3$) or at points where $z'(s) = 0$. The same applies to deducing the vector equation (2.1) solely from the scalar conservation law (2.2).
- **Lean counterexample**:
  `Papers.arxiv_2604_11500.counterexample_energy_conservation_not_implies_ode` in [Papers/arxiv_2604_11500/WitnessesAndErrata.lean](Papers/arxiv_2604_11500/WitnessesAndErrata.lean).
  On $\Omega = \mathbb{R}^3 \setminus \{0\}$ (`puncturedSpace3`) with the 3D Kepler potential $V(x) = 1 / \|x\|$, parameters $m = 1$, $c = 1$, $h = -1/3$, and $S = 1$, the constant-speed non-equatorial latitude circle
  $$z(s) = \left(\frac{4}{5}\cos\left(\frac{5}{3}s\right),\; \frac{4}{5}\sin\left(\frac{5}{3}s\right),\; \frac{3}{5}\right), \qquad s \in [0, 1],$$
  lies in $\Omega_h$ and satisfies $\frac{1}{2} m |z'(s)|^2 - Z_h(z(s)) = h$ for every $s \in [0, 1]$, yet $m z''(1/2) \ne \nabla Z_h(z(1/2))$ (its third coordinate vanishes while $(\nabla Z_h(z(1/2)))_3 = -1 \ne 0$).
- **Repair (and validity of Theorem 2.1)**:
  Theorem 2.1 itself holds unconditionally without additional assumptions. Rather than differentiating the scalar energy law, differentiating the chain-rule momentum relation
  $$m z'(s) = \frac{m \dot{x}(\chi(s))}{\sqrt{1 - |\dot{x}(\chi(s))|^2 / c^2}}$$
  directly with respect to $s$ (in Part 1) and differentiating $p(\eta(t)) = m z'(\eta(t))$ directly with respect to $t$ (in Part 2) yields the full vector differential equations (2.4) and (2.1) at every point of the interval (proved in `reparametrize_relativistic_to_modified_explicit` and `reparametrize_modified_to_relativistic` in [Papers/arxiv_2604_11500/Reparametrization.lean](Papers/arxiv_2604_11500/Reparametrization.lean)).

---

### 2. Sign and Potential in the Secondary-Region Correspondence of Remark 2.3

- **Source location**: `BoDa-13-04-2026.tex`, Section 2, Remark 2.3, second paragraph, line 258 (`arXiv:2604.11500v1`).
- **Note**:
  Remark 2.3 states: *"with a simple motification of the proof of Theorem 2.1 it is possible to show that solutions of (2.4) with energy $h$ and support in $\Sigma_h$ correspond to solutions of (2.1) with energy $h + 2mc^2$, as expected,"* where $\Sigma_h = \{x \in \Omega : V(x) + h + 2mc^2 \le 0\}$.

  Under the paper's standing assumptions, a solution $x$ of (2.1) with potential $+V$ and relativistic energy $\tilde{h} = h + 2mc^2$ must satisfy
  $$V(x(t)) + h + 2mc^2 = mc^2\left(\frac{1}{\sqrt{1 - |\dot{x}(t)|^2 / c^2}} - 1\right) \ge 0.$$
  For any trajectory with support in $\Sigma_h$, this forces $V(x(t)) + h + 2mc^2 = 0$ and $\dot{x}(t) = 0$ identically, which is impossible whenever $\nabla V(x(t)) \ne 0$. Moreover, on $\Sigma_h$ the factor $V(z) + h + mc^2 \le -mc^2 < 0$ is negative, so taking the positive square root in the velocity identity $1 - |\dot{x}(t)|^2 / c^2 = m^2 c^4 / (V(x(t)) + h + mc^2)^2$ and differentiating $\nabla Z_h(x) = \frac{V(x) + h + mc^2}{mc^2}\nabla V(x)$ reverses the sign of the right-hand side from $+\nabla V(x)$ to $-\nabla V(x)$.
- **Lean counterexample**:
  `Papers.arxiv_2604_11500.counterexample_remark_sigma_branch` in [Papers/arxiv_2604_11500/WitnessesAndErrata.lean](Papers/arxiv_2604_11500/WitnessesAndErrata.lean).
  On $\Omega = \mathbb{R}^3$ with the smooth potential $V(x) = x_0$, parameters $m = 1$, $c = 1$, $h = -3$, and $S = 1$, the trajectory
  $$z(s) = (2 - \cosh s,\, 0,\, 0), \qquad s \in [0, 1],$$
  lies in $\Sigma_h$, solves $m z'' = \nabla Z_h(z)$ on $[0, 1]$, and has modified energy $h = -3$, yet for every $T > 0$ and every map $\eta : [0, T] \to [0, 1]$, $z \circ \eta$ cannot simultaneously satisfy (2.1) with potential $+V$ and have relativistic energy $h + 2mc^2 = -1$.
- **Formalization**:
  Solutions $z : [0, S] \to \Sigma_h$ of $m z'' = \nabla Z_h(z)$ with modified energy $h$ reparametrize via $\dot{\eta}(t) = \frac{-mc^2}{V(z(\eta(t))) + h + mc^2} > 0$ to solutions $x = z \circ \eta$ of the repulsive special-relativistic equation
  $$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{m \dot{x}}{\sqrt{1 - |\dot{x}|^2 / c^2}}\right) = \nabla(-V)(x)$$
  with relativistic energy $-(h + 2mc^2)$ (proved in `reparametrize_modified_sigma_to_repulsive_relativistic` in [Papers/arxiv_2604_11500/Reparametrization.lean](Papers/arxiv_2604_11500/Reparametrization.lean)).

## Source & Attribution

- **Title**: *Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models*
- **Author(s)**: Alberto Boscaggin, Walter Dambrosio
- **Copyright**: Copyright © 2026 Alberto Boscaggin, Walter Dambrosio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11500 (`arXiv:2604.11500v1`, submitted 2026-04-13, updated 2026-04-14); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the entire compiled text of `arXiv:2604.11500v1` (Sections 1 and 2 of `BoDa-13-04-2026.tex`, strictly prior to `\end{document}`):

1. **Special-Relativistic Conservative Dynamics and Energy Conservation (`Basic.lean`)**:
   - Relativistic momentum $p(v) = \frac{m v}{\sqrt{1 - |v|^2/c^2}}$, inverse velocity $v(p) = \frac{c p}{\sqrt{m^2 c^2 + |p|^2}}$, and relativistic energy $E_{\mathrm{rel}}(x, v) = mc^2\big((1 - |v|^2/c^2)^{-1/2} - 1\big) - V(x)$ in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).
   - Conservation of relativistic energy along solutions of $\frac{\mathrm{d}}{\mathrm{d}t}\big(\frac{m\dot{x}}{\sqrt{1 - |\dot{x}|^2/c^2}}\big) = \nabla V(x)$ (`exists_relativisticEnergy_of_isRelativisticSolutionOn`) and confinement to $\Omega_h = \{x \in \Omega : V(x) + h \ge 0\}$ (`mem_omegaSublevel_of_hasRelativisticEnergyOn`).
   - Modified Newtonian potential $Z_h(x) = V(x) + \frac{1}{2mc^2}(V(x) + h)^2$, gradient identity $\nabla Z_h(x) = \big(1 + \frac{V(x) + h}{mc^2}\big)\nabla V(x)$, conservation of modified energy $\frac{1}{2}m|z'|^2 - Z_h(z) = \lambda$ (`exists_modifiedEnergy_of_isModifiedNewtonSolutionOn`), and the connectedness dichotomy confining energy-$h$ trajectories on $[0, S]$ to either $\Omega_h$ or $\Sigma_h = \{x \in \Omega : V(x) + h + 2mc^2 \le 0\}$ (`mapsTo_omegaSublevel_or_sigmaSublevel`).

2. **Integral Time Reparametrization (`IntegralReparam.lean`, `Reparametrization.lean`)**:
   - Construction of strictly increasing $C^1$ integral time changes $\zeta(t) = mc^2 \int_0^t \frac{\mathrm{d}\xi}{V(x(\xi)) + h + mc^2}$ and their inverses $\chi : [0, S] \to [0, T]$ with endpoint-inclusive derivatives (`exists_integral_reparametrization`, `isTimeChange_of_integral_reparametrization`).
   - Full bidirectional equivalence between special-relativistic solutions in $\Omega_h$ with relativistic energy $h$ and modified Newtonian solutions in $\Omega_h$ with modified energy $h$ (`reparametrize_relativistic_to_modified_explicit`, `reparametrize_relativistic_to_modified`, `reparametrize_modified_to_relativistic`, `reparametrize_equivalence`).
   - Adjusted formulation of the secondary-region correspondence on $\Sigma_h$ (`reparametrize_modified_sigma_to_repulsive_relativistic`), showing that modified Newtonian solutions in $\Sigma_h$ with energy $h$ reparametrize to special-relativistic solutions with repulsive potential $-V$ and relativistic energy $-(h + 2mc^2)$.

3. **Three-Dimensional Kepler Specialization and Effective Potentials (`Kepler.lean`, `KeplerBridge.lean`)**:
   - Regularity and gradient $\nabla(\alpha / \|x\|) = -(\alpha / \|x\|^3)x$ on $\mathbb{R}^3 \setminus \{0\}$, algebraic expansion of $Z_h$ for $V(x) = GMm / \|x\|$, and identification of $mz'' = \nabla Z_h(z)$ with the inverse-square-perturbed central force law $mz'' = -\widehat{\alpha}\frac{z}{\|z\|^3} - \widehat{\beta}\frac{z}{\|z\|^4}$ for $\widehat{\alpha} = \alpha(1 + h/(mc^2))$ and $\widehat{\beta} = G^2 M^2 m / c^2$.
   - Bidirectional reparametrization theorems specialized to the special-relativistic Kepler equation (`kepler_exists_relativisticEnergy`, `kepler_reparametrize_relativistic_to_central`, `kepler_reparametrize_central_to_relativistic`, `kepler_reparametrize_equivalence`), together with radial effective potentials for the Schwarzschild ($\ell = 5$) and Levi-Civita ($\ell = 4$) models.

4. **Orbit Witnesses and Counterexamples (`WitnessesAndErrata.lean`)**:
   - Explicit bound circular orbit witness (`kepler_circular_orbit_witness`) with $G = 9/20, M = 1, m = 1, c = 1, h = -1/5$ verifying joint satisfiability of all hypotheses.
   - Compiling Lean counterexamples (`counterexample_energy_conservation_not_implies_ode`, `counterexample_remark_sigma_branch`) for the two discrepancies recorded in `## Formalization Notes`.

## Module Map

| Module | Source Section | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2604_11500.lean](Papers/arxiv_2604_11500/) | Umbrella | Re-exports all six submodules |
| [Papers/arxiv_2604_11500/Basic.lean](Papers/arxiv_2604_11500/Basic.lean) | Section 2 | `relativisticMomentum`, `modifiedPotential`, `exists_relativisticEnergy_of_isRelativisticSolutionOn`, `exists_modifiedEnergy_of_isModifiedNewtonSolutionOn`, `mapsTo_omegaSublevel_or_sigmaSublevel` |
| [Papers/arxiv_2604_11500/IntegralReparam.lean](Papers/arxiv_2604_11500/IntegralReparam.lean) | Section 2 | `IsTimeChange`, `exists_integral_reparametrization`, `isTimeChange_of_integral_reparametrization` |
| [Papers/arxiv_2604_11500/Reparametrization.lean](Papers/arxiv_2604_11500/Reparametrization.lean) | Section 2 (Theorem 2.1, Remark 2.3) | `reparametrize_relativistic_to_modified_explicit`, `reparametrize_relativistic_to_modified`, `reparametrize_modified_to_relativistic`, `reparametrize_equivalence`, `reparametrize_modified_sigma_to_repulsive_relativistic` |
| [Papers/arxiv_2604_11500/Kepler.lean](Papers/arxiv_2604_11500/Kepler.lean) | Section 1, Section 2 (Remark 2.2) | `keplerPotential`, `IsRelativisticKeplerSolutionOn`, `IsCentralPowerSolutionOn`, `modifiedPotential_keplerPotential_eq`, `isModifiedNewtonSolutionOn_keplerPotential_iff`, `schwarzschildEffectivePotential_eq_central`, `leviCivitaEffectivePotential_eq_central` |
| [Papers/arxiv_2604_11500/KeplerBridge.lean](Papers/arxiv_2604_11500/KeplerBridge.lean) | Section 1, Section 2 | `kepler_exists_relativisticEnergy`, `kepler_reparametrize_relativistic_to_central`, `kepler_reparametrize_central_to_relativistic`, `kepler_reparametrize_equivalence` |
| [Papers/arxiv_2604_11500/WitnessesAndErrata.lean](Papers/arxiv_2604_11500/WitnessesAndErrata.lean) | Section 2 | `kepler_circular_orbit_witness`, `counterexample_energy_conservation_not_implies_ode`, `counterexample_remark_sigma_branch` |
