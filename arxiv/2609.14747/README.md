# Canonical Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System (`arXiv:2609.14747v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical sign and scalar-factor discrepancies found in `main.tex` (`arXiv:2609.14747v1`) during Lean 4 formalization, together with their verified repairs and counterexamples.

1. **Missing integrating/damping term in $L_{\mathrm{Pham}}$ (`main.tex`, Sec. 4.1, Eq. (14))**
   - **Printed formula**: Section 4.1 cites Pham (2022) and prints
     $$L_{\mathrm{Pham}} = \frac{1}{2}\left(\frac{\dot{w}_1}{w_1}\right)^2 + \frac{1}{2}\left(\frac{\dot{w}_2}{w_2}\right)^2 - a(B w_1 + A \ln|w_1|) - A(b w_2 + a \ln|w_2|),$$
     stating that it generates second-order ODEs equivalent to $\dot{w}_1 = w_1(a + b w_2)$, $\dot{w}_2 = w_2(A + B w_1)$.
   - **Note**: Computing the Euler-Lagrange operator of $L_{\mathrm{Pham}}$ with respect to $w_1$ gives $\bigl(\ddot{w}_1 - \dot{w}_1^2/w_1 + a w_1(A + B w_1)\bigr)/w_1^2$, which along an exact solution of $\dot{w}_1 = w_1(a + b w_2)$, $\dot{w}_2 = w_2(A + B w_1)$ evaluates to $\dot{w}_1(A + B w_1)/w_1^2 \neq 0$ whenever $a + b w_2 \neq 0$ and $A + B w_1 \neq 0$ (an integrating/velocity-coupling term needed to produce the first-order-in-$\dot{w}_i/w_i$ term is absent from the transcribed expression; note that `nunezLagrangian` and `paineLagrangian` in Section 4.1 do match Eqs. (16) and (18) exactly).
   - **Formalization**: [`eulerLagrange1D_phamLagrangian_fst`](Papers/arxiv_2609_14747/InverseLagrangians.lean) computes the exact Euler-Lagrange operator, [`eulerLagrange1D_phamLagrangian_on_lvSolution`](Papers/arxiv_2609_14747/InverseLagrangians.lean) evaluates it along generalized Lotka-Volterra solutions, and [`phamLagrangian_not_vanishes_on_lv_example`](Papers/arxiv_2609_14747/InverseLagrangians.lean) constructs a local solution (`a = 1, b = -1, A = -1, B = 1, w_1(0) = 2, w_2(0) = 3`) via Picard-Lindelöf where the Euler-Lagrange expression is nonzero.

2. **Extraneous minus sign in Eq. (36) (`main.tex`, Sec. 5.3, rotated $-\dot{p}$ equation)**
   - **Printed formula**:
     $$-\dot{p} = \frac{\partial H_{\mathrm{LV}}''}{\partial q} = -\frac{1}{\sqrt{2}}\left(-\delta e^{(p-q)/\sqrt{2}} + \beta e^{(p+q)/\sqrt{2}} + \gamma - \alpha\right).$$
   - **Formalization**: Differentiating $H_{\mathrm{LV}}''(p, q) = \delta e^{(p-q)/\sqrt{2}} + \beta e^{(p+q)/\sqrt{2}} - p\frac{\gamma+\alpha}{\sqrt{2}} + q\frac{\gamma-\alpha}{\sqrt{2}}$ (Eq. (34)) with respect to $q$ gives the opposite overall sign:
     $$-\dot{p} = \frac{\partial H_{\mathrm{LV}}''}{\partial q} = +\frac{1}{\sqrt{2}}\left(-\delta e^{(p-q)/\sqrt{2}} + \beta e^{(p+q)/\sqrt{2}} + \gamma - \alpha\right).$$
   - **Formalization**: [`partialSnd_lvRotatedHamiltonian`](Papers/arxiv_2609_14747/RotatedHamiltonian.lean) proves the repaired partial derivative, [`isLVSolution_iff_isLVRotatedHamiltonianSolution`](Papers/arxiv_2609_14747/RotatedHamiltonian.lean) establishes equivalence with Eq. (1) under the amended sign, and [`erratum_eq32_sign_counterexample`](Papers/arxiv_2609_14747/RotatedHamiltonian.lean) exhibits an explicit counterexample (`α = β = δ = 1, γ = 2, p = q = 0`) where the printed right-hand side disagrees with $\partial H_{\mathrm{LV}}''/\partial q$.

3. **Denominator `2` instead of `\sqrt{2}` in Eq. (38) (`main.tex`, Sec. 5.3, rotated Lagrangian $L_{\mathrm{LV}}''$)**
   - **Printed formula**: The linear potential term in $L_{\mathrm{LV}}'' = p(q,\dot{q})\dot{q} - H_{\mathrm{LV}}''(p(q,\dot{q}), q)$ is printed as $-q\left(\frac{\gamma-\alpha}{2}\right)$.
   - **Formalization**: Since Eq. (34) has $+q\frac{\gamma-\alpha}{\sqrt{2}}$ and $p(q,\dot{q})\dot{q} - H_{\mathrm{LV}}''$ flips the sign of that $q$-linear term without multiplying by $1/\sqrt{2}$, the exact Legendre transform of $H_{\mathrm{LV}}''$ has $-q\left(\frac{\gamma-\alpha}{\sqrt{2}}\right)$.
   - **Formalization**: [`lvRotatedLagrangian`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) uses the repaired term `- q * ((γ - α) / Real.sqrt 2)`, [`lvRotatedLagrangian_eq_legendreTransform`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) proves equality with `legendreTransform1D`, and [`erratum_eq34_legendre_counterexample`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) shows the printed denominator `2` differs from the Legendre transform of $H_{\mathrm{LV}}''$ at `α = β = δ = 1, γ = 2, q = 1, v = 0`.

4. **Propagated `1/\sqrt{2}` factor in Eq. (39) (`main.tex`, Sec. 5.3, rotated Euler-Lagrange equation)**
   - **Printed formula**: Propagating the denominator `2` from Eq. (38) into the Euler-Lagrange equation gives $\frac{\gamma-\alpha}{\sqrt{2}}$ inside the bracket:
     $$\ddot{q} + \frac{1}{2}\left[\frac{\gamma-\alpha}{\sqrt{2}} + (\alpha+\gamma)\tanh\left(\frac{q}{\sqrt{2}} + \frac{1}{2}\ln\left(\frac{\beta}{\delta}\right)\right)\right]\left(\dot{q} + \frac{\alpha+\gamma}{\sqrt{2}}\right) = 0.$$
   - **Formalization**: Differentiating the Legendre-faithful Lagrangian $L_{\mathrm{LV}}''$ (and, equivalently, differentiating Eq. (35) along Eq. (1)) gives $(\gamma-\alpha)$ without the extra $1/\sqrt{2}$:
     $$\ddot{q} + \frac{1}{2}\left[(\gamma-\alpha) + (\alpha+\gamma)\tanh\left(\frac{q}{\sqrt{2}} + \frac{1}{2}\ln\left(\frac{\beta}{\delta}\right)\right)\right]\left(\dot{q} + \frac{\alpha+\gamma}{\sqrt{2}}\right) = 0.$$
   - **Formalization**: [`eulerLagrange1D_lvRotatedLagrangian_eq_zero_iff`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) and [`rotated_eulerLagrange_of_isLVSolution`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) prove the amended equation along genuine positive Lotka-Volterra trajectories, and [`erratum_eq35_factor_counterexample`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) constructs an exact local Lotka-Volterra solution via Picard-Lindelöf (`α = β = δ = 1, γ = 2, x(0) = y(0) = 1`) along which the printed Eq. (39) fails.

5. **Sign and denominator in the linear term of Eq. (42) (`main.tex`, Sec. 5.3, reduced rotated Lagrangian $L_{\mathrm{LV}}'''$)**
   - **Printed formula**: The linear potential term in $L_{\mathrm{LV}}''' = L_{\mathrm{LV}}'' - \frac{d}{dt}h(q,t)$ is printed as $-q\left(\frac{\alpha-\gamma}{2}\right)$.
   - **Formalization**: Subtracting $\frac{d}{dt}h(q, t)$ from the Legendre-faithful $L_{\mathrm{LV}}''$ leaves the $q$-linear term $-q\left(\frac{\gamma-\alpha}{\sqrt{2}}\right)$ unchanged in Eq. (42), which both preserves $L_{\mathrm{LV}}''' = L_{\mathrm{LV}}'' - \frac{d}{dt}h(q, t)$ and reproduces the repaired Eq. (39) as claimed in Section 5.3.
   - **Formalization**: [`lvRotatedLagrangianReduced`](Papers/arxiv_2609_14747/RotatedDilogarithm.lean) uses the repaired term `- q * ((γ - α) / Real.sqrt 2)`, [`lvRotatedLagrangianReduced_eq_sub_totalTimeDeriv`](Papers/arxiv_2609_14747/RotatedDilogarithm.lean) and [`eulerLagrange1D_lvRotatedLagrangianReduced_eq`](Papers/arxiv_2609_14747/RotatedDilogarithm.lean) verify the total-time-derivative identity and Euler-Lagrange equivalence, and [`erratum_eq38_sign_counterexample`](Papers/arxiv_2609_14747/RotatedDilogarithm.lean) demonstrates that the printed $-q(\alpha-\gamma)/2$ term fails to match the Euler-Lagrange operator of $L_{\mathrm{LV}}''$ (`α = β = δ = 1, γ = 2, q = 0`).

## Source & Attribution

- **Title**: *A Canonical Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System*
- **Author(s)**: Dima Watkins, Gene Chen
- **Copyright**: Copyright © 2026 Dima Watkins, Gene Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14747 (`arXiv:2609.14747v1`); arXiv nlin.CD (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Dima Watkins and Gene Chen's paper *"A Canonical Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`, `main.tex`), built strictly on canonical upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers (`partialFst`, `partialSnd`, `TauCeti.eulerLagrange1D`, `TauCeti.lagrangianVelDeriv`, `TauCeti.lagrangianPosDeriv`, `TauCeti.lagrangianMomentum`, `TauCeti.totalTimeDeriv`, and `TauCeti.Polylog.polylog`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical claims, derivations, mechanical potential analyses, gauge/total-time-derivative reductions, and rotated-coordinate calculations from Sections 2–5.3 of `arXiv:2609.14747v1` are formalized without `sorry`, with five source-formula discrepancies documented and verified in `## Formalization Notes`. (Figures 1 and 2 in Section 4.3 are numerical NumPy/Matplotlib plots integrated from Eq. (25) and have no separate theorem claims beyond Eq. (25) and the potential-well properties formalized in `Lagrangian.lean`.)

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_14747`](Papers/arxiv_2609_14747/) | Full paper (`arXiv:2609.14747v1`) | Root umbrella re-exporting all seven formalization modules. |
| [`Hamiltonian.lean`](Papers/arxiv_2609_14747/Hamiltonian.lean) | Sec. 2 (Eq. 1) & Sec. 3 (Eqs. 2–10) | Two-dimensional Lotka-Volterra ODE `lvVecField` / `IsLVSolution`, equilibrium $(\gamma/\delta, \alpha/\beta)$, Lotka invariant $C(x, y)$, failure of naive Hamilton equations in $(x, y)$, exotic Poisson bracket $\{f, g\}' = -xy\{f, g\}$, logarithmic chart $(p, q) = (\ln x, \ln y)$, canonical Hamiltonian $H_{\mathrm{LV}}$, and trajectory equivalence. |
| [`InverseLagrangians.lean`](Papers/arxiv_2609_14747/InverseLagrangians.lean) | Sec. 4.1 (Eqs. 13–18) | Historical inverse-problem Lagrangians `phamLagrangian` (Pham 2022, Eq. 14), `nunezLagrangian` (Fernández-Núñez 1998, Eq. 16), and `paineLagrangian` (Paine 1982, Eq. 18), including exact two-coordinate Euler-Lagrange equivalences for `nunezLagrangian` and `paineLagrangian` and `phamLagrangian_not_vanishes_on_lv_example`. |
| [`Lagrangian.lean`](Papers/arxiv_2609_14747/Lagrangian.lean) | Sec. 4.2–4.4 (Eqs. 19–28) | 1D Legendre transform, inverted momentum $p(\dot{q}) = \ln((\dot{q}+\gamma)/\delta)$, canonical 1-DOF Lagrangian $L_{\mathrm{LV}}$, non-vanishing Hessian $(\dot{q}+\gamma)^{-1}$, Euler-Lagrange equivalence with Hamilton's equations, Newtonian potential $U(q)$, global minimum $q_{\min} = \ln(\alpha/\beta)$, harmonic approximation $\tilde{U}(q)$, small-oscillation frequency $\omega = \sqrt{\alpha\gamma}$, drag/rev turnover, and Noether time-translation charge $Q_{\mathrm{LV}} = H_{\mathrm{LV}}$. |
| [`GaugeRedundancy.lean`](Papers/arxiv_2609_14747/GaugeRedundancy.lean) | Sec. 5.1–5.2 (Eqs. 29–32) | Apparent vs. Newtonian potential $U(q) = \gamma V(q)$, $q\dot{q}$ free-particle momentum shift, removal of $\delta$ via $f(q, t) = (q + \gamma t)\ln(e\delta)$, reduced Lagrangian $L_{\mathrm{LV}}'$, shifted momentum $P = p + \ln(e\delta)$, and reduced Hamiltonian $H_{\mathrm{LV}}'$ matching $\delta \mapsto e^{-1}$. |
| [`RotatedHamiltonian.lean`](Papers/arxiv_2609_14747/RotatedHamiltonian.lean) | Sec. 5.3 (Eqs. 33–36) | Canonical $\pi/4$-rotated coordinates, $\mathrm{SO}(2)$ invariance of the canonical Poisson bracket, rotated Hamiltonian $H_{\mathrm{LV}}''$, Hamilton's equations `IsLVRotatedHamiltonianSolution`, trajectory equivalence, and `erratum_eq32_sign_counterexample`. |
| [`RotatedCoordinates.lean`](Papers/arxiv_2609_14747/RotatedCoordinates.lean) | Sec. 5.3 (Eqs. 37–39) | Inverted rotated momentum $p(q, \dot{q})$, repaired rotated Lagrangian $L_{\mathrm{LV}}''$, Legendre-transform identity, positive Hessian $2/(\sqrt{2}\dot{q}+\alpha+\gamma)$, repaired $\tanh$ Euler-Lagrange ODE along LV solutions, and counterexamples `erratum_eq34_legendre_counterexample` and `erratum_eq35_factor_counterexample`. |
| [`RotatedDilogarithm.lean`](Papers/arxiv_2609_14747/RotatedDilogarithm.lean) | Sec. 5.3 (Eqs. 40–42) | Real dilogarithm derivative identity `hasDerivAt_realDilog_of_neg` via `TauCeti.Polylog.polylog 2`, Eq. (40) derivative identity, gauge function $h(q, t)$ (Eq. 41), repaired reduced Lagrangian $L_{\mathrm{LV}}'''$, Euler-Lagrange preservation of Eq. (39), and `erratum_eq38_sign_counterexample`. |
