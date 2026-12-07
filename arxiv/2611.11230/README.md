# An elementary observation on the Robin problem for NLS (`arXiv:2611.11230v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *An elementary observation on the Robin problem for NLS* (`arXiv:2611.11230v1`).

## Formalization Notes

The notes below record a minor sign and translation typo encountered when formalizing *An elementary observation on the Robin problem for NLS* (`ACKrobinaddress.tex`, `arXiv:2611.11230v1`), together with the explicit analytical hypotheses formalized for Lemma 2.1.

### 1. $N = 1$ reduction of the reflectionless breather (`ACKrobinaddress.tex:221`)

- **Source text** (`ACKrobinaddress.tex:221`): Following the $N$-breather definition (1.2),
  $$U(x, t) = 2i \sum_{j,k=1}^N v_{j1}\,(M^{-1})_{jk}\,\overline{v_{k2}},$$
  Section 1.1 writes for $N = 1$:
  > "For $N=1$ this is $U(x,t)=2\,\mathrm{sgn}(c)\cdot \eta\,\mathrm{sech}(2\eta x-\log|c|)\,e^{4i\eta^2t}$."

- **Note**: With $\zeta_1 = i\eta$ ($\eta > 0$), $\theta_1 = \eta x + 2i\eta^2 t$, $v_1 = (c e^{\theta_1}, e^{-\theta_1})$, we have $v_{11}\overline{v_{12}} = c e^{\theta_1 - \overline{\theta_1}} = c e^{4i\eta^2 t}$ and $M_{11} = \frac{|c|^2 e^{2\eta x} + e^{-2\eta x}}{2i\eta} = \frac{|c|\cosh(2\eta x + \log|c|)}{i\eta}$. Hence equation (1.2) evaluates directly to
  $$U(x,t) = 2i \cdot \frac{i\eta\,c\,e^{4i\eta^2 t}}{|c|\cosh(2\eta x + \log|c|)} = -2\,\mathrm{sgn}(c)\,\eta\,\mathrm{sech}(2\eta x + \log|c|)\,e^{4i\eta^2 t}.$$
  Compared with the exact evaluation of (1.2), Section 1.1's printed inline display has two minor sign typos: an overall sign flip (`+` instead of `-`) and a sign flip inside the hyperbolic secant argument (`-\log|c|` instead of `+\log|c|`). For $q \neq 0$, the literal expression with `-\log|c|` fails to satisfy the Robin boundary condition $u_x(0, t) + q\,u(0, t) = 0$ for $c = \pm\sqrt{(2\eta+q)/(2\eta-q)}$, whereas the exact formula with `+\log|c|` matches Section 1.2's Robin parameter relation (and is used with $s = \tanh c_0 = q/A$ in Theorem 2.2).

- **Formalized counterexamples and adjusted formulation** (`Papers/arxiv_2611_11230/GramPosDef.lean`):
  - `Papers.arxiv_2611_11230.literal_oneSoliton_eq221_false`: shows that `nSoliton η c ≠ literalOneSolitonEq221 η c` for every $\eta > 0$ and $c \neq 0$ (evaluated at $x = 0, t = 0$).
  - `Papers.arxiv_2611_11230.literalOneSolitonEq221_robin_bc_false`: shows that for any $q \neq 0$ with $|q| < 2\eta_0$ and $c_0 = \mathrm{robinSolitonCoeff}(1, \eta_0, q, \pm 1)$, `literalOneSolitonEq221` violates the Robin boundary condition $u_x(0, t) + q\,u(0, t) = 0$ (in fact it satisfies $u_x(0, t) - q\,u(0, t) = 0$, proved in `literalOneSolitonEq221_neg_robin_bc`).
  - `Papers.arxiv_2611_11230.nSoliton_one_eq` and `Papers.arxiv_2611_11230.nSoliton_one_robin_bc`: prove the exact $N=1$ formula $-2\,\mathrm{sgn}(c)\,\eta\,\mathrm{sech}(2\eta x + \log|c|)\,e^{4i\eta^2 t}$ and its homogeneous Robin boundary condition.

### 2. Explicit analytical hypotheses for Lemma 2.1 (`Papers/arxiv_2611_11230/BalanceLaws.lean`)

- Lemma 2.1 states the mass and Robin energy balance laws (2.1)–(2.2) informally for a "smooth solution of (1.1), decaying as $x \to \infty$." In `halfLineMass_hasDerivAt`, `halfLineRobinEnergy_hasDerivAt`, `halfLineMass_const_of_homog`, and `halfLineRobinEnergy_const_of_homog` (building on `IsHalfLineRobinNLSSolution`), the formalization makes explicit the classical regularity, integrability, dominated-convergence (differentiation under the integral sign), and spatial flux-decay hypotheses needed for the integration by parts and Leibniz-rule steps.

## Source & Attribution

- **Title**: An elementary observation on the Robin problem for NLS
- **Authors**: Dimitra C. Antonopoulou, Andreas Chatziafratis, Spyridon Kamvissis
- **Identifier**: [arXiv:2611.11230](https://arxiv.org/abs/2611.11230) (`arXiv:2611.11230v1`)
- **License**: CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code: `https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Warranty**: Provided without warranties under the terms of CC0 1.0.
- **Modifications**: AI-generated Lean 4 formalization and documentation adapted from the preprint; no endorsement by the original authors is implied.

## Module Structure

- `Papers/arxiv_2611_11230.lean` — Top-level export module.
- `Papers/arxiv_2611_11230/Defs.lean` — Core definitions (`IsFullLineFocusingNLSSolution`, `IsHalfLineRobinNLSSolution`, `solitonMatrix`, `nSoliton`, `phaseSolitonMatrix`, `phaseTrace`, `robinSolitonCoeff`, `halfLineMass`, `halfLineRobinEnergy`, `robinOneSoliton`).
- `Papers/arxiv_2611_11230/GramPosDef.lean` — Positive definiteness of the Cauchy and soliton Gram matrices (`cauchy_posDef`, `i_smul_solitonMatrix_posDef`, `i_smul_phaseSolitonMatrix_posDef`), $N=1$ reduction (`nSoliton_one_eq`), and verification of the sign/translation correction at `ACKrobinaddress.tex:221`.
- `Papers/arxiv_2611_11230/SolitonFullLine.lean` — $C^\infty$ smoothness (`nSoliton_contDiff`) and proof that `nSoliton` satisfies the full-line focusing cubic NLS (`nSoliton_isFullLineFocusingNLSSolution`).
- `Papers/arxiv_2611_11230/SolitonDecay.lean` — Explicit spatial exponential decay bounds and limits as $x \to \infty$ for `nSoliton` and $\partial_x U$ (`nSoliton_spatial_exp_bound`, `nSoliton_spatial_exp_decay`, `nSoliton_deriv_spatial_exp_bound`, `nSoliton_deriv_spatial_exp_decay`).
- `Papers/arxiv_2611_11230/SolitonDarboux.lean` — Homogeneous Neumann boundary condition for $c_j \in \{\pm 1\}$ (`nSoliton_neumann_bc`, `nSoliton_isHalfLineRobinNLSSolution_neumann`) and Darboux dressing matrix induction (`darbouxPhi_symm`).
- `Papers/arxiv_2611_11230/SolitonPDE.lean` — Homogeneous Robin boundary condition for all $N$ (`nSoliton_robin_bc`, `nSoliton_isHalfLineRobinNLSSolution`), wall-trace quasi-periodicity (`nSoliton_zero_eq_phaseTrace`, `phaseTrace_eq_adjugate_ratio`, `phaseTrace_continuousOn_torus`), linear independence of frequencies (`exists_linearIndependent_frequencies`), and non-decaying wall-trace instability under small parameter perturbations (`robin_wall_trace_nondecaying_perturbation`).
- `Papers/arxiv_2611_11230/BalanceLaws.lean` — Section 2 inhomogeneous mass and Robin energy balance laws (`halfLineMass_hasDerivAt`, `halfLineRobinEnergy_hasDerivAt`, `halfLineMass_const_of_homog`, `halfLineRobinEnergy_const_of_homog`), mass/energy values on the Robin $1$-soliton (`halfLineMass_robinOneSoliton`, `halfLineRobinEnergy_robinOneSoliton`), and compatibility of the first-order frequency-shift formulas (`firstOrder_mass_energy_shift_compat`).

## Scope

All formal results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Section 1.2 boundary conditions**: Both cases cited from [BB] in Section 1.2 are formalized for all $N$: the homogeneous Neumann case $q = 0$ with $c_j \in \{\pm 1\}$ (`nSoliton_neumann_bc`, `nSoliton_isHalfLineRobinNLSSolution_neumann` in `SolitonDarboux.lean`) and the general-$N$, $q \neq 0$ homogeneous Robin case with $|q| < 2\eta_j$ and `robinSolitonCoeff` (`nSoliton_robin_bc`, `nSoliton_isHalfLineRobinNLSSolution` in `SolitonPDE.lean`), along with the $N=1$ specializations `nSoliton_one_robin_bc` and `robinOneSoliton_boundary_bc`.
- **Minor source typo repaired**: Section 1.1 (`ACKrobinaddress.tex:221`) writes $\mathrm{sech}(2\eta x - \log|c|)$ with positive sign $+2\,\mathrm{sgn}(c)$ instead of the exact $N=1$ formula $-2\,\mathrm{sgn}(c)\,\eta\,\mathrm{sech}(2\eta x + \log|c|)e^{4i\eta^2 t}$ derived from (1.2); both the counterexample to the literal formula and the exact corrected formula are proved in `GramPosDef.lean` (see `## Formalization Notes`).
- **Heuristic discussion & numerical runs**: Section 2.2's perturbative ansatz (assuming closeness to a modulated soliton with $O(\varepsilon^2)$ radiation) and Section 2.3's numerical experiments (Crank–Nicolson / Strang splitting runs) are empirical/heuristic discussion; the exact mathematical identities in Section 2.2 equation (2.4) are proved in `BalanceLaws.lean`.
