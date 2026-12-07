# A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bogna Jaszczak-Dyka and Łukasz Płociniczak, *"A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics"* (`arXiv:2603.00779v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the active compiled LaTeX source `main.tex` (`arXiv:2603.00779v1`, submitted 2026-02-28) during formalization, together with the amended statements and compiling Lean witnesses in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) and [`SwitchingManifold.lean`](Papers/arxiv_2603_00779/SwitchingManifold.lean).

### 1. Boussinesq Momentum Shape Factor (Section 2.4)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 2.4, lines 322–333, including the power-law velocity equation and the general shape-factor display.
- **Note**: With the cross-sectional average defined in Section 2.4 (line 295) as
  $$\overline{f}(x, t) = \frac{2}{R^2}\int_0^R f(x, t, r)\,r\,dr = 2\int_0^1 f(x, t, R z)\,z\,dz,$$
  and the Boussinesq assumption $\overline{u^2} = \alpha\,\overline{u}^2$ (line 320), the preprint states that:
  1. classical Poiseuille flow yields $\alpha = 8/3$ (line 322);
  2. the normalized power-law velocity profile $u(r,x,t) = \frac{2+\gamma}{\gamma}\overline{u}(x,t)\bigl(1 - (r/R)^\gamma\bigr)$ ($\gamma > 0$, line 324) has shape factor $\alpha = 2(2+\gamma)/(1+\gamma)$ (line 326);
  3. a general normalized profile $u(r,x,t) = \overline{u}(x,t)\,\psi(r/R)$ satisfying $\int_0^1 \psi(z)\,z\,dz = 1/2$ (line 328) has shape coefficient $\alpha = 4\int_0^1 \psi(z)^2 z\,dz$ (line 332).
- **Amended identity**: Substituting $u = \overline{u}\,\psi(r/R)$ into the cross-sectional average definition gives
  $$\overline{u^2} = \frac{2}{R^2}\int_0^R \overline{u}^2 \psi\left(\frac{r}{R}\right)^2 r\,dr = 2\,\overline{u}^2 \int_0^1 \psi(z)^2 z\,dz,$$
  so the exact Boussinesq shape factor is $\alpha = 2\int_0^1 \psi(z)^2 z\,dz$. For the power-law profile $\psi_\gamma(z) = \frac{2+\gamma}{\gamma}(1 - z^\gamma)$ ($\gamma > 0$), direct integration gives $\int_0^1 \psi_\gamma(z)^2 z\,dz = \frac{2+\gamma}{2(1+\gamma)}$, hence $\alpha = \frac{2+\gamma}{1+\gamma}$ in general and $\alpha = 4/3$ for Poiseuille flow ($\gamma = 2$). (The subsequent averaged momentum balance on line 336 uses $\alpha$ symbolically and remains unaffected.)
- **Lean verification**: Proved for arbitrary normalized profiles and power-law exponents in [`AveragedFlow.lean`](Papers/arxiv_2603_00779/AveragedFlow.lean) (`shapeFactor`, `shapeFactor_powerLawProfile`, `shapeFactor_poiseuille`, `crossSectionAvg_sq_profile_eq`) and witnessed on `powerLawProfile 2` and general `γ > 0` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_shapeFactor_poiseuille_witness`).

### 2. Dimensional Averaged Pressure Gradient and Area–Flux Wall-Shear Scaling (Section 2.4)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 2.4, lines 339–351 (both dimensional $(U, R)$ and area–flux $(A, Q)$ systems).
- **Statement discrepancies**:
  1. In the dimensional $(U, R)$ momentum equation (lines 339–344, specifically line 342), the pressure-gradient contribution is printed as $-\frac{R^2}{\rho}\bigl(G\phi'(R/R_0) R_x - T R_x R_{xx} - T R R_{xxx}\bigr)$, omitting the factor $1/R_0$ on $G\phi'(R/R_0)R_x$.
  2. In the area–flux $(A, Q)$ system with $A = \pi R^2$ and $Q = U A$ (lines 346–351, specifically line 349), the viscous wall-shear term is printed as $+ 2\nu\,\psi'(1)\,\frac{Q}{A}$, omitting the factor $\pi$ that arises when multiplying the $(U, R)$ momentum balance by $\pi$ (and the substituted $p_x$ expression inherits the missing $1/R_0$ factor).
- **Amended identities**:
  1. Differentiating the dimensional constitutive law $p - p_0 = G\,\phi(R/R_0) - T R R_{xx}$ (Section 2.1, line 185) with respect to $x$ yields $p_x = \frac{G}{R_0}\phi'(R/R_0) R_x - T R_x R_{xx} - T R R_{xxx}$, so the dimensional momentum equation is
     $$(U R^2)_t + \alpha (U^2 R^2)_x = -\frac{R^2}{\rho}\left(\frac{G}{R_0}\phi'\left(\frac{R}{R_0}\right)R_x - T R_x R_{xx} - T R R_{xxx}\right) + 2\nu\,\psi'(1)\,U.$$
  2. Multiplying this equation by $\pi$ expresses the left-hand side as $Q_t + \alpha (U Q)_x$ and yields
     $$Q_t + \alpha (U Q)_x = -\frac{1}{\rho} A\,p_x + 2\pi\nu\,\psi'(1)\,\frac{Q}{A}.$$
- **Lean verification**: Proved via exact lubrication rescaling and area–flux equivalence in [`AveragedFlow.lean`](Papers/arxiv_2603_00779/AveragedFlow.lean) (`SatisfiesDimAveragedFlowSystem`, `SatisfiesAreaFluxFlowSystem`, `dimAveragedFlowSystem_rescaling_iff`, `areaFluxFlowSystem_iff_dimAveraged`) and witnessed on explicit smooth open-domain velocity and radius fields in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_dimAveraged_and_areaFlux_witness`, `erratum_dimAveraged_laplace_witness`).

### 3. Lie Derivative Formula Typography and Value of $F_1^2.H(S_2)$ (Section 3.2)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.2, lines 500, 513–520, 684–691 (second Lie derivative of $F_1$), and Section 3.3, line 798.
- **Statement discrepancies**:
  1. In the formula for $F_1^2.H(x)$ (line 685), the fifth term is printed with uppercase $B$ (`-\alpha B N`) rather than $-\alpha \beta N$.
  2. At the upper tangency point $S_2 = \bigl(\frac{\beta+\gamma}{\alpha} - 1,\, 1\bigr)$, lines 691 and 798 state that $F_1^2.H(S_2) = \beta^2 + \beta\gamma + \gamma + \beta - \alpha$.
  3. In addition, line 500 reverses $F$ and $\nabla H$ in the symbolic definition $F.H(x) = \langle \nabla F(x), H(x)\rangle$ (though line 509 computes the standard directional derivative $\nabla H(x)\cdot F(x)$), and lines 513–520 exchange the bullet captions for the zero sets $F_2.H(x) = 0$ and $F_1.H(x) = 0$ relative to line 509 and Figure 3 (Lie derivatives).
- **Amended identity**: Evaluating
  $$F_1^2.H(N, C) = \alpha^2 N^2 C + 2\alpha^2 N C + \alpha N C + \alpha^2 C - \alpha \beta N - \alpha \beta$$
  at $N = \frac{\beta+\gamma}{\alpha} - 1$, $C = 1$ yields
  $$F_1^2.H(S_2) = (\beta + \gamma)^2 + (\beta + \gamma) - \alpha - \beta(\beta + \gamma) = \gamma^2 + \beta\gamma + \gamma + \beta - \alpha,$$
  with leading term $\gamma^2$ rather than $\beta^2$. Because $\gamma > 0$, under the oscillation hypothesis $\beta > \alpha$ the sign remains strictly positive ($F_1^2.H(S_2) > 0$; for instance, at the physiological parameter set $\alpha = 5.01, \beta = 6.23, \gamma = 3.33$, the exact value is $36.3848$ versus the printed $64.1088$).
- **Lean verification**: Proved in [`SwitchingManifold.lean`](Papers/arxiv_2603_00779/SwitchingManifold.lean) (`lieDeriv_fieldMinus_switchingFn`, `lieDeriv_fieldPlus_switchingFn`, `iteratedLieDeriv_two_fieldMinus_switchingFn`, `iteratedLieDeriv_two_fieldMinus_tangentPointPlus`) and witnessed at `physiologicalParams` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`trueSecondLieMinus`, `paperSecondLieMinus`, `secondLieMinus_at_S2`, `trueSecondLieMinus_pos_of_oscillationRegime`, `erratum_secondLie_S2_witness`).

### 4. Transversality of the Opposite Vector Field at $S_1$ and $S_2$ (Section 3.3)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.3, lines 795–799.
- **Note**: Based on the inequalities $F_1^2.H(S_1) > 0$, $F_2^2.H(S_1) < 0$, $F_1^2.H(S_2) > 0$, and $F_2^2.H(S_2) < 0$, lines 797 and 798 state for both $S_1$ and $S_2$ that *"The tangential singularity is therefore invisible for both $F_1$ and $F_2$."*
- **Formalized statement**: Tangency of a smooth field $F_i$ to $\Sigma = \{H = 0\}$ requires the first Lie derivative $F_i.H$ to vanish at the point. Under the oscillation assumptions ($\gamma > 0$, $\beta > \alpha$, $\beta + \gamma < \alpha(\zeta + 1)$):
  - at $S_1 = (\beta/\alpha - 1, 1)$, $F_1.H(S_1) = 0$ and $F_1^2.H(S_1) = \beta - \alpha > 0$, whereas $F_2.H(S_1) = \gamma > 0$; thus $S_1$ is an invisible quadratic tangency of $F_1$ while $F_2$ is strictly transversal to $\Sigma$ at $S_1$;
  - at $S_2 = ((\beta+\gamma)/\alpha - 1, 1)$, $F_2.H(S_2) = 0$ and $F_2^2.H(S_2) = \beta + \gamma - \alpha(\zeta + 1) < 0$, whereas $F_1.H(S_2) = -\gamma < 0$; thus $S_2$ is an invisible quadratic tangency of $F_2$ while $F_1$ is strictly transversal to $\Sigma$ at $S_2$.
- **Lean verification**: Proved in [`SwitchingManifold.lean`](Papers/arxiv_2603_00779/SwitchingManifold.lean) (`OscillationRegime.isInvisibleTangency_fieldMinus_tangentPointMinus`, `OscillationRegime.fieldPlus_transversal_at_tangentPointMinus`, `OscillationRegime.isInvisibleTangency_fieldPlus_tangentPointPlus`, `OscillationRegime.fieldMinus_transversal_at_tangentPointPlus`, `OscillationRegime.doubleInvisibleTangencies`).

### 5. Upper-Branch Orbit Formula $C^+(N)$ Scaling and Limit Typography (Section 3.3)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.3, lines 832–835 (upper-branch orbit formula) and line 857.
- **Statement discrepancies**:
  1. In the upper-branch orbit formula (line 834), the closed-form solution of $\frac{dC}{dN} = \frac{-\alpha(N+1)C + \beta + \gamma}{-N + \zeta}$ (line 830) with initial condition $C(N_0) = 1$ is printed as
     $$C^+(N) = e^{\alpha(N - N_0)} \left(\frac{\zeta - N}{\zeta - N_0}\right)^{\alpha(\zeta + 1)} \left(1 + (\beta + \gamma)\int_{N_0}^N \left(\frac{\zeta - s}{\zeta - N_0}\right)^{-\alpha(\zeta + 1) - 1} e^{-\alpha(s - N_0)}\,ds\right),$$
     omitting the factor $\frac{1}{\zeta - N_0}$ before the integral.
  2. Additionally, in the proof text on line 857, the limit $C^+(\zeta)$ is misprinted as $(\beta + \gamma)/(\alpha(1 + \gamma))$ rather than $(\beta + \gamma)/(\alpha(1 + \zeta))$ (which is stated accurately on line 855).
- **Amended formula**: Since differentiating $u(s) = \frac{\zeta - s}{\zeta - N_0}$ introduces $du = -\frac{ds}{\zeta - N_0}$, the unique solution to the upper-branch ODE with $C^+(N_0) = 1$ on $N < \zeta$ is
  $$C^+(N) = e^{\alpha(N - N_0)} \left(\frac{\zeta - N}{\zeta - N_0}\right)^{\alpha(\zeta + 1)} \left(1 + \frac{\beta + \gamma}{\zeta - N_0}\int_{N_0}^N \left(\frac{\zeta - s}{\zeta - N_0}\right)^{-\alpha(\zeta + 1) - 1} e^{-\alpha(s - N_0)}\,ds\right),$$
  which satisfies $\lim_{N \to \zeta^-} C^+(N) = \frac{\beta + \gamma}{\alpha(\zeta + 1)}$ (whereas the unscaled formula satisfies a modified ODE with $(\beta + \gamma)(\zeta - N_0)$ in place of $\beta + \gamma$ and converges to $\frac{(\beta + \gamma)(\zeta - N_0)}{\alpha(\zeta + 1)}$).
- **Lean verification**: The amended formula is implemented as `upperBranchC` in [`OrbitBranches.lean`](Papers/arxiv_2603_00779/OrbitBranches.lean) (`upperBranchC_hasDerivAt`, `tendsto_upperBranchC_nhdsLT_zeta`) to construct the Poincaré return map and limit cycle in [`LimitCycle.lean`](Papers/arxiv_2603_00779/LimitCycle.lean), and the discrepancy is witnessed at `physiologicalParams` ($N_0 = 0.5, N = 0.8$) in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`paperLiteralUpperBranchC`, `repairedUpperBranchC`, `erratum_paperLiteralUpperBranchC_witness`). Also [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) records `erratum_oppositeField_tangency_witness` witnessing the Note 4 / Section 3.3 opposite-field non-tangency at $S_1$ and $S_2$ on `physiologicalParams`.

### 6. Normalized Velocity Profile Wall Boundary Condition (Section 2.4)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 2.4, line 328 (normalized velocity profile).
- **Note**: Writing $u(r,x,t) = \overline{u}(x,t)\,\psi(r/R)$, line 328 prints $\psi(R) = 0$ rather than the normalized dimensionless wall no-slip condition $\psi(1) = 0$ (which yields $u(R, x, t) = \overline{u}(x, t)\,\psi(R/R) = \overline{u}(x, t)\,\psi(1) = 0$ for arbitrary vessel radius $R > 0$).
- **Formalized statement**: The dimensionless profile satisfies $\psi(1) = 0$ alongside $\int_0^1 \psi(z)\,z\,dz = 1/2$ and $\psi'(0) = 0$; on $R > 0$, $\psi_\gamma(R) = \frac{2+\gamma}{\gamma}(1 - R^\gamma) = 0$ if and only if $R = 1$ (e.g. $\psi_2(2) = -6 \neq 0$).
- **Lean verification**: Formalized in [`AveragedFlow.lean`](Papers/arxiv_2603_00779/AveragedFlow.lean) (`IsNormalizedVelocityProfile`, `powerLawProfile_isNormalized`) and witnessed on `powerLawProfile 2` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_velocityProfile_boundary_witness`).

### 7. Swapped Heaviside Thresholds in the Scaled Biochemical System (Section 3.1)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.1, lines 416–421 (scaled biochemical system).
- **Note**: In the dimensional $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ system (lines 389 and 408), calcium-dependent calcium influx carries $\mathcal{H}(C - C_{\mathrm{tresh}})$ while shear-stress-activated NO production carries $\mathcal{H}(C - C_{\mathrm{shear}})$. After scaling $C \sim C_{\mathrm{shear}}$, the printed scaled system (lines 418–419) swaps the two thresholds into the opposite equations:
  $$C' = -\alpha(1 + N)C + \beta + \gamma\,\mathcal{H}(C - 1), \qquad N' = -N + \zeta\,\mathcal{H}\!\left(C - \frac{C_{\mathrm{tresh}}}{C_{\mathrm{shear}}}\right).$$
- **Amended formula**: Under $C = C_{\mathrm{shear}}\tilde{C}$ and $N = m^{-1}\tilde{N}$, exact rescaling of the dimensional system for general thresholds $C_{\mathrm{tresh}}, C_{\mathrm{shear}} > 0$ gives
  $$\tilde{C}' = -\alpha(1 + \tilde{N})\tilde{C} + \beta + \gamma\,\mathcal{H}\!\left(\tilde{C} - \frac{C_{\mathrm{tresh}}}{C_{\mathrm{shear}}}\right), \qquad \tilde{N}' = -\tilde{N} + \zeta\,\mathcal{H}(\tilde{C} - 1),$$
  which coincides with the printed scaled system when $C_{\mathrm{tresh}} = C_{\mathrm{shear}}$ (as in Table 2, $C_{\mathrm{shear}} = C_{\mathrm{tresh}} = 0.1$).
- **Lean verification**: Exact rescaling under $C_{\mathrm{tresh}} = C_{\mathrm{shear}}$ is proved in [`BiochemicalModel.lean`](Papers/arxiv_2603_00779/BiochemicalModel.lean) (`dimensional_ode_iff_scaled_ode`), and the general-threshold repair together with a concrete counterexample at $C_{\mathrm{tresh}} = 0.5, C_{\mathrm{shear}} = 0.2$ is witnessed in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`repairedScaledCaRHS`, `repairedScaledNORHS`, `dimCaRHS_eq_repairedScaledCaRHS`, `erratum_alternativeScaling_swapped_heaviside_witness`).

### 8. Table 2 vs. Table 3 Nondimensional Parameter $\zeta$ Discrepancy (Section 3.1)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.1, lines 427 and 437–463 (Table 2 physical parameters and Table 3 nondimensional parameters).
- **Note**: Substituting the dimensional constants from Table 2 ($k_{\mathrm{NO}}^+ = 20$, $m = 0.5$, $\tau_{xx} = 1\,\mathrm{Pa}$, $\tau_{\mathrm{ref}} = 0.1\,\mathrm{Pa}$, $k_{\mathrm{NO}}^- = 75.1\,\mathrm{s}^{-1}$) into line 427 ($\zeta = k_{\mathrm{NO}}^+ m (\tau_{xx}/\tau_{\mathrm{ref}}) / k_{\mathrm{NO}}^-$) yields $\zeta = 100 / 75.1 \approx 1.3316$, whereas Table 3 lists $\zeta = 1.07$.
- **Amended status**: Both parameter sets satisfy the oscillatory inequalities (Section 3.3), so all qualitative oscillatory conclusions remain valid under either value.
- **Lean verification**: Both parameter sets are verified in `OscillationRegime` in [`BiochemicalSystem.lean`](Papers/arxiv_2603_00779/BiochemicalSystem.lean) (`physiologicalDimensionalParams_oscillationRegime`, `physiologicalParams_oscillationRegime`), and the exact mismatch $100 / 75.1 \neq 1.07$ is proved in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_table1_table2_zeta_mismatch`).

### 9. Degenerate Stable Node Condition for $P_{st}^+$ (Section 3.2)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.2, line 773.
- **Note**: Line 773 computes the eigenvalues of $F_{2,x}(P_{st}^+)$ as $\lambda_{1,2} = -1$ and $\lambda_{2,2} = -\alpha(\zeta + 1) < 0$, and then states that $P_{st}^+$ is a stable node for $\alpha \neq \zeta + 1$ and a stable degenerate node for $\alpha = \zeta + 1$.
- **Formalized statement**: Eigenvalue coincidence $-1 = -\alpha(\zeta + 1)$ (equivalently discriminant $\operatorname{tr}^2 - 4\det = (\alpha(\zeta + 1) - 1)^2 = 0$) occurs if and only if $\alpha = \frac{1}{\zeta + 1}$, not $\alpha = \zeta + 1$. For instance, when $\alpha = \zeta + 1 = 3$ ($\zeta = 2$), the eigenvalues are $-1$ and $-9$ ($\operatorname{tr}^2 - 4\det = 64 > 0$), giving a non-degenerate stable node.
- **Lean verification**: Complete node and degenerate-node characterizations (`jacobianPlus_eqPlus_stableNode`, `jacobianPlus_eqPlus_degenerateStableNode`, `jacobianPlus_eqPlus_node_classification`) are proved in [`BiochemicalSystem.lean`](Papers/arxiv_2603_00779/BiochemicalSystem.lean), and the $\alpha = \zeta + 1 = 3$ counterexample versus $\alpha = 1/3$ degenerate node is witnessed in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_eqPlus_degenerateNode_witness`).

### 10. Lower-Branch Integrating-Factor Differential Equation RHS (Section 3.3)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.3, line 814.
- **Note**: Multiplying the lower-branch ODE, $\frac{dC}{dN} = \frac{-\alpha(N+1)C + \beta}{-N}$, by the integrating factor $N^{-\alpha} e^{-\alpha N}$, line 814 writes
  $$\left(N^{-\alpha} e^{-\alpha N} C\right)' = \beta N^{-\alpha - 1} e^{\alpha N},$$
  with both the opposite sign ($+\beta$ vs. $-\beta$) and positive exponential exponent ($e^{+\alpha N}$ vs. $e^{-\alpha N}$). (Line 822 restores the exact minus sign and $e^{-\alpha s}$ integrand.)
- **Amended identity**: Differentiating $N^{-\alpha} e^{-\alpha N} C^-(N)$ along the lower-branch ODE yields
  $$\left(N^{-\alpha} e^{-\alpha N} C^-\right)' = -\beta N^{-\alpha - 1} e^{-\alpha N} \qquad (N > 0).$$
- **Lean verification**: Proved for arbitrary `p : BiochemicalParams` and $N_0, N > 0$ and witnessed at `physiologicalParams` ($N_0 = 0.5, N = 1$) in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`lowerBranch_integratingFactor_hasDerivAt`, `erratum_integratingFactor_rhs_witness`).

### 11. Poincaré Map Proof Choice $N_0 \ge (\beta + \gamma)/\alpha$ and Slope Sign of $dC^-/dN$ (Section 3.3)

- **Source location**: `main.tex` (`arXiv:2603.00779v1`), Section 3.3, line 857 (proof of Theorem 1).
- **Statement discrepancies**:
  1. Line 857 proposes picking an initial point $N_0 \ge (\beta + \gamma)/\alpha$ inside the invariant interval $[(\beta + \gamma)/\alpha - 1, \zeta]$. Under the oscillatory assumptions (Section 3.3), however, $(\beta + \gamma)/\alpha$ need not lie below $\zeta$: e.g., at `physiologicalParams`, $(\beta + \gamma)/\alpha = 9.56 / 5.01 \approx 1.9082 > 1.07 = \zeta$, so $[(\beta + \gamma)/\alpha, \zeta] = \emptyset$.
  2. Line 857 states that the lower-branch ODE gives $dC^-/dN < 0$ at $C = 1$ for $N_0 > \beta/\alpha - 1$. In fact, substituting $C = 1$ into the lower-branch ODE yields
     $$\frac{dC^-}{dN}(N_0) = \frac{-\alpha(N_0 + 1) + \beta}{-N_0} = \frac{\alpha(N_0 + 1) - \beta}{N_0} > 0;$$
     calcium $C(t)$ initially decreases in **time** ($dC/dt = -\alpha(N_0 + 1) + \beta < 0$) because $N$ itself decreases ($dN/dt = -N_0 < 0$), so $dC^-/dN > 0$ as $N$ moves leftward toward $N = \beta/\alpha - 1$.
- **Amended proof**: Constructing `poincareHalfMap` and `poincareUpperMap` directly on the full interval $[(\beta + \gamma)/\alpha - 1, \zeta]$ via the separated potentials `lowerPotential` and `upperPotential` in [`LimitCycle.lean`](Papers/arxiv_2603_00779/LimitCycle.lean) avoids assuming $[(\beta + \gamma)/\alpha, \zeta] \neq \emptyset$ and recovers the true sign $dC^-/dN > 0$ (with $dC/dt < 0$).
- **Lean verification**: The complete Poincaré fixed-point and limit-cycle proof on all of $[(\beta + \gamma)/\alpha - 1, \zeta]$ is formalized in [`LimitCycle.lean`](Papers/arxiv_2603_00779/LimitCycle.lean), and both discrepancies are witnessed at `physiologicalParams` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean) (`erratum_poincare_proof_choice_witness`).

## Source & Attribution

- **Title**: *A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics*
- **Author(s)**: Bogna Jaszczak-Dyka, Łukasz Płociniczak
- **Copyright**: Copyright © 2026 Bogna Jaszczak-Dyka, Łukasz Płociniczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00779 (`arXiv:2603.00779v1` / `arXiv:2603.00779`, submitted 2026-02-28); `arXiv math.AP` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations in this formalization are verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

### Covered Content

1. **Axisymmetric Fluid Mechanics & Lubrication Approximation (Sections 2.1–2.5)**:
   - Cylindrical Navier–Stokes momentum and mass conservation equations, wall no-slip and centerline symmetry conditions, kinematic moving-boundary condition, transmural pressure–radius constitutive laws (power-law, Laplace law, Rahbar exponential, and reciprocal compliance), and lubrication scaling equivalences.
   - Leading-order ($\varepsilon = 0$) lubrication equations, uniqueness of the parabolic Poiseuille axial velocity profile, moving-boundary mass conservation, derivation of the fourth-order nonlinear dispersive radius PDE, and endpoint radius and pressure-gradient boundary conditions (`SatisfiesLeadingOrderRadiusBC`, `expProfile_satisfiesLeadingOrderRadiusBC`).
   - Cross-sectional averaging, exact Boussinesq momentum shape factor for normalized velocity profiles (including the power-law and Poiseuille profiles), averaged dimensional $(U, R)$ and area–flux $(A, Q)$ flow systems, valve activation boundary conditions and Poiseuille wall shear-stress modeling equivalence (`valveRadiusP_eq_valveRadiusC_of_shear_calcium_relation`), and collecting lymphatic vessel parameter and flow benchmarks.

2. **Nonsmooth Biochemical $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ Dynamics (Sections 3.1–3.2)**:
   - Dimensional and dimensionless coupled $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ kinetic differential equations, `heavisideStep` switching across $H(N, C) = C - 1 = 0$, and equivalence of trajectories away from and across the switching manifold.
   - Regular, boundary, and virtual equilibria ($P_{st}^-$ and $P_{st}^+$), sliding pseudo-equilibrium ($P_{ps}$), Jacobian matrices, exact eigenvalues, Routh–Hurwitz local asymptotic stability together with stable-node vs. degenerate-stable-node classifications (`jacobianMinus_eqMinus_node_classification`, `jacobianPlus_eqPlus_node_classification`), and the oscillatory parameter regime (`OscillationRegime`), verified on both the nondimensionalized Table 1 dimensional parameters (`physiologicalDimensionalParams_oscillationRegime`) and Table 2 parameters (`physiologicalParams`).
   - First and second directional Lie derivatives along the vector fields $F_1$ and $F_2$, tangential singularities $S_1 = (\beta/\alpha - 1, 1)$ and $S_2 = ((\beta+\gamma)/\alpha - 1, 1)$ (`OscillationRegime.doubleInvisibleTangencies`), and the complete three-case classification of the switching manifold $\Sigma$.

3. **Closed-Form Orbit Branches, Poincaré Map, and Limit Cycle (Section 3.3, Theorem 1)**:
   - Exact closed-form subsystem orbit trajectories $C^-(N)$ and $C^+(N)$ from initial condition $C(N_0) = 1$, verification of their governing ODEs, and proof of removable singularities as $N \to 0^+$ and $N \to \zeta^-$.
   - Separated integrating-factor potentials $\Phi_-$ and $\Phi_+$, continuity, strict piecewise monotonicity/antitonicity, and boundary divergence.
   - Construction and regularity of the Poincaré half-maps and return map on $[(\beta+\gamma)/\alpha - 1, \zeta]$, existence of a fixed point via the Intermediate Value Theorem, explicit global continuous periodic trajectory `limitCycleOrbit` on $\mathbb{R}$, minimality of the period, transversal crossings of $\Sigma_C$, canonical global Filippov solution and differential-inclusion satisfaction (`ODE.IsAutFilippovSol` and `ODE.IsDiffInclusionSol`), and instantiation at `physiologicalParams`.

4. **Boundary Equilibrium Bifurcations & Four-Regime Diagram (Section 3.4)**:
   - Non-degenerate boundary equilibrium bifurcations for $F_1$ at $\beta^* = \alpha$ and $F_2$ at $\beta^* = \alpha(\zeta + 1) - \gamma$ with exact transversality indices $1/\alpha$ and $1/(\alpha(\zeta+1))$.
   - Linearized boundary equilibrium bifurcation system (`bebLinN`, `bebLinM`, `bebLinC`, `bebLinD`, `bebLinE`), exact Fréchet/parameter derivative and jump-vector identifications (`bebLinN_fderiv_eq`, `bebLinM_deriv_eq`, `bebLinC_fderiv_eq`, `bebLinD_deriv_eq`, `bebLinE_sub_eq`), unique solvability, branch shift identifications (`linearizedRegularShift_bebLin_eq_eqMinus`, `linearizedPseudoShift_bebLin_eq_pseudoEq`), and the master eigenvalue–weight identity governing persistence ($\gamma < \alpha \zeta$) versus non-smooth fold ($\gamma > \alpha \zeta$).
   - Complete four-regime $(\beta, \gamma)$ equilibrium classification and instantiations at the four demonstration values $\gamma \in \{0.5, 0.6, 0.8, 1.0\}$.

### Scope Boundaries

- **Linearized vs. normal-form BEB reduction (Section 3.4)**: For the boundary equilibrium bifurcation analysis in Section 3.4, the formalization proves the exact non-degeneracy conditions, Jacobian and parameter derivative identifications, unique solvability and sign identities of the linearized bifurcation equations, and exact algebraic coexistence of regular and sliding pseudo-equilibria on $(0, \infty)$; external normal-form/center-manifold reduction for piecewise-smooth vector fields is not invoked.
- **Uncoupled constant-radius biochemical reduction**: Following the source preprint (which leaves the fully coupled nonlocal fluid–biochemical PDE–ODE system to future work), Section 2 formalizes the fluid-mechanical PDEs and benchmarks while Section 3 formalizes the constant-radius nonsmooth biochemical system.
- **Compiled source scope**: Only active compiled material in `main.tex` (`arXiv:2603.00779v1`) is formalized; commented-out draft notes in the source file are excluded.
- **Source formula notes**: Discrepancies (§§1–11) between printed intermediate formulas and exact mathematical identities are documented with compiling counterexamples and amended theorems in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean).

## Module Organization & Source Mapping

- [`Papers/arxiv-2603.00779.lean`](Papers/arxiv_2603_00779/): Umbrella module publicly re-exporting all ten submodules.
- [`Papers/arxiv-2603.00779/CylindricalFlow.lean`](Papers/arxiv_2603_00779/CylindricalFlow.lean): Sections 2.1–2.2 — cylindrical Navier–Stokes equations, boundary conditions, wall constitutive laws, and lubrication scaling.
- [`Papers/arxiv-2603.00779/FluidModel.lean`](Papers/arxiv_2603_00779/FluidModel.lean): Section 2.3 — leading-order Poiseuille solution, moving-boundary mass conservation, and fourth-order dispersive radius PDE and boundary conditions.
- [`Papers/arxiv-2603.00779/AveragedFlow.lean`](Papers/arxiv_2603_00779/AveragedFlow.lean): Sections 2.4–2.5 — cross-sectional averaging, Boussinesq shape factor, averaged flow systems, valve boundary conditions and shear-stress modeling equivalence, and lymphatic flow benchmarks.
- [`Papers/arxiv-2603.00779/BiochemicalModel.lean`](Papers/arxiv_2603_00779/BiochemicalModel.lean): Sections 3.1–3.2 — dimensional and dimensionless $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ ODEs, `heavisideStep` switching, nondimensionalization equivalences, parameter sets, and piecewise-smooth vector fields.
- [`Papers/arxiv-2603.00779/BiochemicalSystem.lean`](Papers/arxiv_2603_00779/BiochemicalSystem.lean): Sections 3.1–3.3 — Filippov switching regions, equilibria, pseudo-equilibrium, Routh–Hurwitz stability and node classifications, `OscillationRegime`, and Table 1 / Table 2 physiological verifications.
- [`Papers/arxiv-2603.00779/SwitchingManifold.lean`](Papers/arxiv_2603_00779/SwitchingManifold.lean): Sections 3.2–3.3 — first and second Lie derivatives, tangential singularities $S_1, S_2$, and three-case switching-manifold classification.
- [`Papers/arxiv-2603.00779/Bifurcations.lean`](Papers/arxiv_2603_00779/Bifurcations.lean): Section 3.4 — boundary equilibrium bifurcations, derivative and branch bridges, persistence vs. non-smooth fold, and the four-regime $(\beta, \gamma)$ diagram.
- [`Papers/arxiv-2603.00779/OrbitBranches.lean`](Papers/arxiv_2603_00779/OrbitBranches.lean): Section 3.3 — closed-form orbit flows $C^-$ and $C^+$, ODE satisfaction, removable boundary limits as $N \to 0^+$ and $N \to \zeta^-$, and separated potentials $\Phi_-, \Phi_+$.
- [`Papers/arxiv-2603.00779/LimitCycle.lean`](Papers/arxiv_2603_00779/LimitCycle.lean): Section 3.3 (Theorem 1) — Poincaré half-maps and return map, IVT fixed point, explicit global continuous periodic orbit `limitCycleOrbit` on $\mathbb{R}$, transversal crossings, `ODE.IsAutFilippovSol` / `ODE.IsDiffInclusionSol` proofs, and physiological instantiation.
- [`Papers/arxiv-2603.00779/ErrataWitnesses.lean`](Papers/arxiv_2603_00779/ErrataWitnesses.lean): Quantitative counterexample witnesses and repaired analytical identities for all compiled-source discrepancies (§§1–11).
