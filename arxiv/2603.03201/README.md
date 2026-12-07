# A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **arXiv:2603.03201v2** (*A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks*, by Simone Betteti, Giacomo Baggio, and Sandro Zampieri).

## Formalization Notes

The following minor typographical discrepancies appear in the compiled LaTeX source (`A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`, `arXiv:2603.03201v2`). Each item is documented below alongside its formal counterexample in `Papers/arxiv_2603_03201/SequentialTransitions.lean`:

1. **Cyclic shift reasoning matrix index notation (Section 3, line 255)**
   - **Compiled statement**: Defines the circulant reasoning matrix entrywise by $A_{\nu\mu} = \delta_{\nu+1,\nu}$.
   - **Note**: For $P \ge 2$ (and in particular $P = 2$), $\nu + 1 \ne \nu$ modulo $P$, so $\delta_{\nu+1,\nu} = 0$ identically and $M A M^\top = 0 \ne Q$. Consistent with Equations (8)–(9) ($Q = M A M^\top$) and Equations (21)–(22) ($A e^{(\nu)} = e^{(\nu+1)}$), the intended shift matrix has entries $A_{\nu\mu} = \delta_{\nu,\mu+1}$.
   - **Formalization & counterexample**: Formalized as `cyclicShiftMatrix` (`A_{i,j} = δ_{i, j+1}`); disproved for the literal formula in `Papers.arxiv_2603_03201.errata_cyclicMatrix_index_counterexample`.

2. **Exponent sign in the escape-time equation (Section 3.1, line 294)**
   - **Compiled statement**: States that $x^\star_\nu$ loses stability at $T^0_{\mathrm{escape}}$ satisfying $Z_0 e^{T^0_{\mathrm{escape}}} = 1$, immediately followed by $T^0_{\mathrm{escape}} = \log Z_0$.
   - **Note**: For $Z_0 > 1$, $Z_0 e^{\log Z_0} = Z_0^2 > 1 \ne 1$. The decay equation is $z_\nu(t) = Z_0 e^{-t}$, so the boundary condition is $Z_0 e^{-T^0_{\mathrm{escape}}} = 1$, matching Equation (25) in Appendix 5.2 (line 427).
   - **Formalization & counterexample**: Proved with the minus sign in `escapeTime_unique` (`SlowReasoning.lean`); disproved for the positive exponent in `Papers.arxiv_2603_03201.errata_escapeTime_sign_counterexample`.

3. **Subscript index in saturated equilibrium activation (Appendix 5.2, line 403)**
   - **Compiled statement**: Writes $\Psi(x^\star_\nu) = \psi(z_2^2)\xi^\nu$ for $x^\star_\nu = z_\nu^2 \xi^\nu$ with $z_\nu^2 > 1$.
   - **Note**: The scalar argument of $\psi$ is $z_\nu^2$ rather than $z_2^2$; when $\nu \ne 2$ and $z_2^2 < 1 < z_\nu^2$, $\psi(z_2^2) = z_2^2 \ne 1$.
   - **Formalization & counterexample**: Proved for general $\nu$ using $z_\nu^2 > 1$ in `slowDrive_at_memoryEquilibrium` (`SlowReasoning.lean`); disproved for $z_2^2$ in `Papers.arxiv_2603_03201.errata_subscript_z2_counterexample`.

4. **Asymptotic limit of the discrete map on the collapse branch (Section 3.1, Footnote 2, line 307)**
   - **Compiled statement**: States that for $1 < Z_0 < Z_-$, the discrete map $\mathcal{P}(Z) = Z/\kappa$ *"pushes $Z_\infty \to 1$, at which point the entire fast-slow system activity collapses to the origin."*
   - **Note**: Because $1$ is not a fixed point of $F_\kappa(Z) = \kappa(1 - 1/Z)$ ($F_\kappa(1) = 0 \ne 1$) and $F_\kappa$ has no fixed points in $[1, Z_-)$, any strictly decreasing trajectory starting in $(1, Z_-)$ cannot converge asymptotically to $1$; instead, it crosses into $(-\infty, 1]$ at a finite step $T \ge 1$ (where the next memory equilibrium fails to exist or loses isolated stability, matching lines 474–475 and 490–491 in Appendix 5.2). Moreover, iterating the raw rational map past $Z_T \le 1$ does not converge to $1$ (e.g., for $\kappa = 5$ and $Z_0 = 6/5$, $Z_1 = 5/6 < 1$ and $Z_t \to Z_+(5) > 3$).
   - **Formalization & counterexample**: Finite-time exit $Z_T \le 1$ is proved in `saliencyOrbit_collapse_of_lt_fixedMinus` (`SaliencyMapDynamics.lean`), and non-convergence to $1$ is proved in `not_tendsto_one_of_lt_fixedMinus` and `Papers.arxiv_2603_03201.errata_footnote2_limit_counterexample`.

## Source & Attribution

- **Title**: *A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks*
- **Author(s)**: Simone Betteti, Giacomo Baggio, Sandro Zampieri
- **Copyright**: Copyright © 2026 Simone Betteti, Giacomo Baggio, Sandro Zampieri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03201 (`arXiv:2603.03201v2`); arXiv cs.NE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, intermediate lemmas, and main results of `arXiv:2603.03201v2` (`A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`) are formalized in Lean 4 inside `namespace Papers.arxiv_2603_03201` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- Numerical simulation plots in Figures 2B–E and 3C–D are not simulated numerically, while the exact analytical parameter regimes illustrated in those figures (`κ = 3`, `κ = 4`, and `κ = 5`) and concrete orthogonal bipolar memory realizations (`walsh4`, `walsh2`) are proved formally.
- Four minor typographical discrepancies in the compiled preprint text are recorded with formal counterexamples in `## Formalization Notes`.

## Module Structure

1. [`Papers/arxiv_2603_03201/Defs.lean`](Papers/arxiv_2603_03201/Defs.lean) — Scalar and vector `HardTanh` activation (`hardTanh`, `hardTanhVec`), orthogonal bipolar memory predicate `IsOrthogonalBipolarMemories` (`ass: W`), normalized memory matrix `memoryMatrix` ($M$), input-modulated synaptic matrix `synapticMatrix` ($W(\alpha)$), cyclic shift reasoning matrix `cyclicShiftMatrix` ($A$), Kleinfeld transition matrix `transitionMatrix` ($Q$), IDP Hopfield vector field `idpField`, quasi-gradient energy functions `convexPotentialEnergy` and `idpEnergy` (`eq: ener`), and the discrete-time saliency map `saliencyStep` / `saliencyOrbit` (`eq:tmap`).
2. [`Papers/arxiv_2603_03201/RetrievalAndEnergy.lean`](Papers/arxiv_2603_03201/RetrievalAndEnergy.lean) — Matrix factorizations $W(\alpha) = M \operatorname{diag}(\alpha) M^\top$, $M^\top M = I_P$, symmetry, classical Hopfield recovery, $Q = M A M^\top$, quasi-gradient representation and Lyapunov energy dissipation along integral curves, algebraic/ODE reduction of the tripartite architecture (`eq: supfast`–`eq: slow`) to the two-timescale model (`eq: ttreas`), and expected orthogonality under uniform Rademacher memories.
3. [`Papers/arxiv_2603_03201/EquilibriaAndStability.lean`](Papers/arxiv_2603_03201/EquilibriaAndStability.lean) — Equilibrium existence and three-regime classification ($z_\nu^2 < 1$, $z_\nu^2 = 1$, $z_\nu^2 > 1$) for $x^\star_\nu = z_\nu^2 \xi^\nu$ under HardTanh (`eq: constr-z`), exteriority of $x^\star_\nu$ to the non-smooth hypercube boundary $\partial[-1, 1]^N$, exact Fréchet derivative $Df(x^\star_\nu) = -I$ (`eq: stab`), and local exponential stability on $B(x^\star_\nu, z_\nu^2 - 1)$.
4. [`Papers/arxiv_2603_03201/SlowReasoning.lean`](Papers/arxiv_2603_03201/SlowReasoning.lean) — Projection of saturated equilibria onto $\kappa e^{(\nu+1)}$, componentwise decoupling of the reduced slow ODE (`eq: z-comp2`), explicit closed-form Duhamel trajectories (`eq:z-evol`, `eq: scal-sal`), uniqueness of the escape time $T^0_{\mathrm{escape}} = \tau_z \log Z_0$, and evaluation of the next dominant saliency $Z_1 = \kappa(1 - 1/Z_0)$.
5. [`Papers/arxiv_2603_03201/SaliencyMapDynamics.lean`](Papers/arxiv_2603_03201/SaliencyMapDynamics.lean) — Fixed-point bifurcation of $Z_{t+1} = \kappa(1 - 1/Z_t)$ at $\kappa_{\mathrm{critical}} = 4$, increment factorization, monotone convergence to $Z_+ = (\kappa + \sqrt{\kappa^2 - 4\kappa})/2$ for $\kappa \ge 4$ and $Z_0 > Z_-$, asymptotic period $T^\infty_{\mathrm{escape}} = \tau_z \log Z_+$, and finite-time collapse to $\le 1$ when $0 < \kappa < 4$ or $1 < Z_0 < Z_-$.
6. [`Papers/arxiv_2603_03201/SequentialTransitions.lean`](Papers/arxiv_2603_03201/SequentialTransitions.lean) — End-to-end cyclic sequential transition theorems combining fast local stability, slow escape times, and discrete saliency convergence/collapse, concrete $N = 4, P = 4$ Walsh–Hadamard witnesses (`walsh4`), and formal counterexamples for the discrepancies in `## Formalization Notes`.
7. [`Papers/arxiv_2603_03201.lean`](Papers/arxiv_2603_03201/) — Umbrella module re-exporting the entire formalization.
