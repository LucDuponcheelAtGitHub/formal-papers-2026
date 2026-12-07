# Formalization of `arXiv:2609.13310v1` (`Polymerase-mediated quasispecies dynamics`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mathematical results in **Turner, Crespo, Morales, Elena, and
Sardanyes (2026)**, `arXiv:2609.13310v1`, inside `namespace Papers.arxiv_2609_13310`, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and robustness of τ-tipping*
- **Author(s)**: Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes
- **Copyright**: Copyright © 2026 Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13310 (`arXiv:2609.13310v1`); arXiv q-bio.PE, math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all compiled analytical definitions, local and global Picard--Lindelöf /
method-of-steps well-posedness (`IsFullODESolution`, `IsCompODESolution`, `IsFullDDESolution`,
`IsCompDDESolution`), equilibrium formulas, domain/hyperplane invariance results (Propositions 1
and 5, Remark 1, and $x_0 = 0$ / $\mathcal{D}$ / $\tilde{\mathcal{D}}$ invariance),
admissibility criteria (Propositions 2, 3, and 6 with Appendices A.1, A.2, and B; Propositions 3
and 6 generalize the printed statements by omitting the mathematically redundant hypotheses
$k_1 r_1 \le k_0$ and $\gamma < 1$, which remain verified in the joint non-vacuity checks
`zone5Point_admissible` and `fig6b_admissible`), Jacobian spectral analysis and nonlinear local
asymptotic stability of extinction (ODE and DDE, with closed-form non-constant DDE trajectory
witnesses from constant non-equilibrium and non-differentiable initial histories), transverse
eigenvalue stability shifts at mutant-only equilibria, periodic-orbit exclusions (Proposition 4
and Corollary 1), and the full-to-complementation model reduction ($k_1 = 0$, $p_1 = 0$) **under
standard Lean axioms**. Numerical Runge--Kutta simulations, phase portraits, and bifurcation plots
(Figs. 1--8) are outside the scope of the analytical theorems, with the exact Table 1 (Zones 1--6)
and Figure 6a/6b parameter benchmarks checked symbolically.

## Formalization Notes

Three minor statement discrepancies in `Turner_et_al_JMB.tex`
(`arXiv:2609.13310v1`) are accompanied by formal counterexamples, joint non-vacuity witnesses, and
repaired statements under standard Lean axioms inside `namespace Papers.arxiv_2609_13310`:

1. **Coexistence equilibrium $x_{1(4,5)}$ sign discrepancy (`Turner_et_al_JMB.tex:212`)**:
   - **Compiled statement**: In Section 3.1.1 (`Turner_et_al_JMB.tex:212`), the printed formula for
     the mutant genome coordinate of $\mathbf{x}_4^*$ and $\mathbf{x}_5^*$ reads
     $$x_{1(4,5)} = \frac{\mu\bigl[\alpha(\delta + \varepsilon) - \beta(\delta - \varepsilon / r_1) \pm \sqrt{(\delta(\alpha - \beta) + \varepsilon(\alpha - \beta / r_1))^2 - 4\delta\varepsilon^2(2\gamma - 1)(\alpha - \beta)}\bigr]}{(4\gamma - 2)(\mu - 1)(\alpha - \beta)},$$
     with $-\beta(\delta - \varepsilon / r_1)$ in place of $-\beta(\delta + \varepsilon / r_1)$
     (matching sign variants also appear in Appendix A.2, `Turner_et_al_JMB.tex:1154–1156, 1162, 1209`).
   - **Counterexample & repair**: Under all standing parameter assumptions ($\omega \in \Omega$,
     $\mu \le 2 - 1/\gamma$, and nonnegative discriminant), `Papers.arxiv_2609_13310.fullVectorField_fullEq4Printed_ne_zero`,
     `Papers.arxiv_2609_13310.fullVectorField_fullEq5Printed_ne_zero`, and the concrete Zone 5
     witness `Papers.arxiv_2609_13310.zone5Point_printed_not_equilibrium` (paired with joint
     Proposition 3 admissibility `Papers.arxiv_2609_13310.zone5Point_admissible`) show that the
     printed formula is not an equilibrium. Replacing $-\beta(\delta - \varepsilon / r_1)$ with
     $-\beta(\delta + \varepsilon / r_1)$ yields `Papers.arxiv_2609_13310.fullEq4` and
     `Papers.arxiv_2609_13310.fullEq5`, verified to vanish under `fullVectorField`
     (`fullVectorField_fullEq4_eq_zero`, `fullVectorField_fullEq5_eq_zero`), complete the
     five-equilibrium classification on $\mathcal{D}$ (`eq_fullEq1_to_fullEq5_of_mem_fullDomain`),
     and satisfy Proposition 3 (`prop3_fullEq4_and_fullEq5_mem_fullDomain`).

2. **Table 1 Zone 6 classification of $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ (`Turner_et_al_JMB.tex:337, 352`)**:
   - **Compiled statement**: In Table 1 (`Turner_et_al_JMB.tex:337, 352`),
     for Zone 6 ($\gamma = 0.95$, $\mu = 0.8$, with $r_0 = 1$, $r_1 = 0.7$, $k_0 = 0.6$, $k_1 = 0.5$,
     $\varepsilon = \varepsilon_p = 0.1$), both mutant-only equilibria $\mathbf{x}_2^*$ and
     $\mathbf{x}_3^*$ are marked $\notin \mathcal{D},\ \in \mathbb{C}$.
   - **Counterexample & clarification**: At `Papers.arxiv_2609_13310.zone6Point ∈ paramDomainOmega`,
     `Papers.arxiv_2609_13310.zone6Point_regime` proves $\mathrm{fullEq23Disc}(\mathrm{zone6Point}) = 57/160000 > 0$,
     so $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ are real steady states
     (`fullVectorField_fullEq2_eq_zero`, `fullVectorField_fullEq3_eq_zero`) in
     $\mathbb{R}^4 \setminus \mathcal{D}$ ($x_{12}^* < 0$, $p_{12}^* > 1$ and $x_{13}^* < 0$,
     $p_{13}^* > 1$), whereas the coexistence discriminant for $\mathbf{x}_{4,5}^*$ is strictly
     negative ($-198999/100000000 < 0$).

3. **Corollary 1 literal wording (`Turner_et_al_JMB.tex:901–903`)**:
   - **Compiled statement**: Corollary 1 (`Turner_et_al_JMB.tex:901–903`) states that for any
     $T > 0$, the DVG complementation system in Section 3.3 (with $\tau = 0$ and $\varepsilon_p = \varepsilon$)
     "does not admit any $T$-periodic solution with initial conditions in the region $\tilde{\mathcal{D}}$",
     omitting the qualifier "nonconstant" present in the preceding sentence (line 900) and in
     Proposition 4 (`Turner_et_al_JMB.tex:517`).
   - **Counterexample & repair**: Under all standing parameter assumptions and for every $T > 0$,
     the constant extinction trajectory $t \mapsto \mathbf{x}_1^* = (0, 0, 0) \in \tilde{\mathcal{D}}$
     is a $T$-periodic solution on $[0, \infty)$ and $\mathbb{R}$
     (`compEq1_isCompODESolution_periodic`, `compEq1_isCompODESolution_periodic_univ`,
     `not_no_periodic_compODESolution_literal`, `not_no_periodic_compODESolution_literal_univ`). The
     intended nonconstant exclusion ($\forall t,\ \mathbf{x}(t) = \mathbf{x}(0)$) is proved in
     `Papers.arxiv_2609_13310.corollary1_no_nonconstant_periodic_compODESolution` and
     `Papers.arxiv_2609_13310.corollary1_no_nonconstant_periodic_compODESolution_univ`.

## Modules

| Module | Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2609_13310/Defs.lean) | Secs. 2.1--2.2, 3.1.1, 3.3 (full model, DVG complementation model, $\mathcal{D}$, $\mathcal{A}$, $\Omega$, $\tilde{\mathcal{D}}$) | `fullDomain`, `invariantSetA`, `paramDomainOmega`, `fullModelRHS`, `IsFullDDESolution`, `IsFullODESolution`, `compDomain`, `compModelRHS`, `IsCompDDESolution`, `IsCompODESolution`, `embedCompToFull` |
| [MutantEquilibria.lean](Papers/arxiv_2609_13310/MutantEquilibria.lean) | Secs. 3.1.1--3.1.2, Prop. 2, App. A.1, Table 1 Zones 3 & 4 | `fullEq1`, `fullEq2`, `fullEq3`, `eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero`, `prop2_fullEq2_and_fullEq3_mem_fullDomain`, `fullJacobianEq1`, `charpoly_fullJacobianEq1`, `hasEigenvalue_fderiv_fullVectorField_fullEq1_iff`, `fullEq23_transverse_eigenvalue_eq`, `zone3Point_mutant_stability`, `zone4Point_mutant_instability` |
| [CoexistenceEquilibria.lean](Papers/arxiv_2609_13310/CoexistenceEquilibria.lean) | Sec. 3.1.1 ($\mathbf{x}_{4,5}^*$), Prop. 3, App. A.2, Table 1 Zone 5 | `fullEq4`, `fullEq5`, `eq_fullEq1_to_fullEq5_of_mem_fullDomain`, `prop3_fullEq4_and_fullEq5_mem_fullDomain`, `zone5Point_admissible`, `fullVectorField_fullEq4Printed_ne_zero`, `fullVectorField_fullEq5Printed_ne_zero`, `zone5Point_printed_not_equilibrium` |
| [DelayedInvariance.lean](Papers/arxiv_2609_13310/DelayedInvariance.lean) | Sec. 3.1.1 ($x_0 = 0$, $\mathcal{D}$, Prop. 1); Sec. 3.2 (Prop. 5, Remark 1) | `isFullDDESolution_const_iff`, `mem_fullDomain_of_isFullDDESolution`, `mem_fullDomain_of_isFullODESolution`, `prop5_invariantSetA_dde`, `prop1_invariantSetA_ode`, `invariantLinearForm_eq_zero_of_isFullODESolution`, `x0_eq_zero_of_isFullDDESolution`, `x0_eq_zero_of_isFullODESolution`, `prop5_invariantSetA_dde_const_history_witness`, `prop5_invariantSetA_dde_nondiff_history_witness` |
| [NoPeriodicOrbits.lean](Papers/arxiv_2609_13310/NoPeriodicOrbits.lean) | Sec. 3.1.3, Prop. 4 | `planarReducedField`, `dulacWeight`, `dulacDivergence_planarReduced`, `eq_const_of_periodic_planarReduced`, `no_nonconstant_periodic_fullODESolution_of_k1_nonneg`, `prop4_no_nonconstant_periodic_fullODESolution` |
| [ComplementationEquilibria.lean](Papers/arxiv_2609_13310/ComplementationEquilibria.lean) | Sec. 3.3 (complementation equilibria), Prop. 6, App. B, Fig. 6a/6b | `isCompDDESolution_iff_embedCompToFull`, `isCompODESolution_iff_embedCompToFull`, `compEq1`, `compEq2`, `compEq3`, `eq_compEq1_of_gamma_le_threshold`, `eq_compEq1_or_compEq2_or_compEq3_of_mem_compDomain`, `prop6_compEq2_and_compEq3_mem_compDomain`, `fig6a_unique`, `fig6b_admissible` |
| [NonlinearStability.lean](Papers/arxiv_2609_13310/NonlinearStability.lean) | Sec. 3.1.2 (nonlinear LAS of $\mathbf{x}_1^*$, transverse eigenvalue at $\mathbf{x}_{2,3}^*$), Table 1 Zones 1, 2, 6 | `fullEq1Lyapunov`, `fullEq1_nonlinear_las_dde`, `fullEq1_nonlinear_las_ode`, `fullEq1_nonlinear_las_dde_const_history_witness`, `hasEigenvalue_fderiv_fullVectorField_fullEq2_transverse`, `hasEigenvalue_fderiv_fullVectorField_fullEq3_transverse`, `no_coexistence_equilibrium_of_transcritical`, `zone1Point_regime`, `zone2Point_regime`, `zone6Point_regime` |
| [ComplementationPeriodic.lean](Papers/arxiv_2609_13310/ComplementationPeriodic.lean) | Sec. 3.3 ($\tilde{\mathcal{D}}$ invariance, $x_0 = 0$ invariance), Corollary 1 | `mem_compDomain_of_isCompDDESolution`, `mem_compDomain_of_isCompODESolution`, `x0_eq_zero_of_isCompDDESolution`, `x0_eq_zero_of_isCompODESolution`, `compDDESolution_const_history_witness`, `corollary1_no_nonconstant_periodic_compODESolution`, `not_no_periodic_compODESolution_literal`, `not_no_periodic_compODESolution_literal_univ` |
| [ODEWellPosedness.lean](Papers/arxiv_2609_13310/ODEWellPosedness.lean) | Secs. 2.1--2.2, 3.1.1, 3.3 (Cauchy--Lipschitz ODE well-posedness) | `exists_local_isFullODESolution`, `eqOn_of_isFullODESolution_Icc`, `exists_isFullODESolution_Ici_zero`, `existsUnique_isFullODESolution_Ici_zero`, `exists_local_isCompODESolution`, `exists_isCompODESolution_Ici_zero`, `existsUnique_isCompODESolution_Ici_zero` |
| [DDEWellPosedness.lean](Papers/arxiv_2609_13310/DDEWellPosedness.lean) | Secs. 2.1--2.2, 3.2 (Prop. 5), 3.3 (method-of-steps DDE well-posedness) | `exists_nonautonomous_fullModel_Icc`, `exists_isFullDDESolution_Ici_zero`, `eqOn_of_isFullDDESolution_Ici_zero`, `prop5_semiflow_invariantSetA_dde`, `exists_isCompDDESolution_Ici_zero`, `eqOn_of_isCompDDESolution_Ici_zero` |
