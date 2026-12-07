# A Time-Varying Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion Problems and Its Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, theorems, corollaries, and illustrative problem instantiations in `arXiv:2610.05142`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2610.05142`), together with formal counterexamples and amended statements.

### 1. Section 4 Theorem 3: Undefined Threshold $q$ and Undisturbed Gain Integrals

- **Source location**: `main.tex`, Section 4, Theorem 3, lines 902–943.
- **Note**: In the statement of Theorem 3 (`main.tex`, lines 904–919), the hypothesis
  $$\min\left\{\frac{1 - \aleph}{(1 + \aleph)^{1 - \lambda_1}}\phi_1(s),\; (1 - \aleph)^{\lambda_2}\phi_2(s)\right\} > q$$
  leaves the constant $q$ undefined (without requiring $\delta \le q$ so that the effective gains $\tilde{\phi}_1(s) = \frac{1 - \aleph}{(1 + \aleph)^{1 - \lambda_1}}\phi_1(s) - \delta$ and $\tilde{\phi}_2(s) = (1 - \aleph)^{\lambda_2}\phi_2(s) - \delta$ remain strictly positive), and states the improper-integral reachability conditions
  $$\frac{1}{m_2(\vartheta_2 - 1)} < \int_{s_0}^{+\infty} \phi_2(\varkappa)\,d\varkappa, \qquad \mathcal{F}_1 \circ \mathcal{F}_2^{-1}\!\left(\frac{1}{m_2(\vartheta_2 - 1)}\right) + \frac{1}{m_1(1 - \vartheta_1)} < \int_{s_0}^{+\infty} \phi_1(\varkappa)\,d\varkappa$$
  in terms of the undisturbed gains $\phi_1, \phi_2$ and $m_1, m_2$ rather than the disturbance-adjusted effective gains $\tilde{\phi}_1, \tilde{\phi}_2$ and weights $\tilde{m}_1 = 2^{\vartheta_1}$, $\tilde{m}_2 = 2^{\vartheta_2}$ used in the proof (`main.tex`, lines 1034–1046).
- **Counterexample (`Papers/arxiv_2610_05142/DisturbanceAndExamples.lean`)**: `Papers.arxiv_2610_05142.exists_counterexample_unadjusted_disturbed_reachability` constructs an explicit instance on $H = \mathbb{R}$ with $\mathcal{P}(w) = \{0\}$, $\mathcal{Q}(w) = w / 2$, $\mu = 1$ ($\Psi(w) = w / 2$, $w^* = 0$, $\aleph = 1 / 2$), $\lambda_1 = 1 / 2$, $\lambda_2 = 2$, $\delta = 1$, $q = 1 / 16 > 0$, $\mathcal{D}(w) = (7 / 8) w$ (satisfying Assumption 2), $\phi_1(s) = 1 / 4$, and $\phi_2(s) = 1 / 2$. Every inequality in Theorem 3 holds, yet there exists a nonzero equilibrium $w_{\mathrm{eq}} \in [1 / 4, 10]$ whose constant forward trajectory never converges to $0$, giving a counterexample to fixed-time stability.
- **Formalized statement**: `Papers.arxiv_2610_05142.disturbedFxTTVCNDM_fixedTimeStable` (and `effective_gains_pos_of_min_gt`) requires $\delta \le q$ (ensuring $\tilde{\phi}_1(s), \tilde{\phi}_2(s) > 0$ on $[s_0, +\infty)$) and imposes the improper-integral reachability conditions on the effective gains $\tilde{\phi}_1, \tilde{\phi}_2$ with weights $\tilde{m}_1 = 2^{\vartheta_1}$ and $\tilde{m}_2 = 2^{\vartheta_2}$, establishing fixed-time stability with settling-time bound `lyapunovSettlingBound φ₁_eff φ₂_eff s₀ (2 ^ ϑ₁) (2 ^ ϑ₂) ϑ₁ ϑ₂`.

### 2. Section 4 Assumption 2: Equilibrium Preservation `D(w*) = 0`

- **Source location**: `main.tex`, Section 4, Assumption 2, lines 890–899.
- **Note**: Assumption 2 states $\|\mathcal{D}(w)\| < \delta \|w - \overline{\mathfrak{w}}^*\|$ for $w \neq \overline{\mathfrak{w}}^*$ without explicitly stating $\mathcal{D}(\overline{\mathfrak{w}}^*) = 0$ or assuming continuity of $\mathcal{D}$ at $\overline{\mathfrak{w}}^*$. Without $\mathcal{D}(\overline{\mathfrak{w}}^*) = 0$, $\overline{\mathfrak{w}}^*$ need not be an equilibrium of the disturbed system. Accordingly, `Papers.arxiv_2610_05142.IsDisturbanceBounded` explicitly includes `D wStar = 0` in addition to `0 < δ` and `∀ w ≠ wStar, ‖D w‖ < δ * ‖w - wStar‖`.

### 3. Minor Notation Clarifications

- **Equation (10) second numerator (`main.tex`, line 525)**: The display for $\theta(w, s)$ repeats $\phi_1(s)$ in the numerator of the second term, whereas Equations (11), (18), and (25) (`main.tex`, lines 533, 698, 885) write $\phi_2(s)$. `Papers.arxiv_2610_05142.fxtGainCoeff` uses $\phi_2(s)$.
- **Remark 4(ii) reduction parameters (`main.tex`, lines 547–554)**: The remark describes the specialization to the constant-gain linear model $\dot{w}(s) = -\sigma(w(s) - \Psi(w(s)))$ via "$b_2 = 0$ and $\phi_1(s)$ is a constant function", corresponding to setting the second gain to $0$ ($\phi_2 \equiv 0$) and the first exponent to $\lambda_1 = 1$. Both identities are formalized in `fxtTVCNDM_eq_const_linear` and `fxtTVCNDM_eq_nominalTVCNDM_const`.
- **Lower integration limit in Theorems 2 and 3 (`main.tex`, lines 670–672, 931, 938)**: The displays for $\mathcal{F}_1(s), \mathcal{F}_2(s)$ write $\int_0^s$, while the reachability hypotheses (`main.tex`, lines 643, 654, 912, 918) and proof (`main.tex`, lines 771–773) anchor the integrals at the initial time $s_0$. The formalization consistently uses `gainPrimitive _ s₀ s`.

## Source & Attribution

- **Title**: *A Time-Varying Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion Problems and Its Applications*
- **Author(s)**: Vajahat Karim Khan
- **Copyright**: Copyright © 2026 Vajahat Karim Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05142v1 (`arXiv:2610.05142v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations reside in `namespace Papers.arxiv_2610_05142` and are proved under standard Lean axioms with zero `sorry`s, building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for Hilbert spaces, extended-real convex subdifferentials, and generalized monotone operators:

- **Sections 2–4**: Generalized $\Pi_{\mathcal{P}}$-monotone and maximal $\Pi_{\mathcal{P}}$-monotone operators, generalized resolvent properties, forward-backward contractions, unique solvability of $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$, nonautonomous fixed-time Lyapunov comparison, nominal and fixed-time time-varying coefficient-based neurodynamic models (TVCNDMs), global forward existence and uniqueness, fixed-time convergence with explicit settling-time bounds across four gain families, and disturbance robustness (including a genuine-carrier counterexample and amended bound for Section 4 Theorem 3; see `## Formalization Notes`).
- **Section 5**: Formalization of the two finite-dimensional Euclidean problem instances in Section 5—the quadratic/monotone inclusion on $\mathbb{R}^8$ ($\mathcal{P} = 2I$, $\mathcal{Q}(w) = M^\top M w$, sinusoidal and constant gains) and the $\ell_1$-regularized quadratic optimization problem on $\mathbb{R}^2$ with exact unique minimizer $w^* = (14/25, -37/50)^\top$. Empirical ODE trajectory plots in Figures 1–3 (whose `.eps` files are not included in the source archive) are numerical visualizations and are not part of the formal theorem statements.

## Module Map

- `Papers/arxiv-2610.05142.lean`: Root export module re-exporting all four paper modules.
- `Papers/arxiv-2610.05142/Preliminaries.lean`: Section 2.1 convex-analytic and generalized monotone-operator preliminaries, generalized resolvent properties, forward-backward contractions, and unique inclusion solvability.
- `Papers/arxiv-2610.05142/LyapunovComparison.lean`: Section 2.2 nonautonomous stability definitions, bi-exponent time-varying fixed-time Lyapunov comparison principle, and closed-form gain primitives.
- `Papers/arxiv-2610.05142/NominalAndFxTFlow.lean`: Section 3 nominal and fixed-time TVCNDMs, equilibrium equivalences, global forward well-posedness, fixed-time convergence, and settling-time corollaries.
- `Papers/arxiv-2610.05142/DisturbanceAndExamples.lean`: Section 4 disturbed TVCNDM, Theorem 3 counterexample and repaired robustness theorem, and Section 5 concrete Euclidean instantiations.

## Main Formalized Results

| Source Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2610_05142`) | Summary |
|:--- |:--- |:--- |
| Section 2.1 (Lemma 1) | `generalized_resolvent_properties`, `effectiveDomain_setResolvent_eq_univ_iff_isMaximalPiMonotone` | Single-valuedness, $(1 + \mu\Pi_{\mathcal{P}})$-cocoercivity, and full-domain maximality equivalence for $\mathscr{R}_{\mu\mathcal{P}}$ |
| Section 2.1 (Lemma 2) | `IsMaximalPiMonotone.isInclusionSolution_iff_fbOp_eq` | Equivalence between $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ and $\mathscr{R}_{\mu\mathcal{P}}(w^* - \mu\mathcal{Q}(w^*)) = w^*$ |
| Section 2.1 (Assumption 1, Lemma 3, Theorem 1) | `IsStandingAssumption`, `exists_contraction_fbOp`, `existsUnique_inclusionSolution`, `uniqueInclusionSolution` | Forward-backward contraction, six residual bounds, and unique solvability across all parameter regimes |
| Section 2.2 (Definition 4, Lemma 4) | `IsLyapunovStableAt`, `IsFiniteTimeStableAt`, `IsFixedTimeStableAt`, `fixedTime_lyapunov_comparison` | Nonautonomous stability predicates and bi-exponent time-varying Lyapunov settling-time comparison |
| Section 3 (Eq. (8), Proposition 1) | `nominalTVCNDM`, `isInclusionSolution_iff_isEquilibriumAfter_nominalTVCNDM` | Nominal TVCNDM and equilibrium equivalence with inclusion solutions |
| Section 3.1 (Eq. (9), Propositions 2–3) | `fxtTVCNDM`, `fxtTVCNDM_eq_unitDir`, `isEquilibriumAfter_fxtTVCNDM_iff_nominalTVCNDM`, `isInclusionSolution_iff_isEquilibriumAfter_fxtTVCNDM` | Fixed-time TVCNDM, unit-direction form, model reductions, and equilibrium equivalences |
| Section 3.2 (Remark 5, Proposition 4) | `inner_sub_fbOp_ge_of_contraction`, `existsUnique_forwardTrajectory_fxtTVCNDM_of_contraction`, `existsUnique_forwardTrajectory_fxtTVCNDM_of_finiteDimensional` | Residual inner-product coercivity and global forward existence and uniqueness |
| Section 3.2 (Theorem 2, Corollary 1) | `fxtTVCNDM_fixedTimeStable`, `fxtTVCNDM_fixedTimeStable_const`, `fxtTVCNDM_fixedTimeStable_harmonic`, `fxtTVCNDM_fixedTimeStable_const_harmonic`, `fxtTVCNDM_fixedTimeStable_power` | Global fixed-time convergence and closed-form settling bounds (20)–(23) |
| Section 4 (Eq. (24), Assumption 2, Theorem 3) | `disturbedFxTTVCNDM`, `IsDisturbanceBounded`, `exists_counterexample_unadjusted_disturbed_reachability`, `disturbedFxTTVCNDM_fixedTimeStable` | Bounded-disturbance TVCNDM, counterexample to unadjusted gain integrals, and repaired fixed-time robustness |
| Section 5 (Sections 5.1–5.2) | `ex1_concrete_standingAssumption_and_solution`, `ex1_const_gain_settlingBound`, `ex2_isStandingAssumption`, `ex2_uniqueInclusionSolution_eq`, `ex2_isMinOn_ex2WStar` | Concrete verification on $\mathbb{R}^8$ ($\mathcal{P} = 2I$, $\mathcal{Q}(w) = M^\top M w$) and $\mathbb{R}^2$ ($\ell_1$-regularized quadratic optimization) |
