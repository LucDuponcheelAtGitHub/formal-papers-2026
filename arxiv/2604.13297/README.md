# Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Binh Nguyen, Nam T. Nguyen, and Truong X. Nghiem**,
*"Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems"*,
`arXiv:2604.13297v1` (2026).

## Formalization Notes

The notes below record statement clarifications, repairs, and counterexamples identified while
formalizing **Binh Nguyen, Nam T. Nguyen, and Truong X. Nghiem**,
*"Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems"*,
`arXiv:2604.13297v1` (2026). Note that the LaTeX source (`main.tex`, lines 35–37) configures
`lemma` and `proposition` to share the `theorem` counter, so after Lemmas 1–2,
the results in Section IV are **Theorem 3**, **Proposition 4**, and **Proposition 5**.

---

### 1. Lemma 1 and Lemma 2

- **Compiled source location (`arXiv:2604.13297v1`)**:
  - `3-Data-drivenModelReduction.tex`, Lemma 1 (lines 23–26):
    > *"Let $H : \mathbb{R}^n \to \mathbb{R}$ be continuously differentiable. If $\mathbf{x}_{\mathrm{eq}}$ is a strict minimum of $H$, then there exists $\varepsilon > 0$ such that $\mathbf{x}_{\mathrm{eq}}$ is the unique solution of $\nabla_{\mathbf{x}} H(\mathbf{x}) = \mathbf{0}$ in $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$."*
  - `7-Appendix.tex`, Appendix Subsection A (lines 2–37), especially lines 32–35:
    > *"since $\phi(t) - \phi(0) \ge \alpha(t\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$, the function $\phi(t)$ must increase strictly away from $0$ as $t$ increases, and therefore it cannot return to a critical point at $t = 1$ unless $\mathbf{x} = \mathbf{x}_{\mathrm{eq}}$."*
  - `3-Data-drivenModelReduction.tex`, Lemma 2 (lines 34–40) and
    `7-Appendix.tex`, Appendix Subsection B (lines 57–60), which invokes Lemma 1
    and propagates $R(\mathbf{x}_{\mathrm{eq}}) \succ 0$ to $R(\mathbf{x}) \succ 0$ on a
    punctured ball $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus \{\mathbf{x}_{\mathrm{eq}}\}$.

- **Mathematical explanation**:
  - For a general continuously differentiable ($C^1$) function $H : \mathbb{R}^n \to \mathbb{R}$, a
    strict local minimum at $\mathbf{x}_{\mathrm{eq}}$ guarantees
    $\nabla_{\mathbf{x}} H(\mathbf{x}_{\mathrm{eq}}) = \mathbf{0}$ (by Fermat's theorem) and the
    class-$\mathcal{K}$ lower bound $H(\mathbf{x}) - H(\mathbf{x}_{\mathrm{eq}}) \ge
    \alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$ of Definition 3 and Equation (5),
    which suffices to prove **Part 1 of Lemma 2** (Lyapunov stability of $\mathbf{x}_{\mathrm{eq}}$)
    unconditionally.
  - However, the pointwise lower bound $\phi(t) - \phi(0) \ge \alpha(t\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$
    along $\boldsymbol{\ell}(t) = \mathbf{x}_{\mathrm{eq}} + t(\mathbf{x} - \mathbf{x}_{\mathrm{eq}})$
    does not imply $\phi'(t) = \langle \nabla_{\mathbf{x}} H(\boldsymbol{\ell}(t)), \mathbf{x} - \mathbf{x}_{\mathrm{eq}} \rangle > 0$
    for $t \in (0, 1]$: a $C^1$ function can strictly dominate $\|x\|_2^4$ while having oscillatory
    critical points accumulating at $\mathbf{x}_{\mathrm{eq}}$. Consequently, **Part 2 of Lemma 2**
    cannot derive an isolated critical point from a strict local minimum alone and requires the
    isolated critical-point hypothesis explicitly (which Theorem 3 and Proposition 4 prove
    unconditionally for the paper's neural Hamiltonians).
  - Furthermore, **Part 2 of Lemma 2** (asymptotic stability when $R(\mathbf{x}_{\mathrm{eq}}) \succ 0$)
    implicitly assumes continuity of $R$ at $\mathbf{x}_{\mathrm{eq}}$ (`ContinuousAt S.R x_eq`) so
    that $R(\mathbf{x}_{\mathrm{eq}}) \succ 0$ extends to a neighborhood (`7-Appendix.tex`, line 58).
    Without continuity of $R$ at $\mathbf{x}_{\mathrm{eq}}$, a PHS with $H(\mathbf{x}) = \|\mathbf{x}\|_2^2$,
    $J = 0$, $R(\mathbf{0}) = 1 \succ 0$, and $R(\mathbf{x}) = 0$ for $\mathbf{x} \neq \mathbf{0}$
    admits nonzero stationary trajectories in every neighborhood of $\mathbf{0}$.

- **Compiling Lean 4 counterexamples (`Papers/arxiv_2604_13297/LocalStability.lean`)**:
  - `oscStrictMinHamiltonian`: on `EuclideanSpace ℝ (Fin 1)` with $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$,
    $$H(x) = \begin{cases} 0, & x_0 = 0, \\ x_0^4 \bigl(2 + \sin(1 / x_0)\bigr), & x_0 \neq 0, \end{cases}$$
    satisfies `contDiff_oscStrictMinHamiltonian` ($C^1$), `norm_pow_four_le_oscStrictMinHamiltonian`
    ($H(x) \ge \|x\|_2^4$), `isStrictLocalMin_oscStrictMinHamiltonian`, and
    `not_forall_unique_gradient_eq_zero_of_isStrictLocalMin` (nonzero critical points in every
    ball $\mathcal{B}(\mathbf{0}, \varepsilon)$).
  - `not_isAsymptoticallyStable_of_nonisolated_critical_point`: proves that Part 2 of Lemma 2 fails
    without the isolated critical-point hypothesis even when $R(\mathbf{x}) \equiv 1 \succ 0$ is
    constant and continuous everywhere (taking $H = \mathrm{oscStrictMinHamiltonian}$, $J = 0$).
  - `not_isAsymptoticallyStable_of_discontinuous_R`: proves that Part 2 of Lemma 2 fails without
    `ContinuousAt S.R x_eq`, even for $H(\mathbf{x}) = \|\mathbf{x}\|_2^2$ with an isolated critical
    point.

- **Amended statements proved in Lean 4 (`Papers/arxiv_2604_13297/LocalStability.lean`)**:
  - `unique_gradient_eq_zero_of_radial_pos` and `exists_unique_gradient_eq_zero_of_radial_pos`:
    under $\langle \nabla_{\mathbf{x}} H(\mathbf{x}), \mathbf{x} - \mathbf{x}_{\mathrm{eq}} \rangle > 0$
    on $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus \{\mathbf{x}_{\mathrm{eq}}\}$,
    $\mathbf{x}_{\mathrm{eq}}$ is the unique critical point in $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$.
  - `PortHamiltonianSystem.isLyapunovStable_of_isStrictLocalMin`: **Lemma 2, Part 1** proved
    unconditionally from `Differentiable ℝ S.H` and `IsStrictLocalMin S.H x_eq`.
  - `PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`: **Lemma 2, Part 2**
    proved under `ContDiff ℝ 1 S.H`, `IsStrictLocalMin S.H x_eq`, an isolated critical-point
    neighborhood, `ContinuousAt S.R x_eq`, and `(S.R x_eq).PosDef`.

---

### 2. Theorem 3 and Proposition 4 (`4-Analysis.tex:28-35`)

- **Compiled source location (`arXiv:2604.13297v1`)**:
  - `4-Analysis.tex`, Theorem 3 (lines 7–24) and Proposition 4 (lines 28–35).

- **Mathematical explanation and Lean 4 formalization (`Papers/arxiv_2604_13297/StabilityAnalysis.lean`)**:
  - For the paper's single-equilibrium neural Hamiltonian $\hat{H}$ (Equation (6)) and
    multi-equilibrium neural Hamiltonian $\hat{H}_{\mathrm{mul}}$ (Equation (15)) with $C^1$ strictly
    positive $\mathbf{NN}_H$, `exists_puncturedBall_gradient_neuralHamiltonian_ne_zero` and
    `exists_puncturedBall_gradient_multiNeuralHamiltonian_ne_zero` unconditionally prove that each
    prescribed equilibrium has an isolated critical-point neighborhood.
  - Thus **Part 1** (Lyapunov stability) of Theorem 3 (`isLyapunovStable_of_neuralHamiltonian`,
    `isLyapunovStable_learnedPHS_neuralHamiltonian`) and Proposition 4
    (`isLyapunovStable_of_multiNeuralHamiltonian`, `isLyapunovStable_learnedPHS_multiNeuralHamiltonian`)
    hold unconditionally as stated.
  - **Part 2** (local asymptotic stability) inherits the tacit regularity requirement
    `ContinuousAt S.R x_eq` (or `ContinuousAt (fun x ↦ dissipativeParam (T_R x)) x_eq`) from
    Lemma 2 (`7-Appendix.tex`, line 58): `isAsymptoticallyStable_of_neuralHamiltonian_of_posDef`
    and `isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef` include this continuity
    hypothesis, and `not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R` proves
    that Theorem 3 Part 2 fails without it even for the learned neural Hamiltonian architecture.

---

### 3. Proposition 5 (`4-Analysis.tex:67-88`)

- **Compiled source location (`arXiv:2604.13297v1`)**:
  - `4-Analysis.tex`, lines 67–88, especially Proposition 5 (lines 69–71):
    > *"Let us consider $\mathcal{H}_{\mathcal{R}} \subseteq \mathcal{R}$ being the largest level set of $\hat{H}$ in $\mathcal{R}$. ... If the learned PH model (13) has an asymptotically stable equilibrium at $\mathbf{x}_{\mathrm{eq}}$, $\mathcal{H}_{\mathcal{R}}$ is a forward invariant set such that all solutions $\mathbf{x}(t)$ of (13) starting from $\mathcal{H}_{\mathcal{R}}$ will asymptotically converge to $\mathbf{x}_{\mathrm{eq}}$."*

- **Mathematical explanation**:
  - Because the inequality in Equation (18) defining $\mathcal{R}$ is strict and $h'(\sigma_b) = 0$ forces $\beta(\Delta\mathbf{x}) = 0$ on the boundary sphere $\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 = b$, $\mathcal{R}$ is an open strict subset of $\Omega_b$ (`roaRegion_subset_ball`, `isOpen_roaRegion` in `Papers/arxiv_2604_13297/ROABound.lean`). Hence the set $\{c \ge 0 \mid \mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R}\}$ is a half-open interval $[0, c_*)$ for $c_* = \min_{\Omega_b \setminus \mathcal{R}} \hat{H} > 0$ and has **no** greatest element (`not_exists_greatest_roaSublevelSet`).
  - Instead, the maximal sublevel region $\mathcal{H}_{\mathcal{R}} = \bigcup \{ \mathcal{H}_{\mathcal{R}}(c) \mid \mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \}$ (`roaMaxSublevelSet`) is well-defined and forward invariant (`mem_roaMaxSublevelSet_of_autonomousTrajectory`), and every compact sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R}$ automatically lies in $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, r)$ for some $r < b$ (`exists_r_lt_of_roaSublevelSet_subset_roaRegion`) and is forward invariant (`mem_roaSublevelSet_of_autonomousTrajectory`). Moreover, `exists_pos_roaSublevelSet_subset_roaRegion` establishes the existence of nontrivial $c > 0$ sublevel sets inside $\mathcal{R}$, and `unique_gradient_eq_zero_on_roaSublevelSet` proves that $\mathbf{x}_{\mathrm{eq}}$ is the unique critical point of $\hat{H}$ in $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \cap \mathrm{int}(\Omega_b)$.
  - However, local asymptotic stability of $\mathbf{x}_{\mathrm{eq}}$ alone only guarantees $R(\mathbf{x}) \succ 0$ on a small neighborhood of $\mathbf{x}_{\mathrm{eq}}$, not across the entire sublevel region $\mathcal{H}_{\mathcal{R}}$ or sublevel set $\mathcal{H}_{\mathcal{R}}(c)$. If $R(\mathbf{x}_0) = 0$ at some $\mathbf{x}_0 \in \mathcal{H}_{\mathcal{R}}(c) \setminus \{\mathbf{x}_{\mathrm{eq}}\}$ and $J(\mathbf{x}_0) = 0$, then the constant curve $\mathbf{x}(t) \equiv \mathbf{x}_0$ is a forward autonomous trajectory inside $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{H}_{\mathcal{R}}$ that never converges to $\mathbf{x}_{\mathrm{eq}}$.

- **Counterexamples and repaired statements (`Papers/arxiv_2604_13297/StabilityAnalysis.lean`)**:
  - `not_propROA_without_posDef_on_roaSublevelSet` and `not_propROA_maxSublevelSet_without_posDef`: exhibit a $C^1$ learned PHS on $\mathbb{R}^1$ with $\mathbf{NN}_H \equiv 1$, $T_J = 0$, and $C^1$ factor $T_R(x) = 1 - h(\sigma(\|x\|))$ (vanishing for $\|x\| \ge 1/10$), such that `S.IsAsymptoticallyStable 0` holds, `ContinuousOn S.R (Metric.closedBall 0 1)` holds, $\mathbf{x}_0 = 1/2 \in \mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{H}_{\mathcal{R}}$, and $t \mapsto \mathbf{x}_0$ is a non-convergent trajectory.
  - `tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet`: proves forward invariance and asymptotic convergence on the maximal sublevel region $\mathcal{H}_{\mathcal{R}}$ (`roaMaxSublevelSet`) under `ContinuousOn S.R (Metric.closedBall x_eq b)` and `∀ y ∈ roaMaxSublevelSet nnH c_L d b δ x_eq, (S.R y).PosDef`.
  - `tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset` (and `tendsto_autonomousTrajectory_of_mem_roaSublevelSet`): proves the corresponding result for any compact sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R}$ under `ContinuousOn S.R (Metric.closedBall x_eq b)` and `∀ y ∈ roaSublevelSet nnH d b δ x_eq c, (S.R y).PosDef` (from which `S.IsAsymptoticallyStable x_eq` also follows for $c \ge 0$, as verified by `isAsymptoticallyStable_of_roaSublevelSet_posDef`).
  - `propROA_exampleLearnedTodaPHS_witness`: non-vacuity witness instantiating Proposition 5 on the 10-dimensional Toda lattice learned PHS model.

---

### 4. Section V-A: Critical Point Uniqueness of the Toda Lattice Hamiltonian (`5-NumericalResults.tex:44`)

- **Compiled source location (`arXiv:2604.13297v1`)**:
  - `5-NumericalResults.tex`, lines 39–44:
    > *"Accordingly, $\left(\frac{\partial H}{\partial \mathbf{x}}\right)^\top = [e^{q_1 - q_2} - 1 + \epsilon \sin(q_1), e^{q_2 - q_3} - e^{q_1 - q_2}, \dots, e^{q_\ell} - e^{q_{\ell-1} - q_\ell}, \mathbf{p}^\top] = \mathbf{0}$ if and only if $\mathbf{p} = \mathbf{0}$ and $\mathbf{q} = \mathbf{0}$, thus the Toda lattice system has only one stable equilibrium at $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$."*

- **Mathematical clarification and Lean 4 theorems (`Papers/arxiv_2604_13297/CaseStudies.lean`)**:
  - In `CaseStudies.lean`, `gradient_todaHamiltonian` verifies the exact gradient formula.
  - Uniqueness of the critical point $\mathbf{x} = \mathbf{0}$ holds unconditionally on the strip $|q_0| \le \pi$ for all $\epsilon \ge 0$ (`todaGradientVec_eq_zero_iff`, `gradient_todaHamiltonian_eq_zero_iff_of_abs_le_pi`), and holds globally on $\mathbb{R}^{2(\ell+1)}$ whenever $0 \le \epsilon \le 1 - e^{-\pi / (\ell + 1)}$ (`todaGradientVec_eq_zero_iff_of_le`, `gradient_todaHamiltonian_eq_zero_iff_of_le`).
  - For $\epsilon \ge 1$, however, the equation $e^c - 1 + \epsilon \sin((\ell + 1)c) = 0$ admits negative roots $c \in (-\frac{3\pi}{2(\ell+1)}, -\frac{\pi}{2(\ell+1)})$, yielding nonzero equilibria (`exists_ne_zero_todaGradientVec_eq_zero`, `exists_ne_zero_gradient_todaHamiltonian_eq_zero`, `exists_ne_zero_equilibrium_todaPHS`, and `not_forall_unique_gradient_todaHamiltonian_eq_zero`).

---

### 5. Section V-B: Double Pendulum Potential Energy Shift (`5-NumericalResults.tex:144-161`)

- **Compiled source location (`arXiv:2604_13297v1`)**:
  - `5-NumericalResults.tex`, lines 143–175 (`H(\mathbf{x}) = \frac{1}{2}\mathbf{p}^\top M^{-1}(\mathbf{q})\mathbf{p} + V(\mathbf{q})` with $V(\mathbf{q}) = -(m_1 + m_2) g l_1 \cos\theta_1 - m_2 g l_2 \cos\theta_2$), vs. `2-ProblemStatement.tex`, line 17 (Equation (1), $H : \mathbb{R}^n \to \mathbb{R}_{\ge 0}$).

- **Mathematical clarification and Lean 4 theorems (`Papers/arxiv_2604_13297/CaseStudies.lean`)**:
  - At every downward equilibrium $\mathbf{x}_{\mathrm{eq}}(n_z, m_z) = [2n_z\pi, 2m_z\pi, 0, 0]^\top$, the literal unshifted Hamiltonian `doublePendulumUnshiftedHamiltonian` evaluates to $V(0, 0) = -(m_1 + m_2) g l_1 - m_2 g l_2 < 0$ (`doublePendulumUnshiftedHamiltonian_at_equilibrium`, `doublePendulumUnshiftedHamiltonian_at_equilibrium_neg`), violating the standing nonnegativity requirement $H \ge 0$ of Equation (1).
  - Shifting by the equilibrium constant $-V(0, 0)$ gives `doublePendulumHamiltonian` ($H(\mathbf{x}) = H_{\mathrm{raw}}(\mathbf{x}) - V(0, 0) \ge 0$, `doublePendulumHamiltonian_nonneg`), which preserves the gradient everywhere (`gradient_doublePendulumHamiltonian_eq_unshifted`) and therefore yields the identical autonomous PHS dynamics in `doublePendulumPHS` (`isLyapunovStable_doublePendulumPHS`).

## Source & Attribution

- **Title**: *Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems*
- **Author(s)**: Binh Nguyen, Nam T. Nguyen, Truong X. Nghiem
- **Copyright**: Copyright © 2026 Binh Nguyen, Nam T. Nguyen, Truong X. Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13297 (`arXiv:2604.13297v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and analytical case-study models of
`arXiv:2604.13297v1` are formalized in `namespace Papers.arxiv_2604_13297` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical ODE simulation plots
in Section V are empirical benchmarks; the underlying mathematical port-Hamiltonian systems (the
$\ell$-particle nonlinear Toda lattice and the autonomous double pendulum), their Hamiltonian
positivity, mass-matrix positive definiteness, equilibrium lattices, and Lyapunov stability are
formalized in full in `Papers/arxiv_2604_13297/CaseStudies.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2604.13297v1`) | Lean 4 Module | Formalized Content |
|:--- |:--- |:--- |
| Section II (`2-ProblemStatement.tex`), Equations (1)–(4), Definitions 1–2, Assumption 1; Section III-C (`3-Data-drivenModelReduction.tex`), Equations (13)–(14) | `Papers/arxiv_2604_13297/Defs.lean` | Skew-symmetric ($J = T_J - T_J^\top$) and dissipative ($R = T_R T_R^\top \succeq 0$) matrix parameterizations, nonlinear PHS structure `PortHamiltonianSystem`, controlled/autonomous vector fields, energy dissipation identity $\dot{H}(\mathbf{x}) = -\nabla H(\mathbf{x})^\top R(\mathbf{x})\nabla H(\mathbf{x}) + \mathbf{u}^\top \mathbf{y}$, `IsEquilibrium`, forward-trajectory `IsLyapunovStable` and `IsAsymptoticallyStable`, `learnedPHS`, and `trainingLoss`. |
| Section III-A (`3-Data-drivenModelReduction.tex`), Definition 3, Equation (5), Lemmas 1–2; Appendices A–B (`7-Appendix.tex`) | `Papers/arxiv_2604_13297/LocalStability.lean` | Strict local minima `IsStrictLocalMin`, class-$\mathcal{K}$ functions `IsClassK`, the equivalence `isStrictLocalMin_iff_exists_classK` (Definition 3), Fermat's stationary condition, Lemma 1 (`unique_gradient_eq_zero_of_radial_pos` and 1D $C^1$ counterexample `oscStrictMinHamiltonian`), Lemma 2 (`isLyapunovStable_of_isStrictLocalMin`, `isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`), counterexamples `not_isAsymptoticallyStable_of_nonisolated_critical_point` and `not_isAsymptoticallyStable_of_discontinuous_R`, and 2D witness `isAsymptoticallyStable_quadraticPHS_witness`. |
| Section III-B & III-D (`3-Data-drivenModelReduction.tex`), Equations (6)–(12) & (15)–(17), Remarks 1–2 | `Papers/arxiv_2604_13297/NeuralHamiltonian.lean` | Smooth distance proxy $\sigma_\delta(z) = \sqrt{z^2 + \delta^2} - \delta$ (`smoothDist`, `smoothNormDist`), Remark 1 bound, $d$-differentiable step polynomial `stepPoly` and piecewise function `smoothStep` (`contDiff_smoothStep : ContDiff ℝ d (smoothStep d σ_b)`, Equation (10)), exact derivative identity $P_d'(u) = (d+1)\binom{2d+1}{d}u^d(1-u)^d$, step ratio $g(\sigma)$ (`stepRatio`, Equation (12)), single-equilibrium neural Hamiltonian `neuralHamiltonian` (Equations (6) & (11)), Remark 2 relaxation `relaxedNeuralHamiltonian`, and multi-equilibrium neural Hamiltonian `multiNeuralHamiltonian` (Equations (15) & (17)) with local reduction on disjoint active balls $\Omega_{b_i}$. |
| Section IV (`4-Analysis.tex`), Smooth Neural Network, Equation (18), $\beta(\Delta\mathbf{x})$, $\mathcal{R}$, and Critical-Point Uniqueness | `Papers/arxiv_2604_13297/ROABound.lean` | Multilayer smooth perceptron `SmoothMLP`, supremum norm `supNorm`, threshold $\beta(\Delta\mathbf{x})$ (`roaBeta`) and region $\mathcal{R}$ (`roaRegion`, Equation (18)), limit $\beta(\Delta\mathbf{x}) \to +\infty$ as $\Delta\mathbf{x} \to \mathbf{0}$, $\mathbf{x}_{\mathrm{eq}} \in \mathrm{int}(\mathcal{R})$, `roaRegion_subset_ball` ($\mathcal{R} \subseteq B(\mathbf{x}_{\mathrm{eq}}, b)$), `isOpen_roaRegion` (`IsOpen` $\mathcal{R}$), and critical-point uniqueness `gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion` on $\mathcal{R} \cap B(\mathbf{x}_{\mathrm{eq}}, b)$. |
| Section IV (`4-Analysis.tex`), Theorem 3, Propositions 4–5 | `Papers/arxiv_2604_13297/StabilityAnalysis.lean` | Theorem 3 (`isLyapunovStable_of_neuralHamiltonian`, `isAsymptoticallyStable_of_neuralHamiltonian_of_posDef`, `not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R`), Proposition 4 (`isLyapunovStable_of_multiNeuralHamiltonian`, `isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef`), and Proposition 5 (`exists_pos_roaSublevelSet_subset_roaRegion`, `not_exists_greatest_roaSublevelSet`, `roaMaxSublevelSet`, `mem_roaMaxSublevelSet_of_autonomousTrajectory`, `tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet`, `tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset`, `tendsto_autonomousTrajectory_of_mem_roaSublevelSet`, `isAsymptoticallyStable_of_roaSublevelSet_posDef`, `not_propROA_without_posDef_on_roaSublevelSet`, `not_propROA_maxSublevelSet_without_posDef`, `propROA_exampleLearnedTodaPHS_witness`). |
| Section V (`5-NumericalResults.tex`), Subsections V-A & V-B | `Papers/arxiv_2604_13297/CaseStudies.lean` | Nonlinear $\ell$-particle Toda lattice PHS (`todaHamiltonian`, `todaPHS`, `isLyapunovStable_todaPHS_zero`, `gradient_todaHamiltonian`, `todaGradientVec_eq_zero_iff`, `gradient_todaHamiltonian_eq_zero_iff_of_le`, `exists_ne_zero_equilibrium_todaPHS`) and autonomous double pendulum PHS (`DoublePendulum`, `doublePendulumMassMatrix`, `det_doublePendulumMassMatrix_pos`, literal `doublePendulumUnshiftedHamiltonian`, `doublePendulumUnshiftedHamiltonian_at_equilibrium_neg`, shifted `doublePendulumHamiltonian`, `doublePendulumHamiltonian_nonneg`, `gradient_doublePendulumHamiltonian_eq_unshifted`, `doublePendulumPHS`, `isLyapunovStable_doublePendulumPHS`, `pairwise_disjoint_closedBall_doublePendulumEquilibrium`, `pairwise_disjoint_nineDoublePendulumEquilibria`). |
