# Formalization of `arXiv:2606.29291v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`; zero `sorry`s and zero external axiom declarations) of Muhammad Jalil Ahmad,
Animikh Biswas, and Kathleen Hoffman, *A Data-Assimilation-Augmented Optimization Framework for
Parameter Estimation in Dynamical Systems* (`arXiv:2606.29291v1`, compiled from
`main.tex`, lines 1–3432 ending at `\end{document}`).

## Formalization Notes

The notes below record mathematical claims in the compiled source preprint
`main.tex` (`arXiv:2606.29291v1`, *A Data-Assimilation-Augmented
Optimization Framework for Parameter Estimation in Dynamical Systems* by Muhammad Jalil Ahmad,
Animikh Biswas, and Kathleen Hoffman) that do not hold as stated under the paper's standing
assumptions, together with compiling counterexamples on canonical carriers and proved repairs
in `Papers/arxiv_2606_29291/`.

---

### 1. Reverse Implication in Section 4.3, Theorem 4 (`main.tex` L1274–1351)

- **Compiled statement**: Theorem 4 considers a non-equilibrium trajectory
  $X(t) = (x(t), y(t), z(t))$ on the global attractor for true parameters
  $(\sigma^*, \rho^*, \beta^*)$ and a nudged trajectory $\tilde{X}(t)$ initialized at an
  arbitrary state, driven by $x(t)$ with fixed $\sigma^*$. It asserts for sufficiently large $\mu$
  and $T > 0$ that $C(\sigma^*, \rho, \beta) = 0 \iff (\rho, \beta) = (\rho^*, \beta^*)$.
- **Note**: The forward implication $C(\sigma^*, \rho, \beta) = 0 \implies (\rho, \beta) =
  (\rho^*, \beta^*)$ holds unconditionally (`eq_rho_beta_of_delayedCost_eq_zero`), whereas the
  reverse implication in `main.tex` L1350 cites asymptotic synchronization
  $\lim_{t \to \infty} \|\tilde{X}(t) - X(t)\| = 0$ to conclude $(\tilde{x}, \tilde{y}, \tilde{z})
  \equiv (x, y, z)$ on $[0, T]$ (or $[\tau, \tau + T]$). For any mismatched initial state
  $\tilde{X}(0) \neq X(0)$, backward uniqueness of the locally Lipschitz Lorenz ODE forces
  $\tilde{X}(t) \neq X(t)$ for all $t$, and non-zero $\tilde{x}(t) - x(t)$ on $[0, T]$ yields
  $C(\sigma^*, \rho^*, \beta^*) > 0$ for every $\mu \ge 0$, $\tau \ge 0$, and $T > 0$.
- **Counterexample**: `exists_counterexample_thm4_mismatched_init` in
  `Papers/arxiv_2606_29291/PostTransient.lean` constructs a non-equilibrium complete trajectory $X$
  on `lorenzGlobalAttractor` at $\theta^* = (10, 30, 8/3)$ and $\tilde{x}_0 = X(0) + (1, 0, 0) \neq
  X(0)$ such that `0 < lorenzDelayedCost` holds for every $\mu \ge 0$, $\tau \ge 0$, and $T > 0$.
- **Repairs**:
  - `delayedCost_eq_zero_iff_eq_rho_beta_of_eq_init` (`PostTransient.lean`): exact biconditional
    when $\tilde{X}(0) = X(0)$.
  - `delayedCost_determiningTrajectory_eq_zero_iff_eq_rho_beta` (`PostTransient.lean`): exact
    biconditional on $[\tau, \tau + T]$ when $\tilde{X}$ is the entire-line bounded determining
    trajectory `nudgedDeterminingTrajectory`.
  - `lorenzPostTransientCost_trueParam_eq_zero` (`AsymptoticRecovery.lean`): vanishing in the
    post-transient limit $C_{\mathrm{lim}}(\theta^*) = 0$ even for arbitrary $\tilde{X}(0)$.

---

### 2. Exponential Factor on Parameter Mismatch in Section 4.3, Proposition 5(i), Eq. (32) (`main.tex` L1393–1399 and L1436–1465)

- **Compiled statement**: Proposition 5(i), Eq. (32), writes
  $$C(\theta) \le e^{-2\gamma\tau} \left(2\mathfrak{K} + \frac{\|h\|^2}{2\gamma}\right)
  \left(\frac{1 - e^{-2\gamma T}}{2\gamma T}\right), \qquad h = \theta - \theta^*,$$
  and its proof in `main.tex` L1440–1447 asserts $|x(t) - \tilde{x}(t;\theta)|^2 \le e^{-2\gamma t}
  (2\mathfrak{K} + \|h\|^2 / (2\gamma))$.
- **Note**: In Theorem 1(i), Eq. (16), the exponential factor
  $e^{-2\gamma t}$ multiplies only the initial-state synchronization term $\|X(0) - \tilde{X}(0)\|^2$,
  not the steady-state parameter-mismatch term $(C_{\mathfrak{K}} / \gamma) \|h\|^2$. Multiplying
  $\|h\|^2$ by $e^{-2\gamma\tau}$ would force $\lim_{\tau \to \infty} C(\theta) = 0$ for every
  trial parameter $\theta \neq \theta^*$, contradicting parameter sensitivity. (Line L1395 also
  writes $2\mathfrak{K}$ where Theorem 1(i), Eq. (16), carries $\|X(0) - \tilde{X}(0)\|^2$.)
- **Counterexample**: `exists_counterexample_prop5_cest` in
  `Papers/arxiv_2606_29291/PostTransient.lean` takes $\theta^* = (10, 30, 8/3)$ and the steady
  attractor solution $X(t) \equiv \mathrm{lorenzEquilPos}(\theta^*)$ inside `closedBall 0 K`; for
  every neighborhood radius $r > 0$, it picks a trial parameter $\theta = (10, 30 - \delta, 8/3)
  \in B(\theta^*, r) \setminus \{\theta^*\}$ and, for every admissible $\mu >
  \mathrm{lorenzMuThreshold}\,K\,\theta$ and $T > 0$, constructs an equilibrium $\tilde{x}_0 \in
  \mathrm{closedBall}\,0\,K$ of the nudged system whose constant trajectory has $C(\theta) =
  (\tilde{x}_{0,0} - x^*_0)^2 > 0$ independent of $\tau$, strictly exceeding both the literal
  $(2\mathfrak{K} + \dots)$ bound of Eq. (32) (`main.tex` L1395) and its $\|X(0) - \tilde{X}(0)\|^2$ variant
  for sufficiently large $\tau \ge 0$.
- **Formalization**: `lorenzDelayedCost_le_exp_add_mismatch` (`PostTransient.lean`) proves the sharp
  bound obtained by integrating Theorem 1(i), Eq. (16), over $[\tau, \tau + T]$:
  $$C(\theta) \le \|X(0) - \tilde{X}(0)\|^2 e^{-2\gamma\tau} \frac{1 - e^{-2\gamma T}}{2\gamma T}
  + \frac{C_{\mathfrak{K}}}{\gamma} \|\theta - \theta^*\|^2.$$

---

### 3. Window-Length Normalization in Section 4.3 / Appendix A.1, Proposition 6(ii) (`main.tex` L1719–1748 and L3352–3418)

- **Compiled statement**: Section 4.3 (`main.tex` L1358–1361) defines the window norm using the
  normalized Lebesgue measure $dt / T$,
  $$\|f\|_{L^2(\tau,\tau+T)}^2 := \frac{1}{T} \int_{\tau}^{\tau+T} |f(t)|^2\,dt,$$
  so that $C(\theta) = \|\mathcal{F}(\theta)\|_{L^2(\tau,\tau+T)}^2$. Proposition 6(ii)
  (`main.tex` L1719–1748) and its proof (`main.tex` L3352–3418) then define the Gram matrix
  $G_{\tau,T}$ via the unnormalized inner product $\langle f, g\rangle_{\tau,T}:=
  \int_{\tau}^{\tau+T} f(t) g(t)\,dt$ and conclude
  $$\|D\mathcal{F}(\theta^*)h\|_{L^2(\tau,\tau+T)} \ge \sqrt{\lambda_{\min}(G_{\tau,T})}\,
  \|h\|_{\mathbb{R}^3}.$$
- **Note**: With $G_{\tau,T}$ defined using $dt$ and $\|D\mathcal{F}(\theta^*)h\|_{L^2(\tau,\tau+T)}$
  defined using $dt / T$, the quadratic-form identity is
  $\|D\mathcal{F}(\theta^*)h\|_{L^2(\tau,\tau+T)}^2 = \frac{1}{T} h^\top G_{\tau,T} h$, so the
  sharp coercivity constant is $\sqrt{\lambda_{\min}(G_{\tau,T}) / T}$ rather than
  $\sqrt{\lambda_{\min}(G_{\tau,T})}$ whenever $T > 1$.
- **Counterexample**: `exists_counterexample_unnormalized_gram_lower_bound` in
  `Papers/arxiv_2606_29291/SensitivityGram.lean` instantiates $\theta^* = (10, 30, 8/3)$,
  $x_0 = (1, 2, 1)$, $\tau = 1$, and $T = 4$, proves $G_{1,4}$ is positive definite, and takes a
  unit eigenvector $h$ for $\lambda_{\min}(G_{1,4})$ satisfying
  $\|D\mathcal{F}(\theta^*)h\|_{L^2(1,5)} = \frac{1}{2}\sqrt{\lambda_{\min}(G_{1,4})}\, \|h\| <
  \sqrt{\lambda_{\min}(G_{1,4})}\, \|h\|$.
- **Formalization**: `sq_l2WindowNorm_fderiv_obsMismatchPath_eq`, `norm_fderiv_obsMismatch_ge_of_posDef`,
  and `unnormalized_norm_fderiv_obsMismatch_ge_of_posDef` in `SensitivityGram.lean`, together with
  `liminf_fderiv_obsMismatch_ge_of_minEigenvalue` in `PostTransientStability.lean`, prove both the
  exact $1 / \sqrt{T}$-normalized bound for $\| \cdot \|_{L^2(\tau,\tau+T)}$ and the unnormalized
  bound for $\sqrt{T}\,\| \cdot \|_{L^2(\tau,\tau+T)}$.

## Source & Attribution

- **Title**: *A Data-Assimilation-Augmented Optimization Framework for Parameter Estimation in Dynamical Systems*
- **Author(s)**: Muhammad Jalil Ahmad, Animikh Biswas, Kathleen Hoffman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.29291 (`arXiv:2606.29291v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization establishes every mathematical definition, lemma, proposition, theorem, and
analytical corollary in `arXiv:2606.29291v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the abstract error guarantee for Algorithm 1
and Section 5 analytical witnesses/counterexamples:

- **Sections 2–3 (`Identifiability.lean`)**: Parameterized ODE output maps, local/global
  structural identifiability and non-identifiability (Definitions 1–3), the Wu et al.
  multi-time-point implicit-function-theorem rank criterion, inverse-map stability, practical
  identifiability via average relative error (ARE), orthogonal-projection feedback nudging,
  determining linear operators (Definition 4), and general time-delayed cost functionals.
- **Section 4.1 (`Defs.lean`, `Synchronization.lean`, `YNudgedFlow.lean`, `DeterminingMap.lean`)**:
  Lorenz-63 system, equilibria, Hopf threshold, absorbing ball, semigroup and global attractor,
  `x`-nudged Lorenz system, Theorem 1(i)–(iii) exponential synchronization under parameter mismatch,
  exact synchronization on the global attractor, `x`-component determining observer property,
  `μ`-independent absorbing bounds, global forward existence/uniqueness, `L^∞` Lipschitz
  stability, entire-line determining map `Φ_{θ̃,μ}`, `y`-only nudging global forward flow
  (`yNudgedLorenzGlobalSol`), unconditional exponential synchronization, `y`-component determining
  observer (`lorenzObsY`), and chaotic-regime witness (Remark 1), and `z`-only non-synchronization
  counterexample (Section 5.2).
- **Section 4.2 & Section 5.1 (`WellPosedness.lean`, `LorenzIOIndependence.lean`,
  `PartialObservation.lean`)**: Full-state data-to-parameter Lipschitz well-posedness
  (Theorem 2), non-identifiability on degenerate trajectories (`0`, `±√(β(ρ-1))` equilibria,
  `z`-axis trajectories), Lemma 1 (`lorenz_z_not_const_of_not_equilibrium`), real-analytic
  dichotomy away from equilibria and the `z`-axis, third-order `x`-observation input-output
  equation (`LorenzInOut`) and its differential-algebraic linear independence, and quantitative
  partial-observation (`x`-only) inverse Lipschitz parameter stability (Theorem 3).
- **Section 4.3 & Appendix A.1 (`NudgedSmoothness.lean`, `SensitivityGram.lean`,
  `PostTransient.lean`, `AsymptoticRecovery.lean`, `PostTransientStability.lean`)**: Lemma 2
  well-posedness and `C¹` parameter dependence of the nudged Lorenz trajectory map, Proposition 6
  sensitivity ODEs and Gram matrix coercivity (with repaired `1 / √T` normalization), Theorem 4
  fixed-`σ*` minimizer uniqueness (with repaired reverse implication and counterexample),
  Proposition 5(i)–(ii) quantitative time-delayed stability (with repaired cost bound and
  counterexample), Theorem 7(i)–(iii) post-transient zero cost, sharp multiplicative-noise bound,
  and uniform parameter recovery, Remark 2 Gram-eigenvalue criterion, Algorithm 1 error bound, and
  Section 5 chaotic-regime witness at `(σ*, ρ*, β*) = (10, 30, 8/3)`.

*Empirical computations outside scope*: Numerical simulation tables, Monte Carlo / Sobol
sensitivity plots, Nelder–Mead / PSO / SA runtime benchmarks, and empirical ARE numbers in
Section 5–6 (`main.tex` Tables 1–6 and Figures 1–10) are numerical experiments rather than
mathematical theorems and are not reproduced as floating-point runs, while the underlying ARE
definitions, input-output equation `LorenzInOut`, `z`-only counterexample, and parameter-regime
witnesses are formalized. See `## Formalization Notes` for formalization notes in
`arXiv:2606.29291v1` and their proved repairs.

## Module Inventory

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_29291` | Root export | Re-exports all 13 modules |
| `Identifiability.lean` | §§2.1–2.3, §§3.1–3.2 | `IsStructurallyLocallyIdentifiable`, `IsDeterminingLinearOperator`, `avgRelativeError` |
| `Defs.lean` | §4, §5, App. A | `lorenzField`, `lorenzGlobalAttractor`, `nudgedLorenzField`, `lorenzDelayedCost`, `lorenzPostTransientCost` |
| `Synchronization.lean` | §4.1 (Thm 1(i)–(ii), Rem 1), §5.2 | `norm_sq_sub_le_exp_add_mismatch`, `isDeterminingObserver_lorenzObsX`, `not_isDeterminingObserver_lorenzObsZ` |
| `YNudgedFlow.lean` | §4.1 (Rem 1) | `yNudgedLorenzGlobalSol`, `isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol`, `norm_sub_yNudgedLorenzGlobalSol_le_exp`, `isDeterminingObserver_lorenzObsY` |
| `DeterminingMap.lean` | §4.1 (Thm 1(iii)) | `nudgedLorenzGlobalSol`, `norm_sub_nudged_le_sup_of_bounded_entire`, `nudgedDeterminingTrajectory` |
| `WellPosedness.lean` | §4.2 (Thm 2), §5.1 | `norm_sub_le_lorenzFullObsLipConst_mul_c1BdNorm`, `lorenzInputOutputResidual_eq_zero_of_hasDerivAt` |
| `NudgedSmoothness.lean` | App. A.1 (Lem 2, Prop 6(i)) | `contDiffOn_nudgedLorenzPath_admissibleOpen`, `hasDerivWithinAt_fderiv_nudgedLorenzPath` |
| `SensitivityGram.lean` | §4.3, App. A.1 (Prop 6(ii)) | `nudgedSensitivityGramMatrix`, `norm_fderiv_obsMismatch_ge_of_posDef`, `posDef_nudgedSensitivityGramMatrix_of_init_nonDegenerate` |
| `PostTransient.lean` | §4.3 (Thm 4, Prop 5) | `eq_rho_beta_of_delayedCost_eq_zero`, `lorenzDelayedCost_le_exp_add_mismatch`, `norm_param_sub_le_of_obsMismatch_coercive` |
| `LorenzIOIndependence.lean` | §4.2, §5.1 | `eq_zero_of_lorenz_inputOutput_comb` |
| `PartialObservation.lean` | §4.2 (Thm 3) | `exists_pos_norm_param_sub_le_sup_obsX`, `exists_chaotic_partialObs_wellPosed_witness` |
| `AsymptoticRecovery.lean` | §4.3 (Thm 7(i)–(ii)) | `lorenzPostTransientCost_trueParam_eq_zero`, `lorenzPostTransientCost_noisy_le_lorenzMismatchConst` |
| `PostTransientStability.lean` | §3.2 (Alg 1), §4.3 (Thm 7(iii), Rem 2), §5 | `lorenzPostTransientCost_param_sub_le_of_uniform`, `liminf_fderiv_obsMismatch_ge_of_minEigenvalue`, `exists_chaotic_asymptotic_recovery_witness` |
