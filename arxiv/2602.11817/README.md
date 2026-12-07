# Third-Order Dynamical Systems for Generalized Inverse Mixed Variational Inequality Problems (`arXiv:2602.11817v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Nam Van Tran's preprint *Third-Order Dynamical Systems for Generalized Inverse Mixed Variational Inequality Problems* (`arXiv:2602.11817v1`, staged source `third-order_GIMVIPs_-_v3.tex`).

## Formalization Notes

All notes below are recorded against `arXiv:2602.11817v1` (staged LaTeX source `third-order_GIMVIPs_-_v3.tex`, lines 1–1202). Each entry pairs the exact compiled source location with a verified Lean 4 counterexample on genuine Hilbert-space carriers and the sharp amended statement formalized under standard Lean axioms.

---

### 1. Cost-Difference Term in Lemma 2.4(i)

* **Source location**: Section 2.1, Lemma 2.4(i) (line 271 of `third-order_GIMVIPs_-_v3.tex`):
  $$\langle w - P_{\Omega}^{\gamma h}(w),\, P_{\Omega}^{\gamma h}(w) - v \rangle \ge 0 \quad \forall w \in H,\; v \in \Omega.$$
* **Note**: This inequality holds when $h \equiv 0$ (the classical metric projection onto $\Omega$), or more generally when $h(v) \le h(P_{\Omega}^{\gamma h}(w))$, as noted in part (iii) of the same lemma. For an arbitrary proper, convex, lower semicontinuous function $h : \Omega \to \mathbb{R} \cup \{+\infty\}$, the characterization in Lemma 2.4(iii) yields
  $$\langle w - P_{\Omega}^{\gamma h}(w),\, P_{\Omega}^{\gamma h}(w) - v \rangle + \gamma \big(h(v) - h(P_{\Omega}^{\gamma h}(w))\big) \ge 0.$$
  Without the term $\gamma (h(v) - h(P_{\Omega}^{\gamma h}(w)))$, the inequality fails.
* **Lean counterexample (`Papers/arxiv_2602_11817/Operators.lean`)**: `Papers.arxiv_2602_11817.not_inner_sub_genProj_nonneg_example` takes $H = \mathbb{R}$, $\Omega = \mathbb{R}$, $h(x) = x$, $\gamma = 1$, $w = 0$, $v = 0$, giving $P_{\Omega}^{\gamma h}(0) = -1$ and $\langle 0 - (-1),\, -1 - 0 \rangle = -1 < 0$.
* **Sharp formalized versions**:
  * `Papers.arxiv_2602_11817.genProj_inner_add_sub_nonneg` proves the full inequality with $+\,\gamma\,(h(v) - h(P_{\Omega}^{\gamma h}(w)))$.
  * `Papers.arxiv_2602_11817.genProj_inner_nonneg_of_le` and `Papers.arxiv_2602_11817.genProj_zero_inner_nonneg` recover the unmodified inner-product inequality when $h(v) \le h(P_{\Omega}^{\gamma h}(w))$ (in particular when $h \equiv 0$).

---

### 2. Modulus Constant `c` and Domain of Strong Monotonicity in Lemma 2.9 & Assumption 1

* **Source location**: Section 2.3, Lemma 2.9 (line 347 and eq. (6) at line 357) and Section 3, Assumption 1 (line 469 and eq. (11) at line 476; eq. (6) and eq. (11) share a duplicated LaTeX label in the source and are distinguished here by their compiled equation numbers), defining
  $$c := \lambda + \gamma\zeta - \frac{\eta^2}{2} - \frac{\gamma^2 \beta}{2} - \frac{1}{2},$$
  and stating in Lemma 2.9 (line 347) that $F$ is $\lambda$-strongly monotone "on $\Omega$" (whereas Assumption 1 line 469 states global strong monotonicity of $F : H \to H$).
* **Statement discrepancies**:
  1. **Missing square on $\beta$**: In bounding $\| (F(w) - F(w^*)) - \gamma(g(w) - g(w^*)) \|^2$, the quadratic $\gamma^2 \|g(w) - g(w^*)\|^2$ is bounded by $\gamma^2 \beta^2 \|w - w^*\|^2$, so the correct modulus is
     $$c_{\mathrm{sharp}} := \lambda + \gamma\zeta - \frac{\eta^2}{2} - \frac{\gamma^2 \beta^2}{2} - \frac{1}{2}.$$
     When $0 \le \beta \le 1$, $\beta^2 \le \beta$ so $c_{\mathrm{paper}} \le c_{\mathrm{sharp}}$ and the positivity assumption $c_{\mathrm{paper}} > 0$ implies $c_{\mathrm{sharp}} > 0$. When $\beta > 1$, one can have $c_{\mathrm{paper}} > 0$ while $c_{\mathrm{sharp}} < 0$, causing all three residual inequalities of Lemma 2.9—eq. (7), eq. (8), and the unnumbered displayed inequality immediately following eq. (8) (line 367)—to fail.
  2. **Strong monotonicity of $F$ outside $\Omega$**: Because Lemma 2.9 evaluates $\Psi(w)$ at arbitrary $w \in H$ (the continuous and discrete trajectories live in $H$, while $F(w^*) \in \Omega$), $\lambda$-strong monotonicity of $F$ is needed globally on $H$ (as written in Assumption 1), not merely on $\Omega$.
* **Lean counterexamples (`Papers/arxiv_2602_11817/Operators.lean`)**:
  * `Papers.arxiv_2602_11817.gimviResidual_paper_c_counterexample` constructs $H = \mathbb{R}^2$, $\Omega = \{x : x_0 = 0\}$, $F = \mathrm{id}$ ($\lambda = \eta = 1$), $g(x_0, x_1) = (40 x_0 - 30 x_1,\, 30 x_0 + 40 x_1)$ ($\beta = 50$, $\zeta = 40$), $h \equiv 0$, $\gamma = 1/5$, with unique solution $w^* = 0$, $c_{\mathrm{paper}} = 7 > 0$, and $w = (1, 0)$, where all three bounds of Lemma 2.9 fail simultaneously ($\|\Psi(w)\| = \sqrt{37} < 7\|w\|$, $\langle -\Psi(w), w \rangle = -1 > -7\|w\|^2$, and $\langle w, \Psi(w)\rangle = 1 < \frac{7}{144}\cdot 37 = c_{1,\mathrm{paper}}\|\Psi(w)\|^2$).
  * `Papers.arxiv_2602_11817.not_gimviResidual_estimates_of_only_on_domain` constructs $H = \mathbb{R}^2$, $\Omega = \{x : x_0 = 0\}$, $F(x_0, x_1) = (-x_0, x_1)$ ($1$-strongly monotone on $\Omega$, $1$-Lipschitz, and $(F, F)$ globally $1$-strongly coupled monotone), $g = F$, $h \equiv 0$, $\gamma = 1$, with $w^* = 0$ and $c_{\mathrm{sharp}} = 1/2 > 0$, yet $\langle w - w^*, \Psi(w) \rangle = -1 < 0$ at $w = (1, 0)$.
* **Sharp formalized versions**:
  * `Papers.arxiv_2602_11817.gimviC` uses $\beta^2$ (`lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2`), and `Papers.arxiv_2602_11817.gimviC_ge_paper_of_le_one` records that `cPaper ≤ gimviC` when `0 ≤ β ≤ 1`.
  * `Papers.arxiv_2602_11817.gimviResidual_estimates` proves all three inequalities of Lemma 2.9 under `gimviC > 0` and global strong monotonicity `IsStronglyMonotoneOperator lam F`.

---

### 3. Initial-State Prefactor in Theorem 3.1 (and Cor. 3.4, Thm 3.5, Thm 3.6)

* **Source location**: Section 3.1, Theorem 3.1 (lines 513–515 of `third-order_GIMVIPs_-_v3.tex`), and Section 3.2, Corollary 3.4 (line 656), Theorem 3.5 (line 673), and Theorem 3.6 (line 734) which invoke Theorem 3.1:
  $$\|w(t) - w^*\| \le \mu \|w(t_0) - w^*\| e^{-\theta t} \quad \forall t \ge t_0.$$
* **Note**: For a third-order ODE $w^{(3)} + a_2 w^{(2)} + a_1 w^{(1)} + a_0 \Psi(w) = 0$ with initial data $(w(t_0), w'(t_0), w''(t_0)) = (v_0, v_1, v_2)$, the constants $R_1, R_2, R_3$ produced by repeated integration by parts depend on $\phi(t_0)$, $\phi'(t_0)$, $\phi''(t_0)$, $\varphi_1(t_0)$, $\varphi_1'(t_0)$, and $\varphi_2(t_0)$, hence on $\|v_0 - w^*\|$, $\|v_1\|$, and $\|v_2\|$. When $w(t_0) = v_0 = w^*$ and $w'(t_0) = v_1 \ne 0$, the printed right-hand side $\mu \|w(t_0) - w^*\| e^{-\theta t}$ is identically $0$, whereas $w(t) \ne w^*$ for small $t > t_0$ since $w'(t_0) = v_1 \ne 0$. (The inequality with $\mu \|w(t_0) - w^*\|$ does hold whenever $v_1 = v_2 = 0$, and the general solution always converges exponentially with prefactor $\mu(\|v_0 - w^*\| + \|v_1\| + \|v_2\|)$.)
* **Lean counterexample (`Papers/arxiv_2602_11817/ContinuousSystem.lean`)**: `Papers.arxiv_2602_11817.not_exponential_convergence_zero_vel_prefactor` exhibits $H = \mathbb{R}^2$, $\Omega = \mathbb{R}^2$, $F = g = \mathrm{id}$, $h \equiv 0$, $\gamma = 1$, $w^* = 0$, $t_0 = 0$, $v_0 = 0$, $v_1 = (1, 0) \ne 0$, $v_2 = 0$, and parameters $(a_0, a_1, a_2) = (8.4\times 10^9,\, 5.8\times 10^7,\, 11000)$ satisfying the $\varepsilon = 2$ conditions of Theorem 3.6, and proves that for every $\mu > 0$ and $\theta > 0$ there exists $t \ge 0$ with $\mu \|w(0) - w^*\| e^{-\theta t} = 0 < \|w(t) - w^*\|$.
* **Sharp formalized versions**:
  * `Papers.arxiv_2602_11817.exponential_convergence_strongGlobalSolution` (and its Cor. 3.4 / Thm 3.5 / Thm 3.6 specializations) proves exponential convergence with the full initial-state prefactor `μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - t₀))` (and `Real.exp (-θ * t)` variants).
  * `Papers.arxiv_2602_11817.exponential_convergence_strongGlobalSolution_of_zero_vel` (and corresponding `*_of_zero_vel` theorems for Cor. 3.4, Thm 3.5, Thm 3.6) proves the exact printed prefactor `μ * ‖w t₀ - wStar‖ * Real.exp (-θ * t)` under `v₁ = 0` and `v₂ = 0`.

---

### 4. Stepsize Bound $\bar{\gamma}$ in Remark 4.1

* **Source location**: Section 4, Remark 4.1 (lines 853–856 of `third-order_GIMVIPs_-_v3.tex`), which asserts that Section 3's Assumption 1 implies
  $$\gamma < \bar{\gamma} = \frac{c + \sqrt{c^2 + \beta(2\lambda - \eta^2 - 1)}}{\beta}.$$
* **Note**:
  1. The printed upper bound swaps $\zeta$ for $c$ and omits the square on $\beta$ ($\beta$ instead of $\beta^2$). Because $c_{\mathrm{sharp}} = \lambda + \gamma\zeta - \frac{\eta^2}{2} - \frac{\gamma^2 \beta^2}{2} - \frac{1}{2} > 0$ (for $\beta > 0$) has positive root
     $$\bar{\gamma} = \frac{\zeta + \sqrt{\zeta^2 + \beta^2(2\lambda - \eta^2 - 1)}}{\beta^2},$$
     the printed necessity inequality $\gamma < \frac{c + \sqrt{c^2 + \beta(2\lambda - \eta^2 - 1)}}{\beta}$ fails even when $2\lambda - \eta^2 - 1 = 0$ (under both $c = c_{\mathrm{sharp}}$ and $c = c_{\mathrm{paper}}$).
  2. Separately, regarding sufficiency of the sharp bound `gammaBar`: on any nontrivial Hilbert space, $\lambda \le \eta$ gives $2\lambda - \eta^2 - 1 \le -(\eta - 1)^2 \le 0$. Whenever $2\lambda - \eta^2 - 1 < 0$ (with $\zeta^2 + \beta^2(2\lambda - \eta^2 - 1) > 0$), $c_{\mathrm{sharp}} > 0$ is the two-sided open interval $\underline{\gamma} < \gamma < \bar{\gamma}$ with $\underline{\gamma} := \frac{\zeta - \sqrt{\zeta^2 + \beta^2(2\lambda - \eta^2 - 1)}}{\beta^2} > 0$. Thus necessity ($c_{\mathrm{sharp}} > 0 \implies \gamma < \bar{\gamma}$) holds unconditionally with the repaired `gammaBar`, while $0 < \gamma < \bar{\gamma}$ alone is sufficient for $c_{\mathrm{sharp}} > 0$ only when $2\lambda - \eta^2 - 1 \ge 0$.
* **Lean counterexamples (`Papers/arxiv_2602_11817/DiscreteSystem.lean`)**:
  * `Papers.arxiv_2602_11817.not_lt_printed_gammaBar_of_gimviC_pos` constructs $H = \mathbb{R}^2$, $\Omega = \{x : x_0 = 0\}$, $F = \mathrm{id}$ ($\lambda = \eta = 1$), $g(x_0, x_1) = (x_0 - \tfrac{3}{4} x_1,\, \tfrac{3}{4} x_0 + x_1)$ ($\zeta = 1$, $\beta = \tfrac{5}{4}$), $h(x) = x_1^2$, unique solution $w^* = 0$, and $\gamma = \tfrac{6}{5}$, satisfying all hypotheses of Assumption 1 (`gimviC = 3/40 > 0`, `cPaper = 3/10 > 0`, $2\lambda - \eta^2 - 1 = 0$ so both radicands are strictly positive), yet $\frac{c + \sqrt{c^2 + \beta(2\lambda - \eta^2 - 1)}}{\beta}$ evaluates to $\tfrac{3}{25} < \gamma$ (for $c = \mathrm{gimviC}$) and $\tfrac{12}{25} < \gamma$ (for $c = c_{\mathrm{paper}}$), while the sharp bound $\gamma = \tfrac{6}{5} < \bar{\gamma} = \tfrac{32}{25}$ holds.
  * `Papers.arxiv_2602_11817.not_gimviC_pos_of_lt_gammaBar_example` illustrates the two-sided sufficiency interval when $2\lambda - \eta^2 - 1 < 0$ ($\lambda = 1 \le \eta = 3$, $\zeta = 6 \le \eta\beta$, $\beta = 2$, where $\gamma = 3/2$ gives $c_{\mathrm{sharp}} = 1/2 > 0$, while $\gamma = 1/2$ satisfies $0 < \gamma < \bar{\gamma} = 2$ with $c_{\mathrm{sharp}} = -3/2 < 0$).
* **Sharp formalized versions**:
  * `Papers.arxiv_2602_11817.lt_gammaBar_of_gimviC_pos` proves the necessity `γ < gammaBar` when `0 < β` and `0 < gimviC`.
  * `Papers.arxiv_2602_11817.gimviC_pos_iff_gamma_between` proves the full equivalence `0 < gimviC ↔ 0 < ζ^2 + β^2 (2λ - η^2 - 1) ∧ gammaUnder < γ ∧ γ < gammaBar`.
  * `Papers.arxiv_2602_11817.gimviC_pos_iff_lt_gammaBar` proves the one-sided equivalence `0 < gimviC ↔ γ < gammaBar` under `0 ≤ 2λ - η^2 - 1`.

## Source & Attribution

- **Title**: *Third-Order Dynamical Systems for Generalized Inverse Mixed Variational Inequality Problems*
- **Author(s)**: Nam Van Tran
- **Copyright**: Copyright © 2026 Nam Van Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11817 (`arXiv:2602.11817v1`, staged source `third-order_GIMVIPs_-_v3.tex`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All definitions, lemmas, propositions, corollaries, and theorems in Sections 1–4 of the preprint (`arXiv:2602.11817v1`, lines 1–1089 of `third-order_GIMVIPs_-_v3.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Where four statements or auxiliary bounds in the preprint admit counterexamples under unmodified wording (Lemma 2.4(i), Lemma 2.9/Assumption 1's modulus `c` and global monotonicity domain, Theorem 3.1's initial-state prefactor for nonzero initial velocity/acceleration, and Remark 4.1's printed stepsize upper bound $\bar{\gamma}$ swapping $\zeta$ for $c$ and $\beta$ for $\beta^2$), the formalization includes both compiling Hilbert-space counterexamples and the sharp amended theorems (together with the exact unmodified versions under their sharp extra hypotheses). See `## Formalization Notes`.

---

## Module Architecture

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2602_11817.Operators`](Papers/arxiv_2602_11817/Operators.lean) | §1.1, §2.1, §2.3 (Lemma 2.9), §4.2 (Remark 4.5) | `constrainedCost`, `IsGimviSol`, `TripleSpace`, `IsStronglyCoupledMonotone`, `genProj`, `genProj_inner_add_sub_nonneg`, `lipschitzWith_one_genProj`, `eq_genProj_iff`, `gimviResidual`, `gimviC`, `gimviC1`, `gimviResidual_estimates` |
| [`Papers.arxiv_2602_11817.Preliminaries`](Papers/arxiv_2602_11817/Preliminaries.lean) | §2.2, §2.3 (ODE existence/uniqueness), §2.4 | `IsAbsContIntegralOn`, `IsLocallyAbsCont`, `integral_exp_sub_mul_iteratedDerivWithin_eq`, `IsStrongGlobalSolution`, `thirdOrderVectorField`, `strongGlobalTrajectory`, `IsStrongGlobalSolution.bootstrap`, `existsUnique_strongGlobalSolution`, `fwdDiff`, `IsDiscreteThirdOrderSol`, `discreteTrajectory` |
| [`Papers.arxiv_2602_11817.ContinuousSystem`](Papers/arxiv_2602_11817/ContinuousSystem.lean) | §3 (Assumption 1, Thm 3.1–Thm 3.6) | `contC2`–`contA0`, `paramDelta`, `eq_of_isGimviSol`, `norm_sub_sq_le_poly_exp`, `exponential_convergence_strongGlobalSolution`, `exponential_convergence_strongGlobalSolution_of_zero_vel`, `exponential_convergence_of_coeff_bounds`, `exponential_convergence_of_eps_one`, `exponential_convergence_of_eps_two`, `continuousSystem_eps_two_witness` |
| [`Papers.arxiv_2602_11817.DiscreteSystem`](Papers/arxiv_2602_11817/DiscreteSystem.lean) | §4 (Assumption 2, Rmk 4.1–Rmk 4.4) | `discB2`–`discE0`, `IsDiscreteCoeffCond`, `gammaBar`, `gammaUnder`, `xi_lt_one_of_isDiscreteCoeffCond`, `xi_lt_one_of_nontrivial`, `linear_convergence_discreteThirdOrderSol`, `linear_convergence_of_small_a0_discrete`, `common_param_selection`, `discrete_intended_domain_witness` |
| [`Papers.arxiv_2602_11817`](Papers/arxiv_2602_11817/) | Umbrella re-export | Re-exports all four paper modules |

---

## Key Mathematical Highlights

1. **Generalized Projection and Residual Coercivity (`Operators.lean`)**:
   - Models the generalized $h$-projection $P_{\Omega}^{\gamma h}$ directly on the canonical proximal map of the constrained extended-real functional `constrainedCost Ω h` (`h` on `Ω`, `⊤` outside) in a real Hilbert space, recovering the standard metric projection when $h \equiv 0$.
   - Establishes global $(2\eta + \gamma\beta)$-Lipschitz continuity of the residual operator $\Psi(w) = F(w) - P_{\Omega}^{\gamma h}(F(w) - \gamma g(w))$, strong-monotonicity/cocoercivity bounds (`gimviResidual_estimates`), and all special-case reductions (inverse mixed VI, IVIP, MVI, VIP).

2. **Continuous-Time Well-Posedness and Exponential Convergence (`Preliminaries.lean`, `ContinuousSystem.lean`)**:
   - Reduces the third-order ODE $w^{(3)} + a_2 w^{(2)} + a_1 w^{(1)} + a_0 \Psi(w) = 0$ to a globally Lipschitz autonomous ODE on `PiLp 2 (fun _ : Fin 3 ↦ H)` (`TripleSpace H`), establishing existence and uniqueness of strong global solutions (`existsUnique_strongGlobalSolution`) and proving a $C^3$-regularity bootstrap (`IsStrongGlobalSolution.bootstrap`) from local absolute continuity.
   - Formalizes the iterated exponentially weighted integration-by-parts formula (`integral_exp_sub_mul_iteratedDerivWithin_eq`) and the full Lyapunov convergence theory for general $\varepsilon > 0$ (`exponential_convergence_strongGlobalSolution`), small-rate parameters (`exponential_convergence_of_coeff_bounds`), $\varepsilon = 1$ (`exponential_convergence_of_eps_one`), and $\varepsilon = 2$ (`exponential_convergence_of_eps_two`, `norm_sub_sq_le_poly_exp_neg_two`).

3. **Discrete-Time Double-Momentum Scheme and Linear Convergence (`Preliminaries.lean`, `DiscreteSystem.lean`)**:
   - Formalizes iterated forward differences `fwdDiff`, discrete weighted shift identities (`pow_succ_mul_fwdDiff_one`), the double-momentum recurrence `isDiscreteThirdOrderSol_iff_doubleMomentum`, and `discreteTrajectory`.
   - Proves that the contraction parameter $\xi$ satisfies $\xi < 1$ automatically under either `IsDiscreteCoeffCond` (`xi_lt_one_of_isDiscreteCoeffCond`) or on any nontrivial Hilbert space (`xi_lt_one_of_nontrivial`, showing $c_1 c < 1/9$ whenever $c > 0$), justifying $l = 1/(1-\xi) > 1$ in `linear_convergence_discreteThirdOrderSol`, the small-$a_0$ criterion (`linear_convergence_of_small_a0_discrete`), and the joint continuous/discrete regime (`common_param_selection`).
   - Verifies joint intended-domain non-vacuity for both continuous (`continuousSystem_small_coeff_witness`, `continuousSystem_eps_two_witness`) and discrete (`discrete_intended_domain_witness`) theorems on `EuclideanSpace ℝ (Fin 2)` with proper closed convex subspace $\Omega = \{x \mid x_0 = 0\}$, nontrivial skew-monotone operators $F, g$, and non-constant quadratic regularization $h(x) = x_1^2$.
