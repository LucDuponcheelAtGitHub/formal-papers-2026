# SIMS: Scale-Invariant Merit-Function-Based Scalarization for Multi-Task Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical theory of **`arXiv:2609.12599v1`**.

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified while formalizing
`arXiv:2609.12599v1` (*"SIMS: Scale-Invariant Merit-Function-Based Scalarization for Multi-Task
Learning"* by Zebin Chen, Fei Xing, Yang Chen, Hua Liu, Andy HF Chow, Yuhua Qian, and Yu Zhang;
compiled source `SIMS.tex`).

---

### 1. Proposition 5.4(2) (Section 5.3, `SIMS.tex:1241-1253` and `SIMS.tex:2211-2222`): Unregularized ($\lambda = 0$) Smoothness of $h_{0,\tau}$ vs. Value Function $v_{0,\tau}$

- **Compiled source location (`arXiv:2609.12599v1`)**:
  Section 5.3, Proposition 5.4 (`SIMS.tex:1241-1253`) and Appendix A.4,
  Proof of Proposition 5.4 (`SIMS.tex:2211-2222`).
- **Discrepancy description**:
  Proposition 5.4(2) states that at $\lambda = 0$, the infimum value function
  $v_{0,\tau}(\theta) = -\min_{\theta' \in \mathbb{R}^d} h_{0,\tau}(\theta, \theta')$ is
  continuously differentiable on $\mathbb{R}^d$ with an $L_{v_{0,\tau}} = C + \alpha / \tau$
  Lipschitz gradient. In the proof (`SIMS.tex:2217-2222`), Lemma A.3
  is applied to the log-sum-exp objective $h_{0,\tau}(\theta, \theta')$ to show that
  $h_{0,\tau}$ is $(\bar{\ell}^2 / \tau + \bar{\zeta})$-smooth, and line 2221 concludes that
  $v_{0,\tau}(\theta) = -\min_{\theta' \in \mathbb{R}^d} h_{0,\tau}(\theta, \theta')$ inherits
  the same smoothness constant $C + \alpha / \tau$ with $C = \bar{\zeta}$ and $\alpha = \bar{\ell}^2$.
  However, when $\lambda = 0$ and $m \ge 2$, the inner problem $\min_{\theta'} h_{0,\tau}(\theta, \theta')$
  lacks the quadratic regularization term $\frac{\lambda}{2}\|\theta - \theta'\|^2$, so its
  minimizer $\theta'$ need not be unique (as noted in the paper's subsequent discussion motivating
  $\lambda > \bar{\mu}$ in Lemma 5.6, `SIMS.tex:1263-1279`). When the set of inner minimizers switches
  between distinct points as $\theta$ varies, $v_{0,\tau}(\theta)$ can have a nonsmooth corner and
  fail to be differentiable.
- **Counterexample in Lean**:
  In `Papers.arxiv_2609_12599.SmoothedSurrogate`, we define the two-task ($m = 2$, $d = 1$)
  positive loss family `smoothApproxCounterLoss : Fin 2 → ℝ → ℝ`:
  $$\mathcal{L}_0(\theta) = 1 + \sin^2\theta \in [1, 2], \qquad \mathcal{L}_1(\theta) = 2 - \sin^2\theta \in [1, 2],$$
  with $\psi = \ln$, $\tau = 1$, and transformed losses
  $\tilde{\mathcal{L}}_i(\theta) = \ln \mathcal{L}_i(\theta)$ (`smoothApproxCounterLtilde`).
  We prove that $\mathcal{L}_i(\theta) \ge 1 > 0$ (`one_le_smoothApproxCounterLoss`,
  `smoothApproxCounterLoss_pos`) and that $\tilde{\mathcal{L}}_i$ satisfies all standing assumptions
  of the paper: Assumption 1 weak convexity (`isMuWeaklyConvex_smoothApproxCounterLtilde`),
  Assumption 2 Lipschitz continuity (`isEllLipschitz_smoothApproxCounterLtilde`), and Assumption 3
  smoothness (`isZetaSmooth_smoothApproxCounterLtilde`). For every $\theta \in \mathbb{R}$, the
  inner minimum $\min_{\theta' \in \mathbb{R}} h_{0,1}(\theta, \theta')$ is attained on $\mathbb{R}$,
  switching between $\theta' = 0$ when $\sin^2\theta \le 1/2$
  (`vLambdaTau_zero_one_smoothApproxCounterLtilde_of_sin_sq_le_half`) and $\theta' = \pi/2$ when
  $\sin^2\theta \ge 1/2$ (`vLambdaTau_zero_one_smoothApproxCounterLtilde_of_half_le_sin_sq`). At
  $\theta = \pi / 4$ (where $\sin^2(\pi/4) = 1/2$), the left and right derivatives of $v_{0,1}$ are
  $-2/9$ and $+2/9$, respectively, and `not_differentiableAt_vLambdaTau_zero_counterexample` proves
  `¬ DifferentiableAt ℝ (vLambdaTau 0 1 smoothApproxCounterLtilde) (Real.pi / 4)`.
- **Amended statements proved in Lean**:
  1. Consistency (`prop_smooth_approx_consistency` in `Papers.arxiv_2609_12599.SmoothedSurrogate`):
     $\lim_{\tau \to 0^+} v_{0,\tau}(\theta) = \bar{u}(\theta)$ holds for all $\theta$.
  2. Smoothness of the log-sum-exp objective $h_{0,\tau}$ (`prop_smooth_approx_hLambdaTau_zero` in
     `Papers.arxiv_2609_12599.SmoothedSurrogate`): for every fixed $\theta'$,
     $\theta \mapsto h_{0,\tau}(\theta, \theta')$ (and $\theta \mapsto -h_{0,\tau}(\theta, \theta')$)
     is $(C + \alpha / \tau)$-smooth with $C = \bar{\zeta}$ and $\alpha = \bar{\ell}^2$, and in the
     single-objective case (`[Unique ι]`) $v_{0,\tau}$ itself is $(C + \alpha / \tau)$-smooth
     (`isZetaSmooth_vLambdaTau_zero_of_unique`).
  3. Smoothness of the regularized value function $v_{\lambda,\tau}$ for $\lambda > \bar{\mu}$
     (`hasGradientAt_vLambdaTau` and `isZetaSmooth_vLambdaTau` in
     `Papers.arxiv_2609_12599.Convergence`): under $\lambda > \bar{\mu}$, $v_{\lambda,\tau}$ is
     everywhere differentiable on $E$ with $(1 + \kappa)\ell$-Lipschitz gradient.

---

### 2. Section 3.2 Preliminary Example (`SIMS.tex:485-500`): Ideal-Loss Deviation Functions $p_{\max}$ and $p_{\mathrm{CH}}$

- **Compiled source location (`arXiv:2609.12599v1`)**:
  Section 3.2, `SIMS.tex:485-500` (prose discussion following Definition 3.3).
- **Discrepancy description**:
  In the preliminary discussion of Section 3.2, the functions
  $p_{\max}(\theta) = \max_{i \in [m]} (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$ and
  $p_{\mathrm{CH}}(\theta) = \max_{i \in [m]} w_i (\mathcal{L}_i(\theta) - \mathcal{L}_i^{\inf})$
  (where $\mathcal{L}_i^{\inf} = \inf_{\theta \in \mathbb{R}^d} \mathcal{L}_i(\theta)$) are introduced
  as examples satisfying Definition 3.3, which requires both
  $p(\theta) \ge 0$ and $p(\theta^\star) = 0 \Longleftrightarrow \theta^\star$ is weakly Pareto
  optimal. Since $\mathcal{L}_i(\theta) \ge \mathcal{L}_i^{\inf}$ for all $i$, one has
  $p_{\max}(\theta^\star) = 0$ (and $p_{\mathrm{CH}}(\theta^\star) = 0$ for $w_i > 0$) if and only if
  $\mathcal{L}_i(\theta^\star) = \mathcal{L}_i^{\inf}$ for every $i \in [m]$ simultaneously (an
  ideal or utopia point). While $p_{\max}(\theta^\star) = 0$ always implies weak Pareto optimality,
  the converse holds only when every weakly Pareto optimal solution simultaneously minimizes all
  individual objectives.
- **Counterexample in Lean**:
  In `Papers.arxiv_2609_12599.MeritAndScaleInvariance`, `competingTwoTaskLoss : Fin 2 → ℝ → ℝ`
  defines $\mathcal{L}_0(\theta) = \theta^2 \ge 0$ and $\mathcal{L}_1(\theta) = (\theta - 1)^2 \ge 0$
  with $\mathcal{L}_0^{\inf} = \mathcal{L}_1^{\inf} = 0$. The point $\theta = 1/2$ is Pareto optimal
  (`isParetoOptimal_competingTwoTaskLoss_half`) and weakly Pareto optimal
  (`isWeaklyParetoOptimal_competingTwoTaskLoss_half`), yet
  $p_{\max}(1/2) = 1/4 > 0$ (`maxLossMerit_competingTwoTaskLoss_half`), yielding
  `not_isMeritFunction_maxLossMerit_competing_counterexample` and
  `not_isMeritFunction_chebyshevMerit_competing_counterexample`.
- **Amended statements proved in Lean**:
  `maxLossMerit_nonneg`, `chebyshevMerit_nonneg`, `maxLossMerit_eq_zero_iff`,
  `chebyshevMerit_eq_zero_iff`, `isWeaklyParetoOptimal_of_maxLossMerit_eq_zero`,
  `isWeaklyParetoOptimal_of_chebyshevMerit_eq_zero`, `isMeritFunction_maxLossMerit_iff`, and
  `isMeritFunction_chebyshevMerit_iff` in `Papers.arxiv_2609_12599.MeritAndScaleInvariance`.

---

### 3. Theorem 5.1 (Section 5.2, `SIMS.tex:1171-1174` vs. `SIMS.tex:1892`): Strict Monotonicity of $\psi$

- **Compiled source location (`arXiv:2609.12599v1`)**:
  Section 5.2, Theorem 5.1 (`SIMS.tex:1171-1174`) and Appendix A.1, Proof of
  Theorem 5.1 (`SIMS.tex:1892`).
- **Discrepancy description**:
  Theorem 5.1 writes "Suppose that $\psi(\cdot)$ is a monotonically increasing function", whereas its
  proof in Appendix A.1 (`SIMS.tex:1892`, as well as `SIMS.tex:1922, 2278`) explicitly uses that
  $\psi(\cdot)$ is *strictly* increasing (`StrictMono ψ` / `StrictMonoOn ψ`) to deduce
  $\mathcal{L}_i(\theta') < \mathcal{L}_i(\theta)$ from
  $\psi(\mathcal{L}_i(\theta')) < \psi(\mathcal{L}_i(\theta))$. If $\psi$ is only weakly
  non-decreasing (`Monotone ψ`), e.g. constant, then $\bar{u}(\theta) = 0$ for all $\theta$ even at
  points that are not weakly Pareto optimal.
- **Counterexample and amended statement in Lean**:
  `not_isMeritFunction_uBar_const_counterexample` in
  `Papers.arxiv_2609_12599.MeritAndScaleInvariance` shows that a constant (hence weakly
  non-decreasing) transformation $\psi \equiv 0$ violates `IsMeritFunction` on
  $\mathcal{L}_0(\theta) = \theta^2$, while `isWeaklyParetoOptimal_iff_uBar_eq_zero`,
  `isMeritFunction_uBar`, and `isMeritFunction_uBar_of_strictMonoOn` prove Theorem 5.1 for strictly
  increasing $\psi$.

---

### 4. Lemma 5.8 (Section 5.4, `SIMS.tex:1401-1403` and `SIMS.tex:2426-2428`): Block-Wise vs. Joint Smoothness Constant of $h_{\lambda,\tau}$

- **Compiled source location (`arXiv:2609.12599v1`)**:
  Section 5.4, Lemma 5.8 (`SIMS.tex:1401-1403`) and Appendix A.5, Proof of
  Lemma 5.8 (`SIMS.tex:2426-2428`).
- **Discrepancy description**:
  Lemma 5.8 states that under Assumptions 2 and 3, $h_{\lambda,\tau}(\theta, \theta')$ is
  $\ell$-smooth *jointly* in $(\theta, \theta')$ with $\ell = \bar{\ell}^2 / \tau + \bar{\zeta} +
  \lambda$, citing Lemma A.3 directly on the log-sum-exp term plus the
  quadratic regularizer $\frac{\lambda}{2}\|\theta - \theta'\|^2$. While the constant $\ell$ is
  exact for every individual block partial gradient
  ($\theta \mapsto \nabla_\theta h_{\lambda,\tau}(\theta, \theta')$,
  $\theta' \mapsto \nabla_{\theta'} h_{\lambda,\tau}(\theta, \theta')$, and both cross-block
  Lipschitz maps), the *joint* gradient $(\nabla_\theta h_{\lambda,\tau}, \nabla_{\theta'}
  h_{\lambda,\tau})$ on the Euclidean product space $\mathbb{R}^d \times \mathbb{R}^d$
  (`WithLp 2 (E × E)`) incurs a factor of $2$ in both the quadratic regularizer (whose Hessian
  $\lambda \begin{pmatrix} I & -I \\ -I & I \end{pmatrix}$ has operator norm $2\lambda$) and the
  log-sum-exp coupling (since $\phi_i(\theta, \theta') = \tilde{\mathcal{L}}_i(\theta') -
  \tilde{\mathcal{L}}_i(\theta)$ is $\sqrt{2}\ell_i$-Lipschitz jointly, contributing
  $2\bar{\ell}^2 / \tau$).
- **Counterexamples in Lean**:
  In `Papers.arxiv_2609_12599.JointSmoothness`, both factors are isolated on positive task
  losses satisfying all standing assumptions:
  1. `not_isZetaSmooth_jointHLambdaTau_counterexample`: $m = 1$, $\mathcal{L}_0(\theta) = 1 > 0$,
     $\psi = \ln$ ($\tilde{\mathcal{L}}_0 \equiv 0$, $\mu_0 = \ell_0 = \zeta_0 = 0$), $\tau = 1$,
     $\lambda = 1 > \bar{\mu}$, where $\ell = 1$ yet the joint gradient changes by norm $2\sqrt{2}$
     over displacement norm $\sqrt{2}$ (ratio $2 > 1$).
  2. `not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample`: $m = 2$,
     $\mathcal{L}_0(\theta) = e^\theta > 0$, $\mathcal{L}_1(\theta) = e^{-\theta} > 0$,
     $\psi = \ln$ ($\ell_i = 1, \zeta_i = 0, \mu_i = 0$), $\tau = 1$, $\lambda = 0$, where
     $\ell = 1$ yet the joint gradient Lipschitz ratio between $(1/4, -1/4)$ and $(0, 0)$ is
     $4 \tanh(1/2) > 1$.
- **Amended statements proved in Lean**:
  1. All four block-wise Lipschitz smoothness bounds hold with the exact constant
     $\ell = \bar{\ell}^2 / \tau + \bar{\zeta} + \lambda$ in
     `Papers.arxiv_2609_12599.LseSmoothness` (`isZetaSmooth_hLambdaTau_thetaPrime`,
     `isZetaSmooth_hLambdaTau_theta`, `norm_gradThetaPrimeH_sub_left_le`,
     `norm_gradThetaH_sub_right_le`), and these block-wise bounds suffice for the entire Danskin
     envelope and TTGDA convergence analysis in `Papers.arxiv_2609_12599.Convergence` without any
     change to $\kappa$ or Theorem 5.9.
  2. Jointly on `WithLp 2 (E × E)`, `isZetaSmooth_jointHLambdaTau` in
     `Papers.arxiv_2609_12599.JointSmoothness` proves the sharp joint smoothness constant
     $2\bar{\ell}^2 / \tau + \bar{\zeta} + 2\lambda \le 2\ell$ (`isZetaSmooth_jointHLambdaTau_two_mul`).

---

### 5. Proposition 5.7(3)–(4) (Section 5.3, `SIMS.tex:1289-1290` vs. `SIMS.tex:1974, 2274-2307`) and Theorem 5.9 (Section 5.4, `SIMS.tex:1421` vs. `SIMS.tex:2614`)

- **Proposition 5.7(3) (`SIMS.tex:1289` vs. `SIMS.tex:2274-2282`)**:
  In the proof of Proposition 5.7(3) (`SIMS.tex:2276`), $v_{0,\tau}(\theta) \le 0$ directly establishes
  that there is no $\hat{\theta}$ with
  $\tilde{\mathcal{L}}_i(\hat{\theta}) < \tilde{\mathcal{L}}_i(\theta) - \tau \ln m$
  for all $i \in [m]$, i.e., $\epsilon$-weak Pareto optimality with $\epsilon = \tau \ln m$ in the
  transformed loss space $\tilde{\mathcal{L}}_i = \psi \circ \mathcal{L}_i$ (which for $\psi = \ln$
  corresponds to the scale-invariant multiplicative bound
  $\mathcal{L}_i(\hat{\theta}) < m^{-\tau} \mathcal{L}_i(\theta)$). Line 2278–2280 then translates
  this inequality into additive $\epsilon$-weak Pareto optimality of the *original* losses
  $\mathcal{L}_i$ with the same $\epsilon = \tau \ln m$, which cannot hold in general because
  $v_{0,\tau}$ is scale-invariant under $\mathcal{L}_i \mapsto c_i \mathcal{L}_i$ whereas additive
  $\epsilon$-weak Pareto optimality of $\mathcal{L}$ is not. In
  `Papers.arxiv_2609_12599.SmoothedSurrogate`,
  `not_isEpsWeaklyParetoOptimal_orig_loss_counterexample` constructs the smooth bounded positive
  two-task loss $\mathcal{L}_0(\theta) = \mathcal{L}_1(\theta) = 8 + 2 \sin \theta \in [6, 10]$
  with $\psi = \ln$ and $\tau = 1$, where $v_{0,1}(\pi/2) \le 0$ holds yet $\theta = \pi/2$ is not
  $(\ln 2)$-weakly Pareto optimal for $\mathcal{L}$ (since $\mathcal{L}_i(-\pi/2) = 6 < 10 - \ln 2$).
  Both repaired guarantees—the general transformed-loss bound (`theov_approx_sufficiency`) and the
  scale-invariant logarithmic multiplicative bound (`theov_approx_sufficiency_log_ratio`)—are proved
  in `Papers.arxiv_2609_12599.SmoothedSurrogate`.
- **Proposition 5.7(4) (`SIMS.tex:1290` vs. `SIMS.tex:1974, 2307`)**:
  The main text (`SIMS.tex:1290`) states that each $\mathcal{L}_i$ is convex at $\theta$, while the
  proof (`SIMS.tex:2307`) and Lemma A.1 (`SIMS.tex:1974`) assume that
  each $\tilde{\mathcal{L}}_i$ is convex at $\theta$. Both sufficiency theorems
  (`theov_sufficiency_convex_transformed` for convex $\tilde{\mathcal{L}}_i$ and
  `theov_sufficiency_convex_loss` for convex $\mathcal{L}_i$ under $\psi(x) = a \ln x + b$) hold
  and are proved in `Papers.arxiv_2609_12599.SmoothedSurrogate`.
- **Theorem 5.9 (`SIMS.tex:1421` vs. `SIMS.tex:1410, 2614`)**:
  On `SIMS.tex:1410`, $\delta^0 := \|\theta^\star_{\lambda,\tau}(\theta^0) - \theta'^0\|^2$ is
  already defined as the squared Euclidean distance. In the display of Theorem 5.9 on `SIMS.tex:1421`,
  the numerator writes $\kappa \ell^2 (\delta^0)^2$, whereas the proof in Appendix A.5
  (`SIMS.tex:2592, 2604, 2614`) derives and concludes the dimensionally consistent bound
  $\mathcal{O}((\kappa^2 \ell \Delta_v + \kappa \ell^2 \delta^0) / \epsilon^2)$ linear in $\delta^0$,
  which is formalized in `thm_gda_complexity_avg_grad_sq_le_canonical` and
  `thm_gda_complexity_exists_epsStationaryPoint` in `Papers.arxiv_2609_12599.Convergence`.

## Source & Attribution

- **Title**: *SIMS: Scale-Invariant Merit-Function-Based Scalarization for Multi-Task Learning*
- **Author(s)**: Zebin Chen, Fei Xing, Yang Chen, Hua Liu, Andy HF Chow, Yuhua Qian, Yu Zhang
- **Copyright**: `\copyrightyear{2026}` (Copyright © 2026 Zebin Chen, Fei Xing, Yang Chen, Hua Liu, Andy HF Chow, Yuhua Qian, Yu Zhang)
- **Source**: https://arxiv.org/abs/2609.12599 (`arXiv:2609.12599v1`); DOI: https://doi.org/10.1145/3770855.3818042; Proceedings of the 32nd ACM SIGKDD Conference on Knowledge Discovery and Data Mining V.2 (KDD '26), pp. 520-531, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope of Formalization

All definitions, assumptions, lemmas, propositions, and theorems from the theoretical sections of
`arXiv:2609.12599v1` (Sections 3, 4, and 5 and Appendix A, together with the synthetic two-task
benchmark problem and evaluation metrics from Section 6 and Appendix B) are formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2609_12599`. Empirical deep-learning benchmark tables on NYUv2,
CityScapes, PASCAL-Context, and Ali-CCP in Section 6 and Appendices B–D are experimental measurements
rather than mathematical theorems. Statement discrepancies and formalization notes (with compiling
counterexamples and amended theorems) are documented in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2609.12599v1`) | Lean 4 Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 3 (`MTL as MOO`, `Merit Functions`), Section 4 (`Motivating Examples`), Sections 5.1–5.2 (`Formulation`, `Properties`), Appendices A.1–A.2, Section 6.1 & Appendix B.1 | `Papers.arxiv_2609_12599.MeritAndScaleInvariance` | `IsParetoOptimal`, `paretoSet`, `paretoFront`, `IsWeaklyParetoOptimal`, `IsEpsWeaklyParetoOptimal`, `IsMeritFunction`, `maxLossMerit`, `chebyshevMerit`, `IsEpsStationaryPoint`, `IsStationaryPoint`, `transformedLoss`, `uBar`, Theorem 5.1 (`isWeaklyParetoOptimal_iff_uBar_eq_zero`, `isMeritFunction_uBar`), `IsScaleInvariantObj`, `IsScaleInvariantMethod`, Theorem 5.3 (`thm_log_characterization`, `thm_log_characterization_of_continuous`, `isScaleInvariantMethod_uBar_iff_log`), two-task synthetic example (`toyLoss10To1`, `toyLoss1To10`), `deltaB`, and `loraForward` |
| Section 5.3 (`Approximation`), Section 5.4 (`Algorithm and Convergence Analysis`), Appendix A.3 (`Auxiliary Lemmas`) | `Papers.arxiv_2609_12599.LseSmoothness` | Assumptions 1–3 (`IsMuWeaklyConvex`, `IsEllLipschitz`, `IsZetaSmooth`), Lemma A.2 (`convexOn_log_sum_exp`, `isMuWeaklyConvex_log_sum_exp`), $u_\lambda, h_{\lambda,\tau}, v_{\lambda,\tau}$ (`uLambda`, `hLambdaTau`, `vLambdaTau`), Lemma 5.6 (`strongConvexOn_hLambdaTau_thetaPrime`, `strictConvexOn_hLambdaTau_thetaPrime`, `existsUnique_isMinOn_hLambdaTau`, `existsUnique_isMinOn_hLambdaTau_of_finiteDimensional`, `thetaStar`), Lemma A.3 (`lem_lse_smoothness`), aggregation weights `aggWeight`, partial gradients Eqs. (6)–(7) (`gradThetaPrimeH`, `gradThetaH`, `hasFDerivAt_hLambdaTau_thetaPrime`, `hasFDerivAt_hLambdaTau_theta`), and block-wise Lemma 5.8 (`isZetaSmooth_hLambdaTau_thetaPrime`, `isZetaSmooth_hLambdaTau_theta`) |
| Section 5.4 & Appendix A.5 (Lemma 5.8 joint smoothness) | `Papers.arxiv_2609_12599.JointSmoothness` | Joint saddle function `jointHLambdaTau` and gradient `jointGradHLambdaTau` on `WithLp 2 (E × E)`, sharp joint smoothness constant `jointSmoothnessParamH`, `hasFDerivAt_jointHLambdaTau`, `isZetaSmooth_jointHLambdaTau`, `isZetaSmooth_jointHLambdaTau_two_mul`, and counterexamples `not_isZetaSmooth_jointHLambdaTau_counterexample` and `not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample` |
| Section 5.3 (`Approximation`), Appendices A.3–A.4 (`Proofs in Section 5.3`) | `Papers.arxiv_2609_12599.SmoothedSurrogate` | Logarithmic scale invariance of $u_\lambda, h_{\lambda,\tau}, v_{\lambda,\tau}$ (`uLambda_rescaledLoss_log`, `hLambdaTau_rescaledLoss_log`, `vLambdaTau_rescaledLoss_log`), Lemma A.1 (`lem_u_lambda_merit`, `isWeaklyParetoOptimal_of_uLambda_eq_zero_of_convex_loss`), Proposition 5.5 & Eq. (10) (`uLambda_sub_tau_log_le_vLambdaTau`, `vLambdaTau_le_uLambda`, `prop_bounded_approx`, `tendsto_vLambdaTau_uLambda`), Proposition 5.4 (`prop_smooth_approx_consistency`, `prop_smooth_approx_hLambdaTau_zero`, and $\lambda = 0$ counterexample `not_differentiableAt_vLambdaTau_zero_counterexample`), and Proposition 5.7 (`theov_lower_bound`, `theov_necessity`, `theov_approx_sufficiency`, `not_isEpsWeaklyParetoOptimal_orig_loss_counterexample`, `theov_sufficiency_convex_transformed`, `theov_sufficiency_convex_loss`) |
| Section 5.4 (`Algorithm and Convergence Analysis`), Appendix A.5 (`Proofs in Section 5.4`), Appendix D.3 (`Stationarity Residual`) | `Papers.arxiv_2609_12599.Convergence` | Condition number `condNum`, automatic `one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth`, $\kappa$-Lipschitz stability `norm_thetaStar_sub_le` of `thetaStar`, Danskin envelope differentiability `hasFDerivAt_vLambdaTau` & `hasGradientAt_vLambdaTau` and smoothness `isZetaSmooth_vLambdaTau`, Algorithm 1 TTGDA (`ttgdaStep`, `ttgdaIter`), stationarity residual `stationarityResidual`, Lemma A.4 (`trackingError_ttgdaStep_le`, `vLambdaTau_ttgdaStep_le`), Theorem 5.9 (`thm_gda_complexity_avg_grad_sq_le_canonical`, `thm_gda_complexity_exists_epsStationaryPoint`), and intended-domain joint non-vacuity witness `intended_domain_nonvacuity` |
| Umbrella Re-export | `Papers.arxiv_2609_12599` | Top-level paper umbrella importing and re-exporting all five modules |
