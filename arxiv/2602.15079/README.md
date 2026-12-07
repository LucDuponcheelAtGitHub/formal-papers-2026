# Fundamental Questions on Robustness and Accuracy for Classical and Quantum Learning Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.15079v1` inside `namespace Papers.arxiv_2602_15079`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or unproved conjecture hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
`main.tex` of Nana Liu, *"Fundamental questions on robustness and accuracy for classical and quantum
learning algorithms"* (`arXiv:2602.15079v1`), together with the corresponding Lean 4 counterexample
and amended theorem declarations in `namespace Papers.arxiv_2602_15079`.

1. **Unbiased Multiclass Trade-Off Identity (Theorem 17, referred to as "Theorem 1" in the source prose; `main.tex` lines 357--363; Appendix A, lines 1078--1108)**
   - *Source statement*: Assumes only uniform marginals $P(h = i) = 1/K = P(c = j)$ for $K$-class
     classification, states $\tilde{A} = A(2 A^* - 1) + (1 - A^*) = A^*(2 A - 1) + (1 - A)$, and
     in Appendix A line 1107 substitutes $A^* > 1 - 2\exp(-2 N \zeta^2)$ to conclude
     $\tilde{A} > (1 - 2\exp(-2 N \zeta^2))(2 A - 1) + (1 - A)$.
   - *Discrepancy*: (a) Even for $K = 2$, the expansion in Appendix A (line 1080) requires
     independence between prediction invariance $\{\tilde{h} = h\}$ and clean correctness $\{h = c\}$
     (for instance conditional independence $\tilde{h} \perp c \mid h$); without it, deterministic
     input perturbations can correlate flips with clean correctness. (b) For $K \ge 3$, even under
     $\tilde{h} \perp c \mid h$, the binary RHS fails and the multiclass identity
     $\tilde{A} = (K A A^* - A - A^* + 1)/(K - 1)$ requires symmetric off-diagonal confusion
     $P(h = k \mid c = j) = (1 - A)/(K - 1)$ ($k \neq j$); line 1080 substitutes
     $P(C \neq T) = 1 - A$ in place of $(1 - A)/(K - 1)$. (c) In line 1107, preserving the strict
     lower-bound inequality under multiplication by $2 A - 1$ requires $A > 1/2$.
   - *Counterexamples & repairs*: `exists_counterexample_unbiased_binary_without_condIndep`
     (`Fin 8 → Fin 2`, uniform measure, $A = 3/4, A^* = 1/4, \tilde{A} = 0 \neq 3/8$),
     `exists_counterexample_unbiased_multiclass_card_three` (`Fin 6 → Fin 3`, symmetric
     off-diagonal confusion, $A = 0, A^* = 0, \tilde{A} = 1/2 \neq 1$),
     `exists_counterexample_unbiased_multiclass_without_sym` (`Fin 6 → Fin 3`, asymmetric
     off-diagonal confusion, $\tilde{A} = 0 \notin \{1/2, 1\}$), and
     `exists_counterexample_depolarization_subhalf_accuracy` (`Fin 8 → Fin 2`, $A = 1/4 < 1/2$);
     repaired in `ciRobustAccuracy_eq_of_unbiased_binary`,
     `ciRobustAccuracy_eq_of_unbiased_multiclass`, and
     `ciRobustAccuracy_gt_depolarization_lower_bound` in `ClassifierTradeoffs.lean`.

2. **Single-Class Biased Classifier Domain, Conditional Independence, and Sign (Theorem 18; `main.tex` lines 375--381; Appendix B, lines 1111--1131)**
   - *Source statement*: States Eq. (23) (`main.tex` lines 377--380) for general $K$-class classification with
     uniform $c$ and $P(h = a) = \alpha$, $P(h = i) = (1 - \alpha)/(K - 1)$ ($i \neq a$), using
     prefactor $(1 - 2 A)(K - 1) / ((1 - \alpha) K)$ without assuming $\tilde{h} \perp c \mid h$.
   - *Discrepancy*: (a) Like Theorem 17 (referred to as "Theorem 1" in the source prose), Appendix B substitutes into Appendix A's step, so it
     requires conditional independence $\tilde{h} \perp c \mid h$. (b) Appendix B line 1114 copies
     Appendix A's $K = 2$-only expansion; for $K \ge 3$ and $\alpha \neq 1/K$, both the literal
     $(1 - 2 A)$ and sign-repaired $(2 A - 1)$ formulas fail even when $\tilde{h} \perp c \mid h$
     holds. (c) For $K = 2$, line 1114 copies the $(1 - 2 A)$ sign slip from line 1087 in place of
     $(2 A - 1)$, giving negative values such as $-1/4$ for $A^* = 1$ ($\tilde{A} = 3/4$).
   - *Counterexamples & repair*: `exists_counterexample_biased_literal_sign` (`Fin 4 → Fin 2`),
     `exists_counterexample_biased_binary_without_condIndep` (`Fin 8 → Fin 2`,
     $\tilde{A} = 1/4 \notin \{5/12, 1/12\}$), `exists_counterexample_singleClassBiased_card_three`
     (`Fin 12 → Fin 3`, $\alpha = 1/2, A = 2/3, A^* = 1/2, \tilde{A} = 1/2 \notin \{4/9, 2/9\}$),
     and repaired binary $(2 A - 1)$ identity `ciRobustAccuracy_eq_of_singleClassBiased_binary`
     (with reduction `singleClassBiased_rhs_eq_unbiased_of_eq_one_div` and arbitrary-$K$
     `sum_condProb_eq_of_singleClassBiased`) in `ClassifierTradeoffs.lean`.

3. **Averaged-Gaussian Tail, Feature-Swap Conditional-Law Assumptions, and Bounded Qubit Support (Example 1, `main.tex` line 1154; Example 2, lines 403--409, 1161--1164; Example 3, lines 417, 1177)**
   - *Source statement*: Writes $A_1 = 1 - \mathrm{Erf}(\eta \sqrt{d})$ for averaged $\mathcal{N}(\eta, 1)$
     coordinates (lines 1154, 1177), states in Example 2 (lines 403--409, 1161--1164) that
     swapping $D_+ \leftrightarrow D_-$ on $(x_2, \dots, x_{d+1})$ forces $\tilde{A}_1 < \tilde{A}_2$
     whenever $A_1 > A_2 = p > 1/2$, and in Example 3 pairs the bounded observable restriction
     $-1 \le \mathrm{Tr}(h \sigma_i) \le 1$ (line 417) with unbounded $\mathcal{N}(\pm \eta, 1)$
     Gaussian tails in Appendix C (line 1177).
   - *Discrepancy*: (a) $\mathrm{erf}(\eta \sqrt{d}) > 0$ puts $1 - \mathrm{erf}(\eta \sqrt{d})$
     below $1/2$ and tending to $0$; the Gaussian positive-half mass is
     $(1 + \mathrm{erf}(\eta \sqrt{d} / \sqrt{2}))/2$. (b) In Example 2, lines 1161--1164
     implicitly equate the conditional laws $P(f = 1 \mid g = \pm 1)$ across $\mu_{1,+}$ and
     $\mu_{1,-}$; if the conditional law of $x_1$ given $g(x_1)$ differs between $c = +1$ and
     $c = -1$, $f(x_1, y)$ can infer $c$ from $x_1$ and achieve $A_1 = \tilde{A}_1 = 1 > p$.
     (c) In Example 3, any $\mathcal{N}(\eta, 1)$ Gaussian measure puts strictly positive mass on
     $(1, \infty)$ and therefore violates line 417's $\mathrm{Tr}(h \sigma_i) \in [-1, 1]$ bound.
   - *Counterexamples & repairs*: `counterexample_example1_literal_erf`,
     `counterexample_example2_without_condProb`, `gaussianReal_real_Ioi_zero`,
     `classicalGaussian_accuracy_avg`, `exists_dim_classicalGaussian_tradeoff`,
     `featureSwap_tradeoff_of_gt`, and `featureSwap_tradeoff_of_injective` in
     `DeterministicExamples.lean`; `counterexample_example3_gaussian_exceeds_unit_bound` and the
     genuine $[-1, 1]$-supported conditional-i.i.d. concentration theorem
     `exists_dim_qubitIIDProduct_tradeoff` in `QuantumObservableExamples.lean`.

4. **Single-Qubit Pauli and Bit-Flip Intercept/Scaling Constants (Example 5, `main.tex` lines 475, 483, 485; Example 8, lines 646, 650)**
   - *Source statement*: `main.tex` line 475 writes $\mathcal{N}_{\mathrm{Pauli}}(\sigma_i) =
     p_0 \sigma_i + p_1 \sigma_i + p_2 \sigma_i + p_3 \sigma_i$ (before including Pauli conjugation
     at line 479), line 483 writes $\tilde{A}_s = (1 - 2(p_1 + p_2)) A_s + \frac{3}{2}(p_1 + p_2)$
     with $\Pi_1 = |0\rangle\langle 0|$, line 485 writes $p_2 > 1/2$ for bit-flip noise (where
     only $p_0, p_1 \neq 0$), and line 646 writes $\tilde{A}_s^{(2)} = (1/2 - p_2) A_s +
     (1/2 + p_2)/2$ for bit-flip noise.
   - *Discrepancy*: At pure bit-flip $p_1 = 1$ ($p_0 = p_2 = p_3 = 0$), line 483 gives $1/2 \neq 0$
     when $A_s = 1$ and $3/2 > 1$ when $A_s = 0$; at noiseless $p_2 = 0$, line 646 gives
     $\frac{1}{2} A_s + \frac{1}{4} \neq A_s$. The exact affine relations are
     $\tilde{A}_s = (1 - 2(p_1 + p_2)) A_s + (p_1 + p_2)$ and
     $\tilde{A}_s^{(2)} = (1 - 2 p_2) A_s + p_2$, with bit-flip threshold $p_1 > 1/2$ (line 485)
     and general Pauli threshold $p_1 + p_2 > 1/2$.
   - *Counterexamples & repairs*: `counterexample_pauli_literal_intercept`,
     `counterexample_example8_literal_bitFlip`, `quantumBinaryStochAcc_qubitPauliChannel`,
     `quantumBinaryStochAcc_qubitBitFlip`, `qubitBitFlip_slope_neg_iff`,
     `deriv_bitFlipAccCurve_div_depolAccCurve`, and `isIncompatibleNoise_depol_bitFlip_iff` in
     `QuantumStochastic.lean`.

5. **Pure-State Adversarial Overlap Bound and Unequal Ensemble Weights (Example 6, `main.tex` line 508; Example 7, line 551)**
   - *Source statement*: States $\min_i |(p_{-, i}/p_{+, i})\,\mathrm{Tr}(\sigma_i^+ \sigma_i^-)| \ge
     1 - \epsilon_{\max}$ (line 508) and $\min_i \mathrm{Tr}(\sigma_i^{f_0^+} \sigma_i^{f_0^-}) \ge
     1 - \epsilon_{\max}$ (line 551) as sufficient for $\tau(\sigma, \mathcal{N}(\sigma)) \le
     \epsilon_{\max}$ and $\tilde{A}_s = 1 - A_s$ under $\sigma_i^+ \leftrightarrow \sigma_i^-$.
   - *Discrepancy*: (a) Squaring $\sqrt{1 - \mathrm{Tr}(\sigma_i^+ \sigma_i^-)} \le \epsilon_{\max}$
     requires $1 - \epsilon_{\max}^2$ rather than $1 - \epsilon_{\max}$: at $\epsilon_{\max} = 9/25$,
     pure qubit states with $\mathrm{Tr}(\sigma^+ \sigma^-) = 16/25 = 1 - \epsilon_{\max}$ have trace
     distance $3/5 > \epsilon_{\max}$, so no $\epsilon_{\max}$-bounded perturbation yields
     $\tilde{A}_s = 1 - A_s$ for the Helstrom projector. (b) When $p_{+,i} \neq p_{-,i}$, weight
     ratios $p_{-,i}/p_{+,i} > 1$ allow $|(p_{-,i}/p_{+,i})\,\mathrm{Tr}(\sigma_i^+ \sigma_i^-)| \ge
     1 - \epsilon_{\max}^2 \ge 1 - \epsilon_{\max}$ while $\tau(\sigma_i^+, \sigma_i^-) >
     \epsilon_{\max}$, and swapping $\sigma_i^+ \leftrightarrow \sigma_i^-$ fails to yield
     $\mathcal{N}(\Sigma^+) = \Sigma^-$ or $\tilde{A}_s = 1 - A_s$ even when $\tau = 0$.
   - *Counterexamples & repairs*: `counterexample_example6_literal_unsquared_eps`,
     `counterexample_example6_unequal_weights`, and matched-weight $1 - \epsilon_{\max}^2$ repairs
     `traceDist_pureState_le_of_re_trace_mul_ge`, `quantumBinaryStochAcc_pureState_ensemble_swap`,
     and `featureCorrelatedAcc_pureState_intraClassSwap` in `QuantumStochastic.lean`.

6. **Feature-Correlated Quantum Ensemble Bounds (Example 7, `main.tex` lines 539, 555--560; Appendix C, line 1275)**
   - *Source statement*: States $\tilde{A}_s \le \frac{f_0}{1 - f_0}(1 - A_s)$ under the intra-class
     swap $\tilde{\Sigma}^{\pm +} = \Sigma^{\pm -}, \tilde{\Sigma}^{\pm -} = \Sigma^{\pm +}$, and
     bounds $|\tilde{A}_s - A_s| \le (2 f_0 + 1)\,\tau(\bar{\Sigma}_A, \bar{\Sigma}_B)$ using
     $\bar{\Sigma}_A, \bar{\Sigma}_B$ in lines 559--560.
   - *Discrepancy*: (a) If $\Sigma^{\pm \beta}$ directly encodes the true class $c$ independently of
     $F_0$, $A_s = \tilde{A}_s = 1$, violating $1 \le 0$. (b) $\bar{\Sigma}_A - \bar{\Sigma}_B$
     weights the $(+-, -+)$ sector by $2 - 4 f_0$ rather than proportional to $1 - f_0$, so
     $\bar{\Sigma}_A = \bar{\Sigma}_B$ can occur while $|\tilde{A}_s - A_s| > 0$.
   - *Counterexamples & repairs*: `counterexample_example7_unconstrained_states`,
     `counterexample_example7_literal_barSigma` ($f_0 = 3/5 > 1/2$), and amended bounds
     `featureCorrelatedAcc_intraClassSwap_le`, `featureCorrelatedAcc_intraClassSwap_le_of_featureOnly`,
     and `abs_featureCorrelatedAcc_sub_le_traceDist` in `QuantumStochastic.lean`.

7. **Multiclass Margin Condition, Non-Orthogonal Centroid Clustering, and Quantile Equality (Section 3.1.2, Theorem 20; `main.tex` lines 585--620)**
   - *Source statement*: States $\tau(\sigma, \rho) < \delta_{\sigma_{\min}}(1 -
     \sqrt{1 - \delta_{\sigma_{\min}}^2})$ as sufficient for $A^* = 1$ without restricting
     $p_{\sigma_{\min}} \ge 1/2$ (lines 585--590), applies Theorem 20 (referred to as "Theorem 3" in the source prose) to quantum clustering
     $H_k(\sigma) = 1 - \tau(\sigma, C_k)$ (identifying $H_k(\sigma) = \mathrm{Tr}(|C_k\rangle\langle
     C_k|\,\sigma)$ at line 598) without constraining inter-centroid trace distances $\tau(C_j, C_k)$
     (lines 592--608), and asserts exact equality $a = A^* = \int_{p_a}^1 P_\sigma(p_A)\,dp_A$ when
     $\tau < \delta_{p_a}(1 - \sqrt{1 - \delta_{p_a}^2})$ (lines 612--620).
   - *Discrepancy*: (a) In $K$-class classification with $K \ge 3$, a winning class can have
     $p_\sigma < 1/2$ while $\delta_\sigma = |p_\sigma - 1/2| > 0$, allowing two nearly tied classes
     below $1/2$ to swap order under an arbitrarily small trace-distance perturbation. (b) Unlike
     POVM outcome probabilities, clustering scores $H_k(\sigma) = 1 - \tau(\sigma, C_k)$ do not sum
     to $1$ across $k$ (and coincide with $\mathrm{Tr}(|C_k\rangle\langle C_k|\,\sigma)$ only when
     both $\sigma$ and $C_k$ are pure states); if centroids lie close together
     ($\tau(C_0, C_1) < 2\tau(1)$), strict argmax flips within $\tau(\sigma, \rho) < \tau(1)$ even
     at $p_{\min} = 1$. (c) The quantile hypothesis only covers the mass $a$ with $p_\sigma \ge p_a$,
     giving $a \le A^*$ when $p_a \ge 1/2$ (strict $a < A^*$ when remaining points are unperturbed or
     still invariant), while $p_a < 1/2$ permits $A^* < a$ by (a).
   - *Counterexamples & repairs*: `counterexample_theorem3_submajority_three_class` (`Matrix (Fin 3)
     (Fin 3) ℂ` at $p_\sigma = 2/5$), `counterexample_cluster_nonOrthogonal_centroids` (`Matrix
     (Fin 2) (Fin 2) ℂ` pure centroids with $\tau(C_0, C_1) = 80/1601 < \tau(1)$),
     `counterexample_quantile_literal_equality` (both $a = 3/4 < 1 = A^*$ for $p_a = 4/5$ and
     $A^* = 0 < 1 = a$ for $p_a = 2/5$), repaired `pcRobustness_eq_one_of_traceDist_lt_marginTauBound`
     ($p_{\min} \ge 1/2$), `clusterScore_pureState_eq`,
     `cluster_pcRobustness_eq_one_of_traceDist_lt_marginTauBound` (`hOrth : τ(C_j, C_k) = 1`), and
     `quantile_le_pcRobustness_of_traceDist_lt_marginTauBound` ($a \le A^*$) in
     `AbsenceOfTradeoffs.lean`.

8. **Linear Loss Non-Robust Prefactor, Single-Qubit Sign, and Cross-Class Tie Boundary (Section 3.2, `main.tex` lines 723, 769; Example 9, lines 803--806; Example 10, line 818)**
   - *Source statement*: Defines $L_{\bar{R}} = -\frac{M - K}{M}\sum_{i_{\bar{R}}=1}^{M-K} c_i
     H(\sigma_{i_{\bar{R}}})$ alongside $L = \frac{K}{M} L_R + \frac{M - K}{M} L_{\bar{R}}$ (lines
     718, 723, and similarly line 769), writes $L = \frac{1}{12}\mathrm{Tr}(\mathcal{M} Z)$ and
     $\tilde{L} = -\frac{83}{120}\mathrm{Tr}(\mathcal{M} Z)$ in Example 9 (lines 803--804), and in
     Example 10 writes non-strict cross-class proximity $\tau(\sigma_i^\pm, \mathcal{N}(\sigma_i^\mp))
     \le p_{\sigma_i} - 1/2$ at line 818 (versus strict $<$ at line 808).
   - *Discrepancy*: (a) Matching line 718 requires the sub-average prefactor $-\frac{1}{M - K}$
     rather than $-\frac{M - K}{M}$. (b) In Example 9, evaluating the linear-loss expressions at
     `main.tex` lines 751--752 on the states at lines 782--792 gives
     $L = +\frac{1}{24}\mathrm{Tr}(\mathcal{M} Z)$ and
     $\tilde{L} = +\frac{83}{240}\mathrm{Tr}(\mathcal{M} Z)$ with the same positive sign, so
     $\mathcal{M} = |1\rangle\langle 1| - |0\rangle\langle 0|$ minimizes both simultaneously;
     exchanging $|0\rangle\langle 0|$ and $|1\rangle\langle 1|$ in the perturbed states restores the
     intended opposite sign $-\frac{83}{240}\mathrm{Tr}(\mathcal{M} Z)$. (c) In Example 10, at exact
     equality $\tau(\sigma_i^\pm, \mathcal{N}(\sigma_i^\mp)) = p_{\sigma_i} - 1/2 = 1/2$, perturbed
     states can all satisfy $\mathrm{Re}\,\mathrm{Tr}(E_1 \mathcal{N}(\sigma_i)) = 1/2$, forcing
     any threshold sign convention to assign the same label to all four states and giving
     $\tilde{L} = 0 \neq 4$.
   - *Counterexamples & repairs*: `counterexample_literal_nonRobustPart_prefactor`,
     `empiricalLinearLoss_eq_weighted_sum`, `qubit_literal_losses_eq`,
     `counterexample_qubit_literal_sign_minimizes_both`, `qubit_swapped_tradeoff`,
     `counterexample_example10_tie_boundary`, and repaired strict-$<$
     `quantum_fourState_crossClass_signLinearLoss_neg` in `LinearLoss.lean`.

9. **Feature-Coupling in Conjecture 1, Bloch-Ensemble Formula, and Nonlinear $K$-Lipschitz Bound (Section 3.3, `main.tex` lines 870, 881, 910--912, 983)**
   - *Source statement*: Conjecture 1 (line 870) bounds $\tilde{A} < g(k_\Lambda, \gamma_\Lambda, a)$
     without restricting $h$ to depend on $f_\Lambda$; Example 11 writes
     $\mathrm{sgn}(\cos(\theta_0^2 / 2) - 1/2)$ at line 881 and $(1/d)\mathrm{sgn}(\sum_{l=1}^d
     f_l(\sigma))$ with `"sum"` converging to delta functions at $\pm |\xi|$ at lines 910--912;
     Example 12 (line 983) bounds the $K$-Lipschitz nonlinear loss difference by
     $2 K |\mathbf{E}[c(\sigma)\sum_{l \in \bar{R}} H_l(\sigma)]|$ with the absolute value outside
     the expectation.
   - *Discrepancy*: (a) An unconstrained classifier reading an independent unperturbed qubit achieves
     $A = \tilde{A} = 1$ in the presence of a useful non-robust feature. (b) In Example 11, the display
     at `main.tex` line 881 is $\mathrm{sgn}(\cos^2(\theta_0/2) - 1/2) = \mathrm{sgn}(\frac{1}{2}\cos\theta_0)$, and lines
     910--912 concentrate the average $\frac{1}{d}\sum_{l=1}^d f_l(\sigma)$ (having the same sign as
     $\sum_{l=1}^d f_l(\sigma)$). (c) For $g(u) = |u|$ ($K = 1$) with zero-mean sign-changing
     $c \sum_{l \in \bar{R}} H_l$, the LHS of the display at `main.tex` line 983 can equal $1$ while the outer expectation
     vanishes.
   - *Counterexamples & repairs*: `exists_unconstrained_high_robust_accuracy_with_nonRobust_feature`,
     `ciRobustAccuracy_le_of_feature_sign_classifier`,
     `re_trace_pureVecDensity_zero_mul_blochQubitState`, `re_trace_blochZObservable_mul_blochQubitState`,
     `ensemble_error_le_of_uncorrelated_weak_features`, `tendsto_ensemble_variance_bound_zero`,
     `counterexample_example12_lipschitz_abs`, and repaired `lipschitz_feature_loss_diff_le`
     ($2 K \mathbf{E}[|c(\sigma)\sum_{l \in \bar{R}} H_l(\sigma)|]$, recovering
     `lipschitz_feature_loss_diff_le_abs_integral_of_nonneg` and
     `lipschitz_feature_loss_diff_le_abs_integral_of_nonpos` under constant sign) in
     `FeaturesAndDynamics.lean`.

10. **Neural ODE Jacobian Eigenvalue Contractivity and Input-Perturbation Inequality (Section 4, `main.tex` lines 1013, 1015)**
    - *Source statement*: Line 1013 claims that if all eigenvalues of the Jacobian $J = \partial f /
      \partial h$ have nonpositive real parts, the trajectories of $h(t)$ are contractive or
      non-expansive and initial perturbations do not grow uncontrollably with time. Line 1015 writes
      the Lipschitz stability condition $\|f(h_1, t) - f(h_2, t)\| \le L \|h_1 - h_2\|
      \|f(\mathcal{N}_\delta(\sigma)) - f(\sigma)\|$.
    - *Discrepancy*: (a) Nonpositive Jacobian eigenvalue real parts do not prevent transient or
      unbounded polynomial separation when $J$ has a nontrivial Jordan block, as illustrated by the
      nilpotent linear ODE $\dot{h} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} h$ on
      $\mathbb{R}^2$: every complex eigenvalue is $0$ ($\mathrm{Re}(\mu) \le 0$), yet trajectories
      $h_1(t) = (t, 1)$ and $h_2(t) = (0, 0)$ satisfy $\|h_1(T) - h_2(T)\| = \sqrt{T^2 + 1} >
      \|h_1(0) - h_2(0)\| = 1$ for all $T > 0$ and diverge as $T \to \infty$. Euclidean
      non-expansiveness holds under the dissipative condition
      $\langle f_1(t) - f_2(t), h_1(t) - h_2(t) \rangle \le 0$. (b) Multiplying $L \|h_1 - h_2\|$ by
      $\|f(\mathcal{N}_\delta(\sigma)) - f(\sigma)\|$ fails already for the $1$-Lipschitz vector
      field $f(\sigma, t, h) = h$ under zero perturbation $\mathcal{N}_\delta(\sigma) = \sigma$ (and
      at $L = 1$ under small nonzero perturbations); bounded input-perturbation stability requires
      Lipschitz continuity in $h$ together with bounded input discrepancy, yielding exponential
      Grönwall growth control.
    - *Counterexamples & repairs*: `counterexample_node_jacobian_eigenvalues_nonexpansive`,
      `counterexample_node_literal_lipschitz_product`, `node_contractive_of_dissipative`,
      `node_lipschitz_input_perturbation_bound`, and
      `node_lipschitz_input_perturbation_bound_of_eq_init` in `FeaturesAndDynamics.lean`.

## Source & Attribution

- **Title**: *Fundamental questions on robustness and accuracy for classical and quantum learning algorithms*
- **Author(s)**: Nana Liu
- **Copyright**: Copyright © 2026 Nana Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15079 (`arXiv:2602.15079v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions, lemmas, theorems, examples, and quantitative bounds in `arXiv:2602.15079v1` are
formalized under standard Lean axioms on shared upstream carriers:

- Probability distributions and expectations on `MeasureTheory.Measure` and discrete `PMF`;
- Finite-dimensional quantum states (`Matrix.IsDensityMatrix` from
  `PaperLib.InformationTheory.QuantumEntropy.Gibbs`), rank-one pure states
  (`Matrix.pureVecDensity` from `PaperLib.InformationTheory.QuantumEntropy.Bipartite`),
  quantum effects, POVMs, and Kraus channels / adjoint maps (`Matrix.IsEffect`, `Matrix.IsPOVM`,
  `Matrix.krausChannel`, `Matrix.adjointMap` from
  `PaperLib.InformationTheory.QuantumEntropy.QuantumChannels`), quantum trace distance
  (`Matrix.traceDist` from `PaperLib.InformationTheory.QuantumEntropy.Fidelity`), and the
  Holevo--Helstrom optimal projector and pure-state trace-distance identities
  (`Matrix.helstromProjector`, `Matrix.traceDist_pureVecDensity_eq` from
  `PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom`);
- Single-qubit Pauli operators (`TauCeti.pauli`), Gaussian error functions (`TauCeti.Real.erf`),
  real Gaussian measures (`ProbabilityTheory.gaussianReal`), Kronecker tensor products
  (`Matrix.kronecker`), Lipschitz maps (`LipschitzWith`), inner-product-space derivatives
  (`HasDerivAt`), and ODE Grönwall bounds (`Mathlib.Analysis.ODE.Gronwall.gronwallBound`).

Where compiled statements in `arXiv:2602.15079v1` omit a hypothesis or contain an algebraic/sign
slip (documented with compiling counterexamples in `## Formalization Notes`), the module proves both the sharp
amended statement and the counterexample on the paper's intended carriers. Minor typographical
conventions in the prose—such as the reversed inequality symbol in the trade-off prose sentence at
`main.tex` line 390 (versus lines 400, 409, 422, 434, 1157, 1175, and 1212--1216) and writing
$\cos(\theta_0^2 / 2)$ for $\cos^2(\theta_0 / 2) = (1 + \cos\theta_0) / 2$ at line 881—follow the
mathematically consistent definitions used in the paper's derivations. Section 4's qualitative survey
remarks on Hamilton--Jacobi--Bellman PDEs and physics-informed neural networks contain no formal
claims; its explicit gradient-flow, continuous-depth ODE stability (dissipative contraction, Grönwall
input-perturbation stability, and Jacobian/Lipschitz counterexamples), feedback-control, and
minimax adversarial risk claims (lines 1005, 1011--1015, 1021, 1028) are formalized in
`FeaturesAndDynamics`.

## Module Map

- `Papers/arxiv_2602_15079/Definitions.lean`: Section 2 (Definitions 1--16, including Section 2.2.1 on
  $1\text{-}0$ loss) local and global losses, global loss minimizers, generalization and
  approximation error, excess risk decomposition $E_L = G_L + A_L$, relevant and irrelevant
  perturbations, corrupted-instance / prediction-change / error-region robust losses and $1\text{-}0$
  accuracies (measure-theoretic and stochastic `PMF`), and adversarial perturbation radii
  $\tilde{\Delta}, \Delta^*, \bar{\Delta}$.
- `Papers/arxiv_2602_15079/ClassifierTradeoffs.lean`: Section 3.1, Section 3.1.3, and Appendices
  A--B exact binary decomposition $\tilde{A} = 1 - A - A^* + 2 P(\tilde{h} = h \wedge h = c)$,
  unbiased binary and $K$-class accuracy--robustness identities (Theorem 17, referred to as
  "Theorem 1" in prose), single-class biased classifier identity (Theorem 18), infinite- and
  finite-sampling depolarization corollaries, and No Free Lunch pushforward identities
  $\tilde{L}_{\mathcal{D}_1} = L_{\mathcal{D}_2}$ and $\tilde{A}_1 = A_2$.
- `Papers/arxiv_2602_15079/DeterministicExamples.lean`: Section 3.1.1 and Appendix C (Examples 1--2)
  accuracy--robustness trade-off predicate, exact Gaussian tail identity via `TauCeti.Real.erf`,
  classical coordinate-versus-averaged-Gaussian trade-off, and the universal feature-swap trade-off
  theorem ($p > 1/2 \wedge A_1 > A_2 \implies \tilde{A}_1 < \tilde{A}_2$).
- `Papers/arxiv_2602_15079/QuantumObservableExamples.lean`: Section 3.1.1 and Appendix C (Examples
  3--4) local product-state Hamiltonian expectations, genuine $(d + 1)$-qubit conditional-i.i.d.
  Chebyshev concentration trade-offs, and general multi-observable quantum feature trade-off theorems
  and two-qubit realizations.
- `Papers/arxiv_2602_15079/QuantumStochastic.lean`: Section 3.1.1, Section 3.1.3, and Appendix D
  Born-rule binary POVM classifiers, Kraus measurement/state duality via `Matrix.krausChannel` and
  `Matrix.adjointMap`, Lemma 19 (Eq. (31), trace-distance upper bound and Helstrom
  projector saturation), single-qubit Pauli and $d$-dimensional depolarizing channels (Example 5),
  pure-state adversarial overlap thresholds (Example 6), feature-correlated quantum ensemble swaps
  (Example 7), incompatible noise (Definition 21) and depolarization-versus-bit-flip incompatibility
  (Example 8), and quantum adversarial examples.
- `Papers/arxiv_2602_15079/AbsenceOfTradeoffs.lean`: Section 3.1.2 trace-distance margin bound for
  $A^* = 1$ on canonical `Matrix.IsPOVM` classifiers (Theorem 20, referred to as "Theorem 3" in
  prose), quantum clustering models, and quantile bounds $a \le A^*$.
- `Papers/arxiv_2602_15079/LinearLoss.lean`: Section 3.2 empirical robust/non-robust linear loss
  decomposition, quantum linear loss difference
  $L - \tilde{L} = \mathrm{Re}\,\mathrm{Tr}(\mathcal{M}(T^- - T^+))$ (Theorem 22), two-perturbation
  differences, and Examples 9--10.
- `Papers/arxiv_2602_15079/FeaturesAndDynamics.lean`: Section 3.3 quantum features $f_\Lambda$,
  $k$-useful and $\gamma$-robust features (Definitions 23--25), feature-dependent robustness accuracy
  bounds (Conjecture 1 analysis), Bloch-sphere pure-qubit observables ($\lambda_0, \lambda'_0$) and
  weak-feature Chebyshev ensemble concentration (Example 11), linear and $K$-Lipschitz nonlinear
  feature loss bounds (Example 12), and Section 4 gradient-flow dissipation, dissipative and Grönwall
  ODE stability bounds, and minimax adversarial risk.
- `Papers/arxiv_2602_15079.lean`: Top-level umbrella module re-exporting all eight leaf modules.
