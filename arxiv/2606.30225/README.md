# Formalization of *Fast Adaptive Tensor Methods Under Local Smoothness* (`arXiv:2606.30225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `document.tex`
of Sadok Jerad, *Fast Adaptive Tensor Methods Under Local Smoothness*, `arXiv:2606.30225v1`
(submitted 2026-06-29). Every note is paired with an amended statement proved under standard Lean
axioms and a concrete counterexample on `EuclideanSpace ℝ (Fin n)` inside
`namespace Papers.arxiv_2606_30225`.

---

### 1. Regularization Factor $\sigma_k$ in the Subproblem Gradient Condition

- **Source location**: `document.tex`, lines 272–274, line 325, and
  lines 425–438 (Lemma 2.6).
- **Note**: Eq. (2.11) writes the approximate model-minimization
  gradient condition as
  $$\|\nabla_s^1 T_{f,p}(x_k, s_k)\| \le \theta_1 \frac{\max(\varsigma, \|g_k\|) \|s_k\|^p}{p!}$$
  without the regularization parameter $\sigma_k$, whereas line 325 notes that Eq. (2.11)
  holds at any local minimizer of $m_k$ with $\theta_1 > 1$ (and in fact for all $\theta_1 \ge 1$,
  since $\nabla_s^1 m_k(s_k) = 0$ gives
  $\|\nabla_s^1 T_{f,p}(x_k, s_k)\| = \sigma_k \max(\varsigma, \|g_k\|) \|s_k\|^p / p!$),
  and line 436 in the proof of Lemma 2.6 explicitly substitutes
  $\|\nabla_s^1 T_{f,p}(x_k, s_k)\| \le \theta_1 \sigma_k \max(\varsigma, \|g_k\|) \|s_k\|^p / p!$.
  Without the $\sigma_k$ factor, the subproblem can be infeasible when $\sigma_k$ is large and
  violates inequality Eq. (2.23) of Lemma 2.6 when $\sigma_k$ is small.
- **Resolution & Lean declarations**:
  - `IsARpLSStepAt` (`Basic.lean`) includes the factor $\sigma_k$ in the gradient stopping
    condition, `IsLocalMin.norm_gradient_taylorModel_le` (`Basic.lean`) verifies that every local
    minimizer of `regModel` satisfies this condition for $\theta_1 \ge 1$, and
    `norm_gradient_add_le` / `IsARpLSRunUpTo.norm_gradient_add_le` (`LocalSmoothness.lean`) prove
    Lemma 2.6.
  - `no_step_unscaled_subproblem` and `counterexample_unscaled_norm_gradient_add_le`
    (`Counterexamples.lean`) exhibit quadratic objectives on `EuclideanSpace ℝ (Fin 1)` where the
    unscaled condition admits no valid step (for $p = 1$, $\sigma_0 = 8$) and violates
    Eq. (2.23) (for $p = 2$, $\sigma_0 = 1/10$).

---

### 2. Regularization Parameter Update When Rejected by Step or Gradient Tests

- **Source location**: `document.tex`, lines 276–307 (Algorithm 1).
- **Note**: Lines 279 and 284 set `REJECT = TRUE` and jump directly to Line 8 and Line 9 whenever either the step-length test
  Eq. (2.12) or the next-gradient test Eq. (2.13) triggers, even if the
  decrease ratio $\rho_k$ in Eq. (2.14) satisfies $\rho_k \ge \eta_1$. In Eq. (2.15),
  however, the three displayed case guards are written as $(\rho_k \ge \eta_2 \land \neg\text{REJECT})$,
  $(\rho_k \in [\eta_1, \eta_2) \land \neg\text{REJECT})$, and $(\rho_k < \eta_1 \land \text{REJECT})$,
  leaving $(\rho_k \ge \eta_1 \land \text{REJECT})$ uncovered; meanwhile Lemmas 2.3 and 3.3 rely on
  every rejected iteration increasing $\sigma_k$ into $[\gamma_2 \sigma_k, \gamma_3 \sigma_k]$.
- **Resolution & Lean declarations**:
  - `IsARpLSStepAt` (`Basic.lean`) conditions the third branch $[\gamma_2 \sigma_k, \gamma_3 \sigma_k]$
    on `ARpLSReject` (rejection at any of the three tests).
  - `counterexample_reject_with_acceptanceRatio_ge` (`Counterexamples.lean`) exhibits $f(z) = z_0^4$
    on `EuclideanSpace ℝ (Fin 1)` ($p = 2$, $x_0 = 1$, $s_0 = -1/3$, $\sigma_0 = 1/100$) satisfying
    Assumptions 1–4 and the subproblem conditions, where `ARpLSReject` holds via `ARpLSRejectGrad`
    while $\rho_0 = 65/54 \ge \eta_2 > \eta_1$.

---

### 3. Initial Regularization Lower Bound $\sigma_{\min} \le \sigma_0$ in Lemma 2.4

- **Source location**: `document.tex`, line 258, lines 295–306, and
  lines 381–406 (Lemma 2.4).
- **Note**: Algorithm 1 requires only $\sigma_0 > 0$ and $\sigma_{\min} > 0$ at
  initialization, and Eq. (2.15) enforces $\sigma_{j+1} \ge \sigma_{\min}$ only for
  indices $j + 1 \ge 1$. Line 405 of the proof of Lemma 2.4 uses $\sigma_k \ge \sigma_{\min}$ for
  all $k \ge 0$, which at $k = 0$ requires $\sigma_{\min} \le \sigma_0$.
- **Resolution & Lean declarations**:
  - `norm_step_le_muConst_div` (`LocalSmoothness.lean`) and downstream results invoking Lemma 2.4
    include the initialization hypothesis `hσ0 : σMin ≤ σ 0`.
  - `counterexample_norm_step_without_sigmaMin_le` (`Counterexamples.lean`) constructs a quartic
    objective on `EuclideanSpace ℝ (Fin 1)` ($p = 2$, $\sigma_0 = 1 < \sigma_{\min} = 10^6$)
    satisfying Assumptions 1–4 and all `ARp-LS` step conditions at $k = 0$ with $\|g_0\| \ge \epsilon$,
    yet $\|s_0\| = 5 > 2\sqrt{6} = \mu / \sigma_0^{1/2}$.

---

### 4. Logarithmic Factor $\log(\kappa_{\mathrm{up}} / \epsilon)$ vs. $\log(\kappa_{\mathrm{up}}) |\log \epsilon|$ for $\epsilon \in (e^{-2}, 1]$

- **Source location**: `document.tex`, lines 516–518 (Lemma 3.4),
  lines 544–575 (Theorem 3.1), lines 582–594 (Corollary 3.1), and lines 637–647
  (Theorem 3.2).
- **Note**: Lemma 3.4 bounds $|\mathcal{S}_k^{g\searrow}|$ using
  $\log(\kappa_{\mathrm{up}} / \epsilon) / \log 2 = (\log \kappa_{\mathrm{up}} + |\log \epsilon|) / \log 2$
  for $\epsilon \in (0, 1]$. When Theorem 3.1 (and Corollary 3.1 / Theorem 3.2) substitutes
  Lemma 3.4 into $|\mathcal{S}_k| = |\mathcal{S}_k^{\mathrm{decr}}| + |\mathcal{S}_k^{g\searrow}|$,
  it replaces $\log(\kappa_{\mathrm{up}} / \epsilon)$ (or $\log(D \kappa_{\mathrm{up}} / \epsilon)$
  in Theorem 3.2) with the product $\log(\kappa_{\mathrm{up}}) |\log \epsilon|$ (respectively
  $\log(D \kappa_{\mathrm{up}}) |\log \epsilon|$). For $\epsilon \in (e^{-2}, 1]$ (for instance at
  $\epsilon = 1$, which Algorithm 1 permits via $\epsilon \in (0, 1]$), $|\log \epsilon| < 2$ and
  $\log(\kappa_{\mathrm{up}}) |\log \epsilon|$ vanishes at $\epsilon = 1$, making the product
  strictly smaller than $\log(\kappa_{\mathrm{up}} / \epsilon)$. In the convex case (Theorem 3.2),
  the inequality $\log(D \kappa_{\mathrm{up}} / \epsilon) \le \log(D \kappa_{\mathrm{up}}) |\log \epsilon|$
  for $\epsilon \le e^{-2}$ additionally requires $D \kappa_{\mathrm{up}} \ge e^2$, which is ensured
  by assuming $1 \le D$ (since $\kappa_{\mathrm{up}} \ge 8 > e^2$).
- **Resolution & Lean declarations**:
  - `card_succFinset_le`, `iter_le_of_isARpLSRunUpTo`, and `iter_le_two` (`NonconvexAnalysis.lean`)
    retain $\log(\kappa_{\mathrm{up}} / \epsilon)$ unconditionally for all $\epsilon \in (0, 1]$,
    while `card_succFinset_le_of_le_exp_neg_two`, `iter_le_of_le_exp_neg_two`, and
    `iter_le_two_of_le_exp_neg_two` prove the product form as stated for $\epsilon \le e^{-2}$ using
    $\kappa_{\mathrm{up}} \ge 8$ (`eight_le_kappaUp`, `log_div_le_log_mul_abs_log`).
  - For Theorem 3.2 (`ConvexAnalysis.lean`), `card_succFinset_le_convex` and
    `iter_le_convex_of_isARpLSRunUpTo` retain $\log(\max(D, \epsilon) \kappa_{\mathrm{up}} / \epsilon)$
    unconditionally, `card_succFinset_le_convex_of_le_D` and `iter_le_convex_of_le_D` retain
    $\log(D \kappa_{\mathrm{up}} / \epsilon)$ under $\epsilon \le D$, and the product-logarithm
    specializations `card_succFinset_le_convex_of_le_D_and_exp_neg_two` and
    `iter_le_convex_of_le_D_and_exp_neg_two` require $1 \le D$ (ensuring $D \kappa_{\mathrm{up}} \ge 8 > e^2$)
    in addition to $\epsilon \le e^{-2}$, rather than only $\epsilon \le D$.
  - `exists_log_div_gt_log_mul_abs_log` (`Counterexamples.lean`) shows the scalar inequality
    reversal at $\epsilon = 1$, and `counterexample_nonconvex_succFinset_without_exp_neg_two`
    (`NonconvexCounterexample.lean`) constructs a four-step `AR6-LS` trajectory on a $C^6$
    objective on `EuclideanSpace ℝ (Fin 4)` at $\epsilon = 1$ satisfying Assumptions 1–4,
    $\sigma_{\min} \le \sigma_0$, and $\|g_i\| \ge \epsilon$ for $0 \le i \le 3$, for which
    $|\mathcal{S}_3| = 4$ exceeds the literal product-logarithm right-hand side ($\approx 3.775$).

---

### 5. Regime $\epsilon \le D$ (and $1 \le D$ for Product-Log) in Convex Gradient-Halving Lemma 3.6 and Theorem 3.2

- **Source location**: `document.tex`, lines 624–631, lines 637–647 (Theorem 3.2), and Appendix A.3,
  lines 866–869.
- **Note**: In Eq. (A.2), the proof bounds
  $\max(\varsigma D / \epsilon, 1) \le D / \epsilon$ using $\varsigma \le 1$. When $D < \epsilon$,
  however, $D / \epsilon < 1 \le \max(\varsigma D / \epsilon, 1)$, and $\log(D \kappa_{\mathrm{up}} / \epsilon)$
  can become arbitrarily negative when $D \ll \epsilon$. Moreover, as noted in Note 4, passing from
  $\log(D \kappa_{\mathrm{up}} / \epsilon)$ to the product form $\log(D \kappa_{\mathrm{up}}) |\log \epsilon|$
  in Theorem 3.2 requires $1 \le D$ (ensuring $D \kappa_{\mathrm{up}} \ge 8 > e^2$) in addition to
  $\epsilon \le e^{-2}$, rather than only $\epsilon \le D$.
- **Resolution & Lean declarations**:
  - `card_succGradDecrFinset_le_convex` (`ConvexAnalysis.lean`) replaces $D$ by $\max(D, \epsilon)$
    so the bound holds unconditionally for all $D > 0$ and $\epsilon \in (0, 1]$, and
    `card_succGradDecrFinset_le_convex_of_le_D` specializes directly to Eq. (3.13)
    whenever $\epsilon \le D$. Similarly, in Theorem 3.2, `card_succFinset_le_convex_of_le_D` and
    `iter_le_convex_of_le_D` require only $\epsilon \le D$, whereas the product-log specializations
    `card_succFinset_le_convex_of_le_D_and_exp_neg_two` and
    `iter_le_convex_of_le_D_and_exp_neg_two` require $1 \le D$ in addition to $\epsilon \le e^{-2}$.
  - `counterexample_card_succGradDecrFinset_convex_without_le_D` (`Counterexamples.lean`) exhibits
    $f(z) = 10^8 z_0^2$ on `EuclideanSpace ℝ (Fin 1)` with $D = 10^{-4}$ and $\epsilon = 1$, where
    Assumptions 1–6 hold and $f(x_0) - f_\star = 1 \ge \epsilon$, yet the literal right-hand side of
    Eq. (3.13) is negative while $|\mathcal{S}_0^{g\searrow}| = 0$.

---

### 6. Scaling Factor $\kappa_C^{-1}$ in the Convex Complexity Constant $\kappa_{\star,\mathrm{convex}}$

- **Source location**: `document.tex`, lines 637–700 (Theorem 3.2).
- **Note**: In the proof of Theorem 3.2, line 676 sets
  $\kappa_C = \eta_1 / ((p+1)!(2 D \kappa_{\mathrm{sup}})^{(p+1)/p} (\varsigma \sigma_{\max})^{1/p})$
  and $\nu_t = \kappa_C^p \alpha_t$. Line 683 (Eq. (3.17)) then writes
  $$\left(\frac{1}{\nu_0^{1/p}} + \frac{t}{p}\right)^p = \frac{(t + p)^p}{\nu_0 p^p},$$
  whereas $(1/\nu_0^{1/p} + t/p)^p = (p + t \nu_0^{1/p})^p / (\nu_0 p^p) \ge (t/p)^p$, which yields
  $\nu_t \le (p/t)^p$ and hence $\alpha_t = \kappa_C^{-p} \nu_t \le \kappa_C^{-p} (p/t)^p$,
  giving $|\mathcal{S}_k^{\mathrm{decr},S}| \le p \kappa_C^{-1} \epsilon^{-1/p} + 1$ rather than
  $p (f(x_0) - f_\star)^{1/p} \epsilon^{-1/p} + 1$ (note also that the latter expression would not
  be scale-invariant under rescaling coordinates/norms and $D$, and line 649 writes $+\eta_1$
  rather than $+\eta_1 \varsigma$ in the numerator of $\kappa_{\star,\mathrm{convex}}$ when adding
  $+1$).
- **Resolution & Lean declarations**:
  - `kappaStarConvex` (`Basic.lean`) and `card_smallGradDecrFinset_le`,
    `card_succFinset_le_convex`, `iter_le_convex_of_isARpLSRunUpTo`,
    `card_succFinset_le_convex_of_le_D`, `iter_le_convex_of_le_D`,
    `card_succFinset_le_convex_of_le_D_and_exp_neg_two`, and
    `iter_le_convex_of_le_D_and_exp_neg_two` (`ConvexAnalysis.lean`) bound
    $p \kappa_C^{-1} = p (p+1)! (2 D \kappa_{\mathrm{sup}})^{(p+1)/p} (\varsigma \sigma_{\max})^{1/p} / \eta_1$
    by $p (p+1)! (2 D \kappa_{\mathrm{sup}})^{(p+1)/p} (\varsigma \sigma_{\max})^{1/p} / (\eta_1 \varsigma)$
    (using $\varsigma \le 1$) and combine it over the common denominator $\eta_1 \varsigma$
    alongside $+1 = \eta_1 \varsigma / (\eta_1 \varsigma)$.
  - `counterexample_convex_without_kappaC` (`Counterexamples.lean`) constructs a convex quadratic
    $f(z) = 10^{-20} z_0^2$ on `EuclideanSpace ℝ (Fin 1)` ($p = 2$, $D = 10^{10} \ge 1$,
    $\epsilon = 1/10 \le e^{-2}$, $k = 100000$) satisfying Assumptions 1–6 and $f(x_i) - f_\star \ge \epsilon$
    for all $i \le k$, where both the successful-iteration bound and the total-iteration bound fail
    when `kappaStarConvex` is replaced by the literal preprint formula `kappaStarConvexSource`.

## Source & Attribution

- **Title**: *Fast Adaptive Tensor Methods Under Local Smoothness*
- **Author(s)**: Sadok Jerad
- **Copyright**: Copyright © 2026 Sadok Jerad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30225 (`arXiv:2606.30225v1`, submitted 2026-06-29); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical theory of Sadok Jerad's preprint *Fast Adaptive Tensor
Methods Under Local Smoothness* (`arXiv:2606.30225v1`,
`document.tex`, submitted 2026-06-29) inside
`namespace Papers.arxiv_2606_30225` **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom or external axioms.

- **Formalized sections**: Section 2 (*Adaptive Regularization Methods with Local Smoothness*,
  Assumptions 1–4, Algorithm `ARp-LS`, and Lemmas 2.1–2.6), Section 3.1 (*Non-convex case*,
  Lemmas 3.1–3.4, Theorem 3.1, and Corollary 3.1), Section 3.2 (*Convex case*, Assumptions 5–6,
  Lemmas 3.5–3.6, and Theorem 3.2), and Appendix A (*Missing Proofs* for Lemmas 2.1, 2.2, and 3.6).
- **Ambient carrier**: All analytical definitions and complexity theorems are stated on a general
  complete real inner product space `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`,
  reusing Mathlib's `gradient`, `iteratedFDeriv`, and `ConvexOn` together with
  `Optimization.iteratedDirectionalDeriv` and `Optimization.highOrderTaylorPoly` from
  `PaperLib.Optimization.HighOrder.Taylor`, and are instantiated on `EuclideanSpace ℝ (Fin n)`.
- **Out of scope**: Section 4 (*Numerical Illustration*) describes empirical Julia benchmark runs
  comparing `AR2-LS`, `AR2`, `AN2C`, and `AN2CLS` on randomly generated regression instances and
  contains no formalizable theorems or propositions.
- **Statement discrepancies**: Six minor statement discrepancies in the preprint's subproblem
  stopping criterion, regularization update rule, step-bound initialization guard, logarithmic
  simplification for $\epsilon \in (e^{-2}, 1]$, convex diameter ratio guard, and small-gradient
  convex complexity constant are documented in `## Formalization Notes` alongside both the repaired
  theorems and concrete counterexamples on `EuclideanSpace ℝ (Fin n)`.

## Module Structure & Source Correspondence

- [`Papers/arxiv_2606_30225.lean`](Papers/arxiv_2606_30225/): top-level umbrella module re-exporting
  all six leaf modules.
- [`Basic.lean`](Papers/arxiv_2606_30225/Basic.lean):
  - Smoothness and directional-tensor assumptions (`HasLocalSmoothIteratedFDeriv`,
    `HasLowerBoundedDirectionalTensors`, corresponding to Assumptions 1–4).
  - $p$-th order Taylor model `taylorModel`, gradient-regularized model `regModel`, and decrease
    ratio `acceptanceRatio`, together with Fermat local-minimizer compatibility
    (`IsLocalMin.norm_gradient_taylorModel_le`).
  - `ARp-LS` parameter, rejection, step, and active-run predicates (`IsARpLSParameterSetting`,
    `ARpLSRejectStep`, `ARpLSRejectGrad`, `ARpLSReject`, `IsARpLSStepAt`, `IsARpLSRunUpTo`),
    successful-iteration partitions (`succFinset`, `succGradDecrFinset`, `succStepDecrFinset`,
    `succFinset_eq_union`), and complexity constants (`kappaSup`, `kappaUpgrad`, `muConst`,
    `sigmaMax`, `kappaUp`, `kappaStar`, `kappaStarTwo`, `kappaStarConvex`).
- [`LocalSmoothness.lean`](Papers/arxiv_2606_30225/LocalSmoothness.lean):
  - Grönwall gradient-growth bound (`gronwall_gradient_sub_le`) and sufficient $(p+1)$-st / 2nd
    derivative criterion for local smoothness (`hasLocalSmoothIteratedFDeriv_of_norm_iteratedFDeriv_le`,
    Lemma 2.1).
  - Local Taylor function and gradient error bounds (`abs_sub_taylorModel_le`,
    `norm_gradient_sub_gradient_taylorModel_le`, Lemma 2.2).
  - Total-vs-successful iteration count bound (`le_card_succFinset_mul_add_log`, Lemma 2.3).
  - Lagrange polynomial positive-root bound (`lagrange_poly_root_bound`) and trial-step norm bound
    (`norm_step_le_muConst_div`, Lemma 2.4).
  - Model decrease lower bound (`sub_taylorModel_ge`, Lemma 2.5) and trial-point gradient bound
    (`norm_gradient_add_le`, `IsARpLSRunUpTo.norm_gradient_add_le`, Lemma 2.6).
- [`NonconvexAnalysis.lean`](Papers/arxiv_2606_30225/NonconvexAnalysis.lean):
  - Rejection-test thresholds (`not_arpLSRejectStep_of_le_sigma`, `not_arpLSRejectGrad_of_le_sigma`,
    Lemmas 3.1–3.2) and uniform regularization bound (`sigma_le_sigmaMax`, Lemma 3.3).
  - Successful gradient-halving bound (`card_succGradDecrFinset_le`, Lemma 3.4) and step-decrease
    bound (`card_succStepDecrFinset_le`).
  - Nonconvex iteration complexity (`card_succFinset_le`, `iter_le_of_isARpLSRunUpTo` for all
    $\epsilon \in (0, 1]$, plus `card_succFinset_le_of_le_exp_neg_two` and
    `iter_le_of_le_exp_neg_two` for $\epsilon \le e^{-2}$, Theorem 3.1) and the $p = 2$
    specializations (`iter_le_two`, `iter_le_two_of_le_exp_neg_two`, Corollary 3.1).
- [`ConvexAnalysis.lean`](Papers/arxiv_2606_30225/ConvexAnalysis.lean):
  - Convex suboptimality-gradient bound (`sub_le_mul_norm_gradient_of_convexOn`,
    `sub_le_mul_norm_gradient_of_isARpLSRunUpTo`, Lemma 3.5).
  - Convex gradient-halving cardinality bound (`card_succGradDecrFinset_le_convex`,
    `card_succGradDecrFinset_le_convex_of_le_D`, Lemma 3.6).
  - Nesterov power-recurrence estimate (`nesterov_rpow_rec_upper`), large/small gradient index-set
    decomposition (`largeGradDecrFinset`, `smallGradDecrFinset`, `card_largeGradDecrFinset_le`,
    `card_smallGradDecrFinset_le`), and convex iteration complexity (`card_succFinset_le_convex`,
    `iter_le_convex_of_isARpLSRunUpTo`, `card_succFinset_le_convex_of_le_D`,
    `iter_le_convex_of_le_D`, plus the product-log specializations
    `card_succFinset_le_convex_of_le_D_and_exp_neg_two` and
    `iter_le_convex_of_le_D_and_exp_neg_two` under $1 \le D$ and $\epsilon \le e^{-2}$, Theorem 3.2).
- [`Counterexamples.lean`](Papers/arxiv_2606_30225/Counterexamples.lean) and
  [`NonconvexCounterexample.lean`](Papers/arxiv_2606_30225/NonconvexCounterexample.lean):
  - Joint non-degenerate two-dimensional convex execution (`anisotropicQuadTwoDim`,
    `exists_anisotropic_two_dim_run` on `EuclideanSpace ℝ (Fin 2)`) simultaneously inhabiting the
    hypotheses of Lemma 2.1, Theorem 3.1, Corollary 3.1, and Theorem 3.2.
  - Concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 4)` for all
    six statement discrepancies recorded in `## Formalization Notes`.
