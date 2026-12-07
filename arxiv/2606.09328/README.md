# Parameter estimation in generalized fractional neuronal models (`arXiv:2606.09328v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari
- **Source**: [arXiv:2606.09328](https://arxiv.org/abs/2606.09328) (`arXiv:2606.09328v1`, `manuscript-final.tex`)
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers the complete analytical theory of Sections 1–2 and the numerical discretization schemes of Section 3.1 (Algorithm 1) in `arXiv:2606.09328v1`:

- **Model & Estimators (`Papers/arxiv_2606_09328/Model.lean`)**: joint finite-dimensional stationary-increment driving processes (`HasStationaryIncrements`), the Ornstein–Uhlenbeck input process $\eta_t$ solving $\mathrm{d}\eta_t = \Theta(b - \eta_t)\,\mathrm{d}t + \sigma\,\mathrm{d}G_t$ with $\eta(0) = 0$ (Eq. (2.1)) pathwise, the generalized fractional neuronal potential and normalized state process $V_t$ governed by the Marchaud–Caputo differential equation $D_{0^+, \mathrm{MC}}^\alpha V_t = A V_t + \eta(t)$ (`marchaudCaputoDeriv_fractionalNeuronalState`), the stabilized auxiliary process $\tilde V_t = V_t - E_\alpha(A t^\alpha)$, the small-time estimators $(\hat\alpha, \hat A)$, the latent noise estimators `hatEtaProxy` and drift-compensated `hatEtaCorrected`, exact L1 mesh quadrature for trajectory observations, and the canonical fractional-Brownian neuronal realization (`exists_fbm_fractionalNeuronalSystem`).
- **Discretization Schemes (`Papers/arxiv_2606_09328/Discretization.lean`)**: Algorithm 1 from Section 3.1, comprising the Euler–Maruyama recurrence (`eulerMaruyamaNoise` and literal printed `eulerMaruyamaNoisePaper`) and the L1 Caputo / Marchaud–Caputo quadrature recurrence for $V(n \Delta t)$ (`l1NeuronalScheme`, `marchaudCaputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`).
- **Small-Time Parameter Consistency (`Papers/arxiv_2606_09328/Consistency.lean`)**: Theorem 2.3 and Remark 2.2, proving small-time Taylor remainder bounds for $1 - V_t$, the log-ratio identity for $\hat\alpha$, explicit $O(t^\alpha)$ and $O(t^\alpha \lvert \log t \rvert)$ pathwise and almost-sure bounds on $(0, t_0(\omega)/2]$, endpoint refutation at $t = 0$ (`consistency_at_zero_counterexample`), and convergence $(\hat\alpha, \hat A) \to (\alpha, A)$ as $t \to 0^+$ (`ae_smallTime_consistency`, `fbm_smallTime_consistency`).
- **Noise Reconstruction & Two-Step Consistency (`Papers/arxiv_2606_09328/NoiseRecovery.lean`)**: Theorem 2.4, proving the exact error decompositions (`hatEtaCorrected_sub_eq`, `hatEtaProxy_sub_eq`), the four-term Mittag–Leffler eigenmode bound $J_1 + J_2 + J_3 + J_4$ (`exists_abs_mittagLeffler_eigenmode_diff_le`), the uniform reconstruction error estimate on $[1, T]$ (`norm_hatEtaCorrected_sub_le`), an admissible ($\eta(0) = 0$) counterexample for the uncompensated proxy `hatEtaProxy` when $A \ne 0$ (`hatEtaProxy_erratum_counterexample`), and two-step small-time plug-in consistency (`twoStep_noiseRecovery_consistency`, `fbm_twoStep_noiseRecovery_consistency`).

The Monte Carlo simulation histograms and empirical runtime experiments in Section 3.2 are outside the scope of this formalization. See [Formalization Notes](#formalization-notes) for three discrepancies identified in `arXiv:2606.09328v1` and their formal repairs.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2 (Eqs. (2.1)–(2.8), Definition 2.1) | [`Papers/arxiv_2606_09328/Model.lean`](Papers/arxiv_2606_09328/Model.lean) | `HasStationaryIncrements`, `fractionalNeuronalNoise`, `fractionalNeuronalState`, `marchaudCaputoDeriv_fractionalNeuronalState`, `stabilizedPotential`, `hatAlpha`, `hatA`, `hatEtaProxy`, `hatEtaCorrected`, `exists_fbm_fractionalNeuronalSystem` |
| Section 3.1 (Eq. (3.1), Algorithm 1) | [`Papers/arxiv_2606_09328/Discretization.lean`](Papers/arxiv_2606_09328/Discretization.lean) | `eulerMaruyamaNoise`, `eulerMaruyamaNoisePaper`, `l1NeuronalScheme`, `caputoDeriv_piecewiseLinearMesh_l1NeuronalScheme`, `marchaudCaputoDeriv_piecewiseLinearMesh_l1NeuronalScheme` |
| Section 2 (Remark 2.2, Theorem 2.3, Eqs. (2.9)–(2.14)) | [`Papers/arxiv_2606_09328/Consistency.lean`](Papers/arxiv_2606_09328/Consistency.lean) | `smallTimeRemainder`, `abs_smallTimeRemainder_le`, `hatAlpha_eq_log_ratio_of_le`, `exists_smallTime_consistency_pathwise`, `ae_smallTime_consistency`, `fbm_smallTime_consistency`, `consistency_at_zero_counterexample` |
| Section 2 (Theorem 2.4, Eq. (2.15)) | [`Papers/arxiv_2606_09328/NoiseRecovery.lean`](Papers/arxiv_2606_09328/NoiseRecovery.lean) | `hatEtaCorrected_sub_eq`, `mittagLeffler_eigenmode_diff_eq`, `exists_abs_mittagLeffler_eigenmode_diff_le`, `norm_hatEtaCorrected_sub_le`, `hatEtaProxy_erratum_counterexample`, `twoStep_noiseRecovery_consistency` |

## Formalization Notes

All citations below refer to the compiled text of `manuscript-final.tex` (`arXiv:2606.09328v1`).

### 1. Omitted Drift Term in the Stabilized Process and Theorem 2.4

- **Location**: `manuscript-final.tex`, Section 2 (Eqs. (2.7)–(2.8) at lines 255–270, Theorem 2.4 at lines 372–379, and Eq. (2.15) at lines 386–390).
- **Note**: Defining $\tilde V_t = V_t - E_\alpha(A t^\alpha)$ (Eq. (2.7)) where $D^\alpha V_t = A V_t + \eta(t)$ and $D^\alpha E_\alpha(A t^\alpha) = A E_\alpha(A t^\alpha)$ yields $D^\alpha \tilde V_t = A \tilde V_t + \eta(t)$, rather than $D^\alpha \tilde V_t = \eta(t)$ when $A \ne 0$. Consequently, in Eq. (2.15),
  $$\hat\eta_{\mathrm{proxy}}(t) - \eta(t) = (D^{\hat\alpha} - D^\alpha) V_t + A E_\alpha(A t^\alpha) + A f(t) - D^{\hat\alpha} E_{\hat\alpha}(\hat A t^{\hat\alpha}),$$
  where $f(t) = (\mathcal{K}_{\alpha, A}\eta)(t)$ and the term $+ A f(t)$ was dropped. In particular, when $(\hat\alpha, \hat A) = (\alpha, A)$ and $\eta(t) = t$ (which satisfies the standing initial condition $\eta(0) = 0$ of Eq. (2.1) at line 208, $H$-Hölder continuity on $[0, 2]$ with $C^\eta_T = 2$, and is realized by $\mathrm{d}\eta_t = \mathrm{d}G_t$ with stationary-increment $G_t = t$), the literal upper bound in Theorem 2.4 evaluates to $0$ while $\lvert \hat\eta_{\mathrm{proxy}}(t) - \eta(t) \rvert = \lvert A \rvert f(t) > 0$. In addition, Theorem 2.4 implicitly restricts $(\hat\alpha, \hat A)$ to a compact subinterval $[\alpha_0, \alpha_1] \subset (0, H)$ and bounded negative drift $\hat A \le A_0 < 0$ with $\lvert A - \hat A \rvert \le 1$, $\lvert \hat\alpha - \alpha \rvert \log T \le 1$, and $\eta(0) = 0$ (which holds for small estimation horizon $\delta > 0$ by Theorem 2.3). Furthermore, in the repaired bound `norm_hatEtaCorrected_sub_le`, the drift-compensation residual $(A - \hat A) f(t)$ contributes a factor $(1 + C^\eta_T T^H)$ multiplying $\lvert A - \hat A \rvert$ (replacing $\lvert A - \hat A \rvert$ with $(1 + C^\eta_T T^H) \lvert A - \hat A \rvert$), and $\log T$ is replaced by $1 + \log T$ so that the bound remains valid near $T = 1$.
- **Lean Counterexample**: `Papers.arxiv_2606_09328.hatEtaProxy_erratum_counterexample` (`Papers/arxiv_2606_09328/NoiseRecovery.lean`) exhibits $\alpha = 1/2$, $A = -1$, $H = 3/4$, $T = 2$, $\eta(t) = t$ ($\eta(0) = 0$, $C^\eta_T = 2$, realized by an OU process driven by $G_t = t$), and $(\hat\alpha, \hat A) = (1/2, -1)$, where the literal bound vanishes for every $K$ while $\lvert \hat\eta_{\mathrm{proxy}}(2) - \eta(2) \rvert > 0$.
- **Formalized statement**:
  - `Papers.arxiv_2606_09328.marchaudCaputoDeriv_stabilizedPotential_fractionalNeuronalState` (`Papers/arxiv_2606_09328/Model.lean`) establishes $D_{0^+, \mathrm{MC}}^\alpha \tilde V_t = A \tilde V_t + \eta(t)$.
  - `Papers.arxiv_2606_09328.hatEtaCorrected` subtracts $\hat A \tilde V_t$ from `hatEtaProxy`, cancelling $+ A f(t)$ up to $(A - \hat A) f(t)$, and `Papers.arxiv_2606_09328.norm_hatEtaCorrected_sub_le` (`Papers/arxiv_2606_09328/NoiseRecovery.lean`) proves the uniform bound on $[1, T]$ in the local estimation regime (replacing $\log T$ with $1 + \log T$ and $\lvert A - \hat A \rvert$ with $(1 + C^\eta_T T^H) \lvert A - \hat A \rvert$, while `norm_hatEtaProxy_sub_le` gives the exact residual $+ \lvert A \rvert \lvert f(t) \rvert$ for the uncompensated estimator).

### 2. Small-Time Validity Domain in Theorem 2.3

- **Location**: `manuscript-final.tex`, Section 2, Theorem 2.3 and Eqs. (2.9)–(2.10) (lines 272–287).
- **Note**: Theorem 2.3 states the quantitative bounds $\lvert \hat\alpha_t - \alpha \rvert \le C_\omega t^\alpha$ (Eq. (2.9)) and $\lvert \hat A_t - A \rvert \le C_\omega t^\alpha \lvert \log t \rvert$ (Eq. (2.10)) for all $t \in [0, 1]$. At $t = 0$, $V_0 = 1$ causes the indicator condition $V_0 < 1$ in Eq. (2.5) to fail, so the estimator evaluates to the zero branch $\hat\alpha_0 = 0$ and $\hat A_0 = 0$; consequently $\lvert \hat\alpha_0 - \alpha \rvert = \alpha > 0$ and $\lvert \hat A_0 - A \rvert = \lvert A \rvert > 0$ while $C_\omega \cdot 0^\alpha = 0$. Furthermore, for fixed $t \in (0, 1]$, a positive forcing path $\eta$ can drive $1 - V_t$ through $0$, causing $\log(1 - V_t)$ to diverge; the asymptotic expansion $1 - V_t = \frac{-A}{\Gamma(1 + \alpha)} t^\alpha + O(t^{2\alpha})$ (Eq. (2.11)) holds uniformly on a path-dependent small-time window $t \in (0, t_0(\omega)/2]$.
- **Lean Counterexample**: `Papers.arxiv_2606_09328.hatAlpha_at_zero` and `Papers.arxiv_2606_09328.hatA_at_zero` (`Papers/arxiv_2606_09328/Model.lean`), together with `Papers.arxiv_2606_09328.consistency_at_zero_counterexample` (`Papers/arxiv_2606_09328/Consistency.lean`), show $\hat\alpha_0 = 0$, $\hat A_0 = 0$, and that neither bound can hold at $t = 0$ for any $C \in \mathbb{R}$.
- **Formalized statement**: `Papers.arxiv_2606_09328.exists_smallTime_consistency_pathwise`, `Papers.arxiv_2606_09328.ae_smallTime_consistency`, and `Papers.arxiv_2606_09328.fbm_smallTime_consistency` (`Papers/arxiv_2606_09328/Consistency.lean`) establish the exact bounds uniformly for all $t \in (0, t_0(\omega)/2]$ with an explicit path-dependent threshold $t_0(\omega) > 0$.

### 3. Drift Sign Typo in Algorithm 1, Step 3

- **Location**: `manuscript-final.tex`, Section 3.1, Algorithm 1, Step 3 (lines 521–531).
- **Note**: Step 3 prints the Euler–Maruyama increment for the Ornstein–Uhlenbeck process $\mathrm{d}\eta_t = \Theta(b - \eta_t)\,\mathrm{d}t + \sigma\,\mathrm{d}B^H_t$ as $(b - \Theta)\,\eta((n-1)\Delta t)\,\Delta t$ rather than $\Theta(b - \eta((n-1)\Delta t))\,\Delta t$. In Section 3.2, the simulations set $b = 0$, where both expressions simplify to $-\Theta \eta((n-1)\Delta t)\,\Delta t$.
- **Lean Counterexample**: For $b = 1, \Theta = 2, \eta_0 = 0, \sigma = 0, \Delta t = 1$, the printed formula gives $\eta(\Delta t) = 0 + (1 - 2)\cdot 0 \cdot 1 = 0$, whereas the true Euler–Maruyama step for $\mathrm{d}\eta_t = \Theta(b - \eta_t)\,\mathrm{d}t$ gives $\eta(\Delta t) = 0 + 2(1 - 0)\cdot 1 = 2$.
- **Formalized statement**: `Papers.arxiv_2606_09328.eulerMaruyamaNoise` (`Papers/arxiv_2606_09328/Discretization.lean`) formalizes the standard Euler–Maruyama scheme $\eta_{n} = \eta_{n-1} + \Theta(b - \eta_{n-1})\Delta t + \sigma(G(n\Delta t) - G((n-1)\Delta t))$, while `eulerMaruyamaNoisePaper` records the printed formula and `eulerMaruyamaNoisePaper_eq_of_b_zero` proves their exact equivalence when $b = 0$.

## Source & Attribution

- **Title**: *Parameter estimation in generalized fractional neuronal models*
- **Author(s)**: Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari
- **Copyright**: Copyright © 2026 Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09328 (`arXiv:2606.09328`, `arXiv:2606.09328v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
