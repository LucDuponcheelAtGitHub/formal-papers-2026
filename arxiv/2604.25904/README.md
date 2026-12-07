# Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching Surrogates for Chaotic Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, closed-form derivations, propositions, and
curvature-comparison diagnostics of `arXiv:2604.25904v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching Surrogates for Chaotic Dynamics*
- **Author(s)**: Andre Herz, Daniel Durstewitz, Georgia Koppe
- **Version**: `arXiv:2604.25904v1`

None.

## Source & Attribution

- **Title**: *Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching Surrogates for Chaotic Dynamics*
- **Author(s)**: Andre Herz, Daniel Durstewitz, Georgia Koppe
- **Copyright**: Copyright © 2026 Andre Herz, Daniel Durstewitz, Georgia Koppe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25904 (`arXiv:2604.25904v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every Lean module in `Papers/arxiv_2604_25904/` (together with the general parametric
Dempster–Laird–Rubin and Louis missing-information prerequisite module
`PaperLib/InformationTheory/FisherInformation/LouisIdentity.lean`) compiles under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
conjecture hypotheses.

The formalization covers all analytical results, closed-form recursions, and mathematical
identities in the compiled text (`paper_main.tex` and `paper_appendix.tex` of `arXiv:2604.25904v1`):

1. **AL-RNN switching dynamics, identity teacher forcing, and Gibbs posteriors** (`Defs.lean`):
   stationary observable expectations under invariant measures (`MeasureTheory.MeasurePreserving`),
   exact piecewise-affine switching representation $F_{\bm\theta}(\bm z) = (\bm A + \bm W\bm D(\bm c(\bm z)))\bm z + \bm h$
   across all $\bm z \in \mathbb R^M$ (with $2^P$ symbolic codes), observation/unobserved coordinate
   projectors $\bm B$ and $\bm M = \bm I - \bm B^{\mathsf T}\bm B$, learned initialization embedding
   consistency $\bm B\bm z_1 = \bm x_1$, generalized and strict identity teacher forcing rollouts,
   MSE loss $\mathcal L_{\mathrm{ITF}}$, and the induced Gibbs posterior via
   `ProbabilityTheory.gibbsPosterior`.
2. **Closed-form ITF sensitivity recursion and Gauss–Newton / Fisher curvature** (`ITFCurvature.lean`):
   row-major drift-parameter vectorization ($p = M + M^2 + M = M^2 + 2M$), exact Fréchet
   differentiation of the direct parameter Jacobian $\bm V_t = [\mathrm{diag}(\bar{\bm z}_t)\;\; \bm I_M \otimes \bm\phi^\ast(\bar{\bm z}_t)^{\mathsf T}\;\; \bm I_M]$
   and piecewise-linear state Jacobian $\bm J_t = \bm A + \bm W\bm D(\bm c_t)$ away from ReLU kinks,
   sensitivity boundary reset $\bm M \bm S_t$ at forcing times, inductive proof of the sensitivity
   recursion $\bm S_{t+1} = \bm J_t\bar{\bm S}_t + \bm V_t$, positive semidefiniteness of
   $\bm{\mathcal I}_{\mathrm{ITF}}$, and exact second-derivative alignment at zero prediction
   residual.
3. **Two-state Louis missing-information mechanism, integrated probit, and PAL-RNN / SAEM diagnostics**
   (`LouisSwitching.lean`): full proof of Proposition A1
   (`prop:s:louis_missing_state_dependent_gate`) giving
   $\bm{\mathcal I}_{\mathrm{obs}}(\bm\theta) = p\,\bm{\mathcal I}_1(\bm\theta) + (1 - p)\,\bm{\mathcal I}_0(\bm\theta) - p(1 - p)(\bm s_1 - \bm s_0)(\bm s_1 - \bm s_0)^{\mathsf T}$,
   Remark A1 for $\bm\theta$-dependent gates together with an explicit sharpness counterexample, the
   Gaussian integrated-probit identity $\int \Phi(z / \sigma_g)\,\mathrm d\mathcal N(\mu, \nu)(z) = \Phi(\mu / \sqrt{\nu + \sigma_g^2})$,
   closed-form posterior and observed information for the scalar switching AR(1) model, conditional
   PAL-RNN Kalman steps, RBPF effective sample size ($1 \le \mathrm{ESS} \le N_p$), filtering
   switching-code entropy ($0 \le H_c \le P$), missing-information ratio ($\mathrm{MIR} \in [0, 1]$),
   Laplace-smoothed histogram KL divergence ($D_{\mathrm{stsp}} \ge 0$), Benettin QR determinant-sum
   conservation, and invariance of deterministic rollouts under `calib` SAEM updates.
4. **Matrix-aware curvature mismatch diagnostics** (`MatrixMismatch.lean`): equivalence of trajectory
   and per-step forms of the curvature gap $g_{\bm Q}$, strict positive definiteness of
   symmetrized ridge-stabilized curvature matrices, the whitened generalized eigenvalue problem
   $\bm{\mathcal I}_{\mathrm{ITF}}^{(\mu)}\bm u_i = \gamma_i\,\bm{\widehat{\mathcal I}}_{\mathrm{obs,step}}^{(\mu)}\bm u_i$,
   the spectral identity $\Delta_{\log\det} = \sum_i \log_{10}\gamma_i$, quantile threshold counts
   for $q_\alpha^\gamma$, orthonormal top-$k$ subspace overlap bounds $\mathrm{ov}_k \in [0, 1]$
   with zero/unit equality characterizations, and an explicit $10 \times 10$ positive-definite
   witness exhibiting simultaneous trace inflation ($g_{\bm Q} > 0$), negative volume gap
   ($\Delta_{\log\det} < 0$), $90\%$ direction-wise shrinkage ($\gamma_i < 1$), and orthogonal
   leading eigenspaces ($\mathrm{ov}_1 = 0$).
5. **PAL-RNN graphical model and RBPF Louis synthesis** (`PALRNNCurvature.lean`): joint density
   factorization of the PAL-RNN directed graphical model, independence of complete-data drift scores
   and informations from fixed initial, observation-noise, and probit-gate factors, positive
   semidefiniteness of the RBPF empirical score-covariance term, and end-to-end curvature-gap
   synthesis on `DriftParamVec M`.

Empirical Lorenz-63 trajectory simulations, stochastic optimization runs (RAdam and particle-SAEM),
and numerical experiment summaries (`Figure 1`, `Figures A2–A4`, `Tables A1–A3`) are numerical
evaluations rather than mathematical propositions and lie outside theorem formalization.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2604_25904.lean` | Top-level umbrella module exporting all paper declarations |
| `Papers/arxiv_2604_25904/Defs.lean` | DSR invariant measures, AL-RNN switching dynamics, ITF rollouts, and Gibbs posteriors |
| `Papers/arxiv_2604_25904/ITFCurvature.lean` | Drift vectorization, Fréchet sensitivity recursion, and ITF Gauss–Newton / Fisher matrix |
| `Papers/arxiv_2604_25904/LouisSwitching.lean` | Proposition A1, Remark A1, integrated probit, switching AR(1), RBPF/QoI bounds, and SAEM `calib` invariance |
| `Papers/arxiv_2604_25904/MatrixMismatch.lean` | Curvature gap, ridge stabilization, generalized eigenvalues, quantiles, subspace overlap, and anisotropic witness |
| `Papers/arxiv_2604_25904/PALRNNCurvature.lean` | PAL-RNN graphical-model factorization, RBPF Louis estimator, and ITF vs. PAL-RNN synthesis |
| `## Formalization Notes` | Record of mathematical discrepancies in `arXiv:2604.25904v1` (`None.`) |
