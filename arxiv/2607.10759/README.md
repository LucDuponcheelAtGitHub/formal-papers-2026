# Higher-order interactions for controlling time-delayed Kuramoto model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Higher-order interactions for controlling time-delayed Kuramoto model*
- **Author(s)**: Narumi Fujii, Martin Moriamé, Maxime Lucas, Hiroya Nakao, Timoteo Carletti
- **Copyright**: Copyright © 2026 Narumi Fujii, Martin Moriamé, Maxime Lucas, Hiroya Nakao, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10759 (`arXiv:2607.10759v1`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the mathematical models, analytical derivations, and control-theoretic
bifurcation and stabilization results of `arXiv:2607.10759v1` in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical content**:
  - The globally coupled time-delayed Kuramoto model (`eq:Kuramoto_time_delay_with_control`), its
    delay-free higher-order (`O(\varepsilon^2 \tau)`) approximation
    (`eq:higher-order_model_with_control`), and the conventional pairwise (Sakaguchi–Kuramoto)
    approximation (`eq:pairwise_model_with_control`), reusing the canonical Kuramoto order-parameter
    and phase-averaging carriers in `PaperLib.Dynamics.PhaseReduction.PeriodicAverage`.
  - The homogeneous Ott–Antonsen complex order-parameter ODE (`eq:OA_with_control`), its exact
    polar amplitude-phase decomposition (`eq:OA_with_control_R_Psi`), and its slow-fast
    expansion (`eq:OA_with_control_R_Psi_2`).
  - Full second-order averaging (Section `sec:Avedyn` and Appendix `app:derive_one`): closed-form
    first-order averages `h^{(1)}, q^{(1)}`, near-identity coordinate transformations
    `g^{(1)}, l^{(1)}`, homological derivative identities, evaluation of the second-order
    averaged radial drift `h^{(2)} = F^{(2)}`, and derivation of the higher-order and pairwise
    one-dimensional reduced equations (`eq:averaging_Rh`, `eq:averaging_Rp`).
  - Complete equilibrium, linear stability, basin-separation, and bistability analysis for linear
    mean-field feedback `u = C R \cos\Psi` (Section `sec:feedbck`, Case I) and nonlinear
    mean-field feedback `u = C R (R - E) \cos\Psi` (Section `sec:feedbck`, Case II), including
    arbitrary intermediate synchronization stabilization `R_{\rm ref} \in (0, 1)`, bistability
    between `R = 1` and `\bar R^*_{h,-}`, and proofs that the pairwise reduced model cannot
    exhibit these bistability regimes.
  - The Global RMSE error functional (`eq:RMSE`), defined via `ProbabilityTheory.sampleRMSE`
    from `PaperLib.Statistics.IntervalRegression.BandLoss`, and explicit verification of the
    main theorems in the benchmark parameter settings (`\varepsilon = 0.1`, `\omega_0 = \pi/2`,
    `\tau = 2.9` and `\tau = 6.8`).
- **Scope boundaries**: Numerical ODE/DDE time-stepping runs, empirical plots (`fig:CR0_tau29`,
  `fig:CE_tau29`, `fig:control_results_CE_Rref`, `fig:control_results_CE_Rref_bistability`,
  `fig:CR0_tau68`, `fig:CE_tau68`, `fig:CE_error`), and tabulated simulation RMSE floats
  (`tab:CR0_RMSE`, `tab:CE_RMSE`) are outside the scope of deductive proof; the asymptotic
  derivation of Eq. `(2)` from Eq. `(1)` and the infinite-`N` Lorentzian Ott–Antonsen ansatz
  linking Eqs. `(2)` and `(3)` are cited by the paper from external works and are not
  re-derived from finite-`N` trajectories here (the models are stated directly as defined in the
  paper).

## Module Map

- `Papers/arxiv_2607_10759.lean` — Root umbrella importing the four paper modules.
- `Papers/arxiv_2607_10759/Model.lean` — Kuramoto vector fields, complex Ott–Antonsen ODE,
  polar decomposition, and slow-fast split.
- `Papers/arxiv_2607_10759/Averaging.lean` — Second-order averaging, near-identity
  transformations, homological identities, and reduced 1D amplitude equations.
- `Papers/arxiv_2607_10759/LinearControl.lean` — Case I (`u = C R \cos\Psi`) stability and
  bistability comparison.
- `Papers/arxiv_2607_10759/NonlinearControl.lean` — Case II (`u = C R (R - E) \cos\Psi`)
  arbitrary-`R_{\rm ref}` stabilization, bistability comparison, Global RMSE, and benchmark
  parameter checks.
- `## Formalization Notes` — Statement and formalization notes (`None.`).
