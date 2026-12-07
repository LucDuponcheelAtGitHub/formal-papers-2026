# From Adam to Adam-Like Lagrangians: Second-Order Nonlocal Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.09101v1` inside `namespace Papers.arxiv_2602_09101`, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
conjecture hypotheses.

## Source & Attribution

- **Title**: *From Adam to Adam-Like Lagrangians: Second-Order Nonlocal Dynamics*
- **Author(s)**: Carlos Heredia
- **Copyright**: Copyright © 2026 Carlos Heredia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09101 (`arXiv:2602.09101v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and
appendix derivations in `arXiv:2602.09101v1` (Sections 2–5 and Appendices A–C) are formalized in
Lean 4 on canonical `Mathlib` and `PaperLib.Optimization.FirstOrder` carriers under standard
Lean axioms. Empirical trajectory plots and numerical simulation tables in Section 5 are numerical
illustrations rather than mathematical claims; every analytical property proved or invoked in
Section 5 (pitchfork bifurcation of the 1D Rosenbrock-type objective, local strong convexity and
unimodal sublevel Polyak–Łojasiewicz structure, explicit Euler fast-mode stability threshold,
running envelope bound, and existence of a non-stationary `C^3` solution to the nonlocal Adam
integro-differential equation) is proved in `Rosenbrock.lean` and `Stability.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_09101.lean` | Top-level umbrella re-exporting all submodules. |
| `Papers/arxiv_2602_09101/Defs.lean` | Builds on `PaperLib.Optimization.FirstOrder.IsotropicAdamState.Basic` for discrete isotropic Adam, causal memory kernels, continuous moments, and adaptive forces while defining `adamRho`, `SolvesInertialAdamOn`, `SolvesShiftedInertialAdamOn`, `objectiveGap`, and `adamLyapunov`. |
| `Papers/arxiv_2602_09101/InertialDynamics.lean` | Section 2 second-order ODE and Duhamel characterization of `adamMoment1` and `adamMoment2`, Proposition 1 (`solvesInertialAdamOn_iff_solvesShiftedInertialAdamOn`, `solvesInertialAdamOn_Ici_iff_shifted`), positive/negative kernel lobe ratio (`adamKernelNegInt_le_decay_mul_posInt`), and Lemma 1 (`adamMoment2_nonneg_of_lt_half`, `adamMoment2_nonneg_of_half_le`). |
| `Papers/arxiv_2602_09101/AlphaRecovery.lean` | Section 2 kernel moment identities on `(0, ∞)`, truncated-tail bounds on `[0, t]`, `O(α)` moment approximation (`norm_firstOrder_sub_secondOrder_conv_le`), and Proposition 2 (`alpha_recovery_uniform`, `prop_alpha_recovery`). |
| `Papers/arxiv_2602_09101/ErrorBounds.lean` | Section 3 compact sublevel minimum API (`sublevelMin`), sublevel Polyak–Łojasiewicz (`IsPolyakLojasiewiczOn`), strong convexity minimizer uniqueness and quadratic growth (`existsUnique_min_of_strongConvexOn_sublevelSet`), compact uniformization of Kurdyka–Łojasiewicz (`IsKurdykaLojasiewiczOn`, `exists_global_kl_on_compact`), and piecewise KL decay profile (`klDecayRate`). |
| `Papers/arxiv_2602_09101/ShiftTracking.lean` | Appendices A and B first-order moment ODEs, `O(α)` gradient-tracking error (`norm_trackingError_le_mul_lr_div`), `O(ρ)` drift-perturbation bound (`norm_deriv_sub_firstOrderDrift_le`), and pointwise Lyapunov dissipation inequality (`exists_lyapunov_dissipation_step`). |
| `Papers/arxiv_2602_09101/Stability.lean` | Section 3 unified Theorem 1 (`robust_inertial_adam_stability`), standalone item entrypoints (`inertial_adam_basic_dissipation`, `inertial_adam_pl_convergence`, `inertial_adam_strongConvex_convergence`, `inertial_adam_kl_convergence`), Corollary 1 (`exists_near_stationary_moment_time`), nonconvex unimodal PL benchmark (`rosenbrockVec1d_three_halves_nonconvex_pl_convergence`), and dynamic `d = 2` non-vacuity (`witness_robust_inertial_adam_nonvacuity`). |
| `Papers/arxiv_2602_09101/NonlocalLagrangian.lean` | Section 4 and Appendix C time-translation convolution representation (`timeTranslate`, `adamMoment1_eq_timeTranslate_conv`), nonlocal Euler–Lagrange equations (`nonlocalEulerLagrange_iff_psi_eq_zero`, `nonlocalELBigPsi_eq_zero_iff`), weighted reciprocity condition (`IsWeightedReciprocal`, `weighted_reciprocity_rescaled`), Poincaré homotopy potential (`nonlocal_homotopy_collapse`, `adamNonlocalLagrangian_stationarity_iff`, `gradient_poincarePotential`), nonlinear Adam-like reciprocal force construction (`exists_nonlinear_adamLike_reciprocal_force`), and strict Adam causal asymmetry (`strict_adam_causal_asymmetry`). |
| `Papers/arxiv_2602_09101/Rosenbrock.lean` | Section 5 1D Rosenbrock-type objective (`rosenbrock1d`), critical-point bifurcation at `c = 2`, strict local extrema, Taylor quadratic remainder, local strong convexity (`strongConvexOn_rosenbrock1d_zero`), explicit Euler fast-mode stability (`abs_fastModeEulerFactor_lt_one_iff`), running envelope bound (`runningEnvelope_le_exp_offset`), and Banach contraction proof of a dynamic `C^3` IDE trajectory (`exists_witness_inertialAdam_solution`). |
