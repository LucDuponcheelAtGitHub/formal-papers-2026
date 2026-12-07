# Asymptotic Approximation of Sensitivities in Finite Dimensional Continuous Data Assimilation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Newey and Jared P. Whitehead, *"Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation with application to parameter estimation"* (`arXiv:2610.02686`, `math.DS`, 2026).

## Source & Attribution

- **Title**: *Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation with application to parameter estimation*
- **Author(s)**: Joshua Newey, Jared P. Whitehead
- **Copyright**: Copyright © 2026 Joshua Newey, Jared P. Whitehead (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02686 (`arXiv:2610.02686v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, lemmas, theorems, optimization guarantees, and the Lorenz '63 verification in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **State & parameter carriers**: General real Hilbert spaces `E` and `Θ` (`[NormedAddCommGroup] [InnerProductSpace ℝ] [CompleteSpace]`), instantiated on `EuclideanSpace ℝ (Fin 3)` and `ℝ` in the Lorenz '63 application (`Lorenz63Example.lean`).
- **Optimization interfaces**: Connected directly to `Optimization.HasQuadSmooth`, `TauCeti.HasLipschitzGrad`, and `TauCeti.IsPolyakLojasiewicz`.

## Section-to-Module Map

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2: Setup, Assumptions 2.1–2.5, Lemma 2.1 | `Papers.arxiv_2610_02686.Assumptions` | `IsDriveSolution`, `IsNudgedSolution`, `assimilationLoss`, `hasFDerivAt_assimilationLoss`, `IsSensitivitySolution`, `asympObsSensitivity`, `asympLossGrad`, `IsOrthogonalObsProj`, `IsObservableParam`, `HasAbsorbingBall`, `HasTechnicalBounds`, `HasJacobianDissipation`, `hasJacobianDissipation_of_unobserved` |
| Section 3: Nudging Error & Transition Decay (Lemma 3.1, Theorem 3.2) | `Papers.arxiv_2610_02686.NudgingConvergence` | `norm_sub_sq_le_exp_add_param_sq`, `norm_sub_sq_le_exp_of_eq_param`, `IsStateTransitionOp`, `opNorm_transitionOp_le` |
| Section 4: Rigorous Asymptotics (Lemmas 4.1–4.2, Theorem 4.3) | `Papers.arxiv_2610_02686.AsymptoticSensitivity` | `norm_obs_error_le`, `norm_deriv_nudged_le`, `integral_exp_mul_norm_deriv_le`, `opNorm_sensitivity_le_of_intBound`, `opNorm_sensitivity_le`, `opNorm_obs_sensitivity_sub_asymp_le_of_bounds`, `opNorm_obs_sensitivity_sub_asymp_le` |
| Section 5: Optimization Guarantees & In-Line Epochs (Theorems 5.1–5.2, Section 5.3) | `Papers.arxiv_2610_02686.OptimizationGuarantees` | `lossGrad`, `norm_lossGrad_sub_asympLossGrad_le`, `approx_polyak_lojasiewicz_of_asympBound`, `approx_polyak_lojasiewicz`, `isPolyakLojasiewicz_of_approxPL_zero`, `asymp_grad_descent_one_step`, `asymp_grad_descent_iterate_le`, `asymp_grad_descent_limsup`, `inline_epoch_sensitivity_transition`, `opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one`, `opNorm_epoch_param_inv_sub_id_le` |
| Section 6: Lorenz '63 Application | `Papers.arxiv_2610_02686.Lorenz63Example` | `lorenz63F`, `lorenz63ObsOp`, `lorenz63UnobsOp`, `lorenz63_isOrthogonalObsProj`, `lorenz63_isObservableParam`, `lorenz63_hasTechnicalBounds`, `lorenz63PJ`, `lorenz63_unobs_coercive`, `lorenz63_hasJacobianDissipation`, `lorenz63_observable_identifiability`, `lorenz63_joint_nonvacuity`, `lorenz63_equilibrium_solution_witnesses` |

## Formalization Notes

- **Initial-condition factor in Lemma 3.1 (`NudgingConvergence.lean`)**: In the proof of Lemma 3.1 in `main.tex` (line 499), the transition from `‖z(0)‖_P² / λ_min(P)` to the Euclidean norm omits the upper eigenvalue factor `λ_max(P)` from `‖z(0)‖_P² ≤ λ_max(P) ‖z(0)‖²` (yielding `1 / λ_min(P)` instead of `λ_max(P) / λ_min(P)`). Indeed, whenever `λ_max(P) > 1` (e.g., `P = I_h + P_J` with `Λ > 1`, where `λ_min(P) = 1 < Λ = λ_max(P)`) and `z(0)` is a nonzero `λ_max(P)`-eigenvector, `(1 / λ_min(P)) ‖z(0)‖²` is strictly smaller than `‖z(0)‖_P² / λ_min(P) = (λ_max(P) / λ_min(P)) ‖z(0)‖²`, and `1 / λ_min(P) = 1` fails as an upper bound for `‖z(t)‖²` when `z(0)` exhibits transient growth (for example in a non-normal dissipative system with `P = diag(1, Λ)` and `b = a`). The formalization (`norm_sub_sq_le_exp_add_param_sq` and `norm_sub_sq_le_exp_of_eq_param`) restores the sharp factor `C₁ = lamMax / lamMin`.
- **Jacobian sign in Section 6 (`Lorenz63Example.lean`)**: In `main.tex` (Section 6, line 1322), the Lorenz '63 Jacobian display writes `-D_v F` before the matrix whose entries equal `+D_v F` (consistent with the expression for `J_h {D_v F} J_h` at `main.tex` line 1365). `lorenz63DvF` defines the positive Jacobian `+D_v F`, verified to be the exact Fréchet derivative of `lorenz63F` in `hasFDerivAt_lorenz63F`.
- **Weakened boundary inequalities**: `norm_sub_sq_le_exp_add_param_sq` assumes `μ₀ ≤ μ` (matching Assumption 2.5) rather than strict `μ > μ₀` (`main.tex` line 401), and `asymp_grad_descent_one_step`, `asymp_grad_descent_iterate_le`, and `asymp_grad_descent_limsup` allow `γ_k ≤ 1 / L_d` rather than strict `γ_k < 1 / L_d` (`main.tex` line 1129).
- **No extra continuity on `D_{bv} F`**: Lemma 4.2 (`opNorm_sensitivity_le`), Theorem 4.3 (`opNorm_obs_sensitivity_sub_asymp_le`), and Theorem 5.1 (`approx_polyak_lojasiewicz`) do not require continuity of `w ↦ D_{bv} F(w; b)` for integration by parts or integrating-factor bounds; the upper integral comparison is proved directly from one-sided differentiability via `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico`.

## Building

```bash
lake build
```
