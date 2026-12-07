# Formalization of *A Stochastic Model of Intracellular Calcium Concentrations* (`arXiv:2609.13213v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Stochastic Model of Intracellular Calcium Concentrations*
- **Author(s)**: Tomás Caraballo, Macarena Gómez-Mármol, Ignacio Roldán
- **Copyright**: Copyright © 2026 Tomás Caraballo, Macarena Gómez-Mármol, Ignacio Roldán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13213 (`arXiv:2609.13213v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes all mathematical definitions, lemmas, theorems, and analytical
remarks in Tomás Caraballo, Macarena Gómez-Mármol, and Ignacio Roldán, *"A Stochastic Model of
Intracellular Calcium Concentrations"* (`arXiv:2609.13213v1`)
inside `namespace Papers.arxiv_2609_13213` with `0 sorry` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Positivity, Itô calculus, Lyapunov bounds, and witnesses**: all positivity theorems
  (Theorem 2.2 via the variation-of-constants formula Eq. (7) in Section 2.2, and Theorem 4.1 in
  Section 4.1), the matrix-dispersion $C^2$ Itô formula (Eq. (4) in Section 2.1), all
  trajectory-level Lyapunov asymptotic oscillation bounds (Theorem 2.5 with Lyapunov bounds
  Eq. (10) and Eq. (14) and oscillation bound Eq. (8) in Section 2.2, and Theorem 4.4 in
  Section 4.1), all deterministic global asymptotic stability and monotonicity results
  (Remarks 2.6 and 4.5), and explicit 3D and coupled 6D non-vacuity witnesses.
- **Strong SDE existence and uniqueness**: the strong SDE existence and uniqueness theorems
  (Theorem 2.1 in Section 2.1, Theorem 2.3 and Remark 2.4 in Section 2.2, Theorem 4.2 and
  Remark 4.3 in Section 4.1, and combined existence-plus-asymptotics results) build on the
  Khasminskii–Mao monotone-coercive SDE existence and uniqueness result formalized in `PaperLib`
  (recalled as Theorem 2.1 in Section 2.1 of the paper).
- **Empirical simulation sections**: Section 3 and Subsections 4.2–4.3 present illustrative
  numerical trajectory plots computed with a stochastic TR-BDF2 scheme in MATLAB (including the
  empirical estimator Eq. (15) in Subsection 3.3) and state no additional mathematical theorems
  or propositions.

## Module & Source Correspondence

| Paper Item (`arXiv:2609.13213v1`) | Lean Module | Key Declarations (`Papers.arxiv_2609_13213.*`) |
| :--- | :--- | :--- |
| Young's inequality Eq. (2) (Section 1) | `Defs.lean` | `young_mul_le`, `neg_young_le_mul`, `two_sided_young_mul` |
| Hill & sigmoid maps $\phi_f, \phi_r$ (Section 1) | `Defs.lean` | `hillFeedback`, `sigmoidActivation`, `abs_hillFeedback_sub_le`, `abs_sigmoidActivation_sub_le` |
| 3D models Eq. (1), Eq. (5), Eq. (6), folds $\pm x_f$, manifold $S$ (Sections 1 & 2.2) | `Defs.lean` | `ICCParams`, `ICCParams.cubicFast_deriv_eq_zero_iff`, `ICCParams.criticalManifold_eq_union`, `ICCParams.IsStochasticSolutionOn`, `ICCParams.IsStochasticSolution` |
| 6D coupled models Eq. (16), Eq. (17), and linear/shared-noise 6D model (Sections 4 & 4.1) | `Defs.lean` | `CoupledICCParams`, `CoupledICCParams.IsStochasticSolutionOn`, `CoupledICCParams.IsSharedStochasticSolutionOn`, `CoupledICCParams.IsSharedStochasticSolution` |
| Theorem 2.2 & variation-of-constants Eq. (7) (Section 2.2, 3D Positivity) | `Positivity.lean` | `calcium_variation_of_constants`, `ICCParams.calcium_positivity_on`, `ICCParams.calcium_positivity_global` |
| Theorem 4.1 (Section 4.1, 6D Positivity) | `Positivity.lean` | `CoupledICCParams.calcium_positivity_on`, `CoupledICCParams.shared_calcium_positivity_on`, `CoupledICCParams.calcium_positivity_global`, `CoupledICCParams.shared_calcium_positivity_global` |
| Theorem 2.1 & Itô formula Eq. (4) (Section 2.1) | `SingleCellWellPosedness.lean` | `mao_existence_uniqueness_frobenius`, `mao_ito_formula_matrix` |
| Theorem 2.3 & Remark 2.4 on Eq. (6) (Section 2.2) | `SingleCellWellPosedness.lean` | `ICCParams.exists_unique_stochasticSolutionOn`, `ICCParams.exists_unique_stochasticSolution`, `ICCParams.linearICCNoise_growth`, `ICCParams.exists_unique_linearStochasticSolution` |
| Theorem 4.2 & Remark 4.3 on the linear 6D model (Section 4.1) | `CoupledWellPosedness.lean` | `CoupledICCParams.exists_unique_stochasticSolutionOn`, `CoupledICCParams.exists_unique_stochasticSolution`, `CoupledICCParams.linearCoupledICCNoise_growth`, `CoupledICCParams.exists_unique_linearStochasticSolution`, `CoupledICCParams.exists_unique_sharedStochasticSolutionOn`, `CoupledICCParams.exists_unique_sharedStochasticSolution`, `CoupledICCParams.exists_unique_linearSharedStochasticSolution` |
| Theorem 2.5, Lyapunov bounds Eq. (10) & Eq. (14), oscillation bound Eq. (8) (Section 2.2) | `SingleCellAsymptotics.lean` | `concave_parabola_bound`, `ICCParams.lyapunov_generator_le_parabolic`, `ICCParams.cesaro_oscillation_bound_of_solution`, `ICCParams.theorem_2_5_asymptotic_oscillation` |
| Remark 2.6 & 3D GAS Witness (Section 2.2) | `SingleCellAsymptotics.lean` | `parabolicRemainder_antitone_and_vanishing`, `ICCParams.deterministic_GAS_of_far_from_folds`, `ICCParams.singleCellAsymptoticConst_of_far_from_folds`, `ICCParams.singleCellAsymptoticConst_eq_zero_of_far_from_folds`, `ICCParams.singleCellAsymptoticConst_monotone_K`, `ICCParams.singleCellAsymptoticConst_parabolic_part_antitone_abs_xStar`, `ICCParams.singleCellAsymptoticConst_strictMono_abs_xStar_of_far_from_folds`, `witnessICCParams_unique_GAS_equilibrium`, `witnessICCParams_remark_2_6_strictMono_at_pos_K` |
| Theorem 4.4 (Section 4.1, 6D mean-square oscillation bound) | `CoupledAsymptotics.lean` | `CoupledICCParams.drift_plus_noise_le_lyapunov`, `CoupledICCParams.cesaro_oscillation_bound_of_solution`, `CoupledICCParams.theorem_4_4_asymptotic_oscillation`, `CoupledICCParams.shared_cesaro_oscillation_bound_of_solution` |
| Remark 4.5 & 6D Coupled GAS Witness (Section 4.1) | `CoupledAsymptotics.lean` | `CoupledICCParams.deterministic_GAS_of_total_oscillation_death`, `CoupledICCParams.coupledAsymptoticConst_monotone_K`, `CoupledICCParams.coupledAsymptoticConst_parabolic_part_antitone_abs_xStar`, `witnessCoupledICCParams_unique_GAS_equilibrium` |

## Formalization Notes

- **Remark 2.6 (Section 2.2, `arXiv:2609.13213v1`) — Dependence of $C_1$ and $C$ on $|x^*|$ when $K > 0$**:
  Remark 2.6 states that as $|x^*|$ increases, $C_1 = \tilde{D} + \tilde{E}$ and therefore $C = C_1 / (-C_2)$ decrease. While the parabolic contribution $\tilde{E}$ is indeed antitone in $|x^*|$ for every admissible noise level $K \ge 0$ (vanishing completely once $\frac{3}{4}\tau (x^*)^2 \ge \tau b_1 + M + c$) and the full constant $C$ is antitone in $|x^*|$ at $K = 0$ (proved in `Papers.arxiv_2609_13213.ICCParams.singleCellAsymptoticConst_parabolic_part_antitone_abs_xStar`, and analogously in 6D in `Papers.arxiv_2609_13213.CoupledICCParams.coupledAsymptoticConst_parabolic_part_antitone_abs_xStar`), the noise baseline $\tilde{D} = 2\beta K(1 + \|\xi^*\|^2)$ in Eq. (14) grows quadratically with $\|\xi^*\|$. Consequently, for $K > 0$ once $\tilde{E} = 0$, both $C_1$ and $C$ strictly *increase* with $|x^*|$. This sharpness boundary is proved under standard Lean axioms in `Papers.arxiv_2609_13213.ICCParams.singleCellAsymptoticConst_strictMono_abs_xStar_of_far_from_folds` and witnessed on a pair of unique globally asymptotically stable equilibria (`|x₁^*| = 4 < 5 = |x₂^*|`, `K = 1 / 8`) in `Papers.arxiv_2609_13213.witnessICCParams_remark_2_6_strictMono_at_pos_K`. None of the main theorems (Theorems 2.1–2.3, 2.5, 4.1–4.2, and 4.4) depend on this prose remark.
