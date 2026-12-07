# The Projected Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries, and algorithmic specifications in Meiling Wang and Yong Xia, *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues* (`arXiv:2609.18538`).

## Formalization Notes

Source: Meiling Wang and Yong Xia, *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues* (`arXiv:2609.18538`, `main5.tex`).

None.

## Source & Attribution

- **Title**: *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues*
- **Author(s)**: Meiling Wang, Yong Xia
- **Copyright**: Copyright © 2026 Meiling Wang, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18538 (`arXiv:2609.18538v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All theoretical results in Sections 1–4 of `main5.tex` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact penalty duality (`thm:main_duality`)**: $\lambda_{\min}(Z^\top H Z) = \sup_{\rho \in \mathbb{R}} \lambda_{\min}(H + \rho A^\top A)$ proved by all three methods presented in Section 2 (orthogonal decomposition with sequential compactness, Schur complement analysis, and semidefinite programming Slater strong duality), along with Schur feasibility representations (`cor:schur_representation`), monotonicity consequences (`rem:monotonicity_consequences`), the maximum-eigenvalue counterpart (`cor:max_dual`), and stacked linear constraints (`cor:stacked_constraints`).
- **Finite attainability & classical definiteness (`thm:attainability`, `cor:dual_attainment`, `cor:definiteness_consequences`)**: equivalence between finite penalty attainment, full-space eigenvector lifting $H Z w = \lambda_* Z w$ on $\mathcal{E}_*$, and compressed kernel equality $\mathcal{N}(Z^\top K Z) = \mathcal{N}(Z^\top K^2 Z)$; SDP dual attainment and complementary slackness; and recovery of Finsler's lemma (`thm:Finsler`) and Anstreicher–Wright's lemma (`thm:AnstreicherWright`).
- **First-order convergence rate & extrapolation (`thm:main_convergence`, `cor:convergence_patterns`, `cor:richardson_extrapolation`)**: asymptotic expansion $f(\rho) = \lambda_* - c / \rho + O(1 / \rho^2)$ with explicit coupling constant $c \ge 0$, vanishing criterion $c = 0 \iff$ finite attainability, strict asymptotic recovery dichotomy, and two-level Richardson extrapolation $2 f(2\rho) - f(\rho) = \lambda_* + O(\rho^{-2})$.
- **Matrix-free Penalty--Split--Merge framework (`sec:penalty_sm`)**: deflated constraint rank and spectral infimum identity, $[0, 1]$ spectral bounds for the shifted/scaled operator $\mathcal{K}_\rho^{(X)}$, inner residual equivalence, the Hellmann--Feynman derivative formula $\phi_X'(\rho) = -\mathcal{V}_X(u_\rho)$ at simple dominant eigenvalues (`prop:hf_sensitivity`), exact-branch estimator asymptotics, orthogonal projector properties for $P_X$, and certification invariants of Algorithm 1 (`alg:penalty_sm`).
- **Scope note**: Section 5 (`sec:numerical_experiments`) reports empirical MATLAB runtime and accuracy benchmarks on random seed families and is outside the deductive mathematical scope of the formalization; Section 5.1–5.2's two-dimensional analytical test model is instantiated in `Witnesses.lean`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_18538.lean`](Papers/arxiv_2609_18538/) | Root module | Re-exports all paper modules |
| [`Defs.lean`](Papers/arxiv_2609_18538/Defs.lean) | Sections 1–4 | `penaltyPath`, `maxPenaltyPath`, `schurAugPlus`, `schurAugMinus`, `primalSDP`, `couplingCoeff`, `couplingConstant`, `deflatedPenaltyMatrix`, `phiPath`, `scaledOperator`, `deflatedProjector`, `PSMParams`, `PSMState`, `psmStep`, `psmRun` |
| [`Preliminaries.lean`](Papers/arxiv_2609_18538/Preliminaries.lean) | Sections 2.1, 2.3 | `rayleigh_ritz`, `lem_orthogonal_interlacing`, `lem_spectral_bounds`, `lem_schur_psd_criterion` |
| [`Duality.lean`](Papers/arxiv_2609_18538/Duality.lean) | Sections 2.2–2.5 | `thm_main_duality_via_orthogonal`, `thm_main_duality_via_schur`, `thm_main_duality_via_sdp`, `thm_main_duality`, `cor_schur_representation`, `rem_monotonicity_consequences`, `cor_max_dual`, `cor_stacked_constraints` |
| [`Attainability.lean`](Papers/arxiv_2609_18538/Attainability.lean) | Sections 1, 3.1 | `lem_generalized_schur`, `thm_attainability`, `rem_attainability_geometry`, `cor_dual_attainment`, `cor_definiteness_consequences`, `thm_finsler`, `thm_anstreicher_wright` |
| [`Convergence.lean`](Papers/arxiv_2609_18538/Convergence.lean) | Section 3.2 | `couplingCoeff_eq_couplingConstant`, `thm_main_convergence`, `cor_convergence_patterns`, `cor_richardson_extrapolation` |
| [`PenaltySM.lean`](Papers/arxiv_2609_18538/PenaltySM.lean) | Section 4 | `deflated_penalty_characterization`, `scaledOperator_spectrum_bounds`, `innerResidual_scaledOperator_eq`, `prop_hf_sensitivity`, `hf_exact_branch_asymptotics`, `deflatedProjector_idempotent`, `projected_unit_feasible`, `psmStep_certified_spec`, `psmRun_certified_spec` |
| [`Witnesses.lean`](Papers/arxiv_2609_18538/Witnesses.lean) | Section 3, 5.1–5.2 | `attainable_regime_witness`, `asymptotic_regime_witness`, `psmStep_witness_certified` |

## Shared Mathematical Foundations

This formalization builds directly on canonical matrix, spectral, and conic optimization carriers in `Mathlib`, `TauCeti`, and `PaperLib`, including:

- `PaperLib.Analysis.Matrix.MinEigenvalueViscosity` (`Matrix.minEigenvalue` variational and spectral API)
- `PaperLib.LinearAlgebra.Matrix.AlbertSchur` (`Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₂₂` and `(1,1)`/`(2,2)` Schur complement criteria)
- `PaperLib.Optimization.Conic.SymmetricSDP` (`Optimization.SymmSDP` and Slater strong duality)
