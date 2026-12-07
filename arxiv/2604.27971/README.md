# Flexible GMRES Converges in Two Phases

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan Güttel and Lauri Nyman, *"Flexible GMRES converges in two phases"* (`arXiv:2604.27971v2`, `main_rev1.tex`).

## Formalization Notes

All 12 theoretical statements in Sections 1–4 of `arXiv:2604.27971v2` (`main_rev1.tex`) are formalized faithfully in `namespace Papers.arxiv_2604_27971`, with two minor implicit-convention clarifications and additional endpoint/auxiliary lemmas:

1. **Standing preconditioner bound `0 ≤ μ` in Proposition 3.8**: Proposition 3.8 states `μ ≤ 1/2` without repeating `0 ≤ μ` from the standing assumption `‖r_j^P‖ ≤ μ`. `tendsto_omegaSeq_eq_phaseTwoRate`, `phaseTwoRate_le_sqrt_mu`, and `tendsto_phaseTwoRate_half` (`Papers/arxiv_2604_27971/Recurrence.lean`) include `0 ≤ μ` explicitly.
2. **Invertibility of `H_m` in Theorem 3.9**: The FFOM residual `r_m^{FF}` is defined when `H_m` is invertible. `norm_ffomResidual_le_cheb_bound` (`Papers/arxiv_2604_27971/Convergence.lean`) takes `IsUnit (fgmresH A b x₀ P m)` explicitly, and `norm_ffomResidual_le_cheb_bound_of_ne_zero` deduces it automatically from `fgmresResidual A b x₀ P m ≠ 0` when `0 < μ ≤ 1/2`.
3. **Characteristic-root formulas and `μ = 1/2` endpoint**: While `main_rev1.tex` states Theorems 3.6 and 3.9 in Chebyshev form across `0 < μ ≤ 1/2`, the formalization also provides the characteristic-root forms `norm_fgmresResidual_le_explicit_bound` and `norm_ffomResidual_le_explicit_bound` for `0 < μ < 1/2`, the exact `μ = 1/2` endpoint bounds `norm_fgmresResidual_half` and `norm_ffomResidual_half`, and auxiliary counterexamples (`explicit_bound_counterexample_at_half`, `ffom_full_explicit_counterexample_at_half`, `gmres_sharpness_formula_typo_counterexample` in `Papers/arxiv_2604_27971/Sharpness.lean`).

## Source & Attribution

- **Title**: *Flexible GMRES converges in two phases*
- **Author(s)**: Stefan Güttel, Lauri Nyman
- **Copyright**: Copyright © 2026 Stefan Güttel, Lauri Nyman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27971 (`arXiv:2604.27971v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable theoretical results in Sections 1–4 of `arXiv:2604.27971v2` (`main_rev1.tex`) are formalized inside `namespace Papers.arxiv_2604_27971` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms:

- **Covered theorems and constructions**: constructive Modified Gram–Schmidt FGMRES and FFOM algorithms (`fgmresVVec`, `fgmresZVec`, `fgmresRectH`, `fgmresH`, `fgmresIter`, `fgmresResidual`, `ffomCoeff`, `ffomIter`, `ffomResidual`, `precondResidual`), the a posteriori FGMRES–FFOM bound, Brown-type FGMRES–FFOM residual equality and nonsingularity criterion for $H_m$, inhomogeneous (`γ_m`) and uniform (`ω_m`) contraction recurrences, Chebyshev and characteristic-root bounds for FGMRES and FFOM, exact $\mu = 1 / 2$ endpoint formulas, threshold bounds for $0 < \mu \le \mu_m$, monotonicity of $\omega_m(\mu)$, Phase 2 asymptotic contraction rate $\sin(\frac{1}{2} \arcsin(2\mu)) \le \sqrt{\mu}$, finite termination in at most $N$ iterations, and sharpness for general invertible matrix preconditioners and `FGMRES-GMRES(k)`.
- **Open conjecture**: Section 4's sharpness conjecture for arbitrary fixed sequences of invertible matrix preconditioners is defined as `MatrixPrecondSharpnessConjecture : Prop` (`Papers/arxiv_2604_27971/Sharpness.lean`).
- **Omitted empirical benchmarks**: Section 5 (`Numerical demonstrations`, MATLAB R2026A plots for a $2500 \times 2500$ constructed matrix and an $85{,}623 \times 85{,}623$ FEMLAB 3D Poisson discretization) contains numerical experiments rather than mathematical theorems and is not formalized.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (Fig. 1, assumption `‖r_j^P‖ ≤ μ`) | `Papers/arxiv_2604_27971/FgmresProcess.lean` | `fgmresVVec`, `fgmresZVec`, `fgmresRectH`, `fgmresH`, `fgmresIter`, `fgmresResidual`, `ffomIter`, `ffomResidual`, `precondResidual` |
| §2 (a posteriori FGMRES–FFOM bound) | `Papers/arxiv_2604_27971/FgmresProcess.lean` | `norm_fgmresResidual_le_norm_ffomResidual_mul_precondResidual` |
| §3.1 (`prop:ffom_fgmres`, `prop:recurrence_gamma`) | `Papers/arxiv_2604_27971/FgmresProcess.lean`, `Recurrence.lean`, `Convergence.lean` | `fgmresResidual_orthogonal_to_span_AZ`, `inner_fgmresResidual_succ_eq_norm_sq`, `isUnit_fgmresH_iff_norm_fgmresResidual_lt`, `norm_ffomResidual_eq`, `gammaSeq`, `fgmres_nonbreakdown_of_gammaSeq_lt_one`, `norm_fgmresResidual_le_gammaSeq_mul` |
| §3.2 (`prop:recurrence`, `lem:monotonic_omega`, `lem:monotonic_in_mu`, `thm:explicit_bound`, threshold `μ_m`) | `Papers/arxiv_2604_27971/Recurrence.lean`, `Convergence.lean` | `omegaSeq`, `omegaSeq_strictMono`, `omegaSeq_strictMono_mu`, `norm_fgmresResidual_le_omegaSeq_mul`, `bSeq_eq_chebU`, `muThresh`, `norm_fgmresResidual_le_cheb_bound`, `norm_fgmresResidual_le_explicit_bound`, `norm_fgmresResidual_half` |
| §3.3 (`cor:localrate`, `prop:mu_range`, termination in `≤ N` steps) | `Papers/arxiv_2604_27971/Recurrence.lean`, `Convergence.lean` | `omegaSeq_eq_sqrt_mu_mul_chebU_ratio`, `norm_fgmresResidual_le_local_rate`, `tendsto_omegaSeq_eq_phaseTwoRate`, `phaseTwoRate_le_sqrt_mu`, `tendsto_phaseTwoRate_half`, `fgmresResidual_card_eq_zero` |
| §3.4 (FFOM Chebyshev bound) | `Papers/arxiv_2604_27971/Convergence.lean` | `norm_ffomResidual_le_cheb_bound`, `norm_ffomResidual_le_cheb_bound_of_ne_zero`, `norm_ffomResidual_le_explicit_bound`, `norm_ffomResidual_half` |
| §3.5 (poor preconditioners `0 < μ ≤ μ_m`) | `Papers/arxiv_2604_27971/Convergence.lean` | `norm_fgmresResidual_le_cheb_bound_of_le_muThresh`, `norm_fgmresResidual_muThresh_le` |
| §4 (`thm:sharpness`, `thm:sharpness_gmres`, Conjecture) | `Papers/arxiv_2604_27971/Sharpness.lean` | `sharpness_general`, `sharpness_gmres`, `MatrixPrecondSharpnessConjecture` |
| Concrete non-vacuity witness (`N = 3`) & auxiliary counterexamples | `Papers/arxiv_2604_27971/Convergence.lean`, `Sharpness.lean` | `exists_fgmres_convergence_witness_fin_three`, `explicit_bound_counterexample_at_half`, `ffom_full_explicit_counterexample_at_half`, `gmres_sharpness_formula_typo_counterexample` |
