# Formalization of `arXiv:2607.04316`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Netzer Moriya, *"A Gaussian-Perron Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"* (`arXiv:2607.04316`), in namespace `Papers.arxiv_2607_04316`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Netzer Moriya, *"A Gaussian-Perron Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*, `arXiv:2607.04316` (`nRHD_8.tex`).

None.

## Source & Attribution

- **Title**: *A Gaussian-Perron Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2026 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04316 (`arXiv:2607.04316v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytic definition, lemma, proposition, theorem, corollary, and mathematical remark in `nRHD_8.tex` (Sections 1–8 and Appendices A1–A2) is formalized with complete proofs under standard Lean axioms:

- **Unconditional results**: the completed $\xi$-function decomposition, horizontal $\xi$-force $B(s)$, and critical-line symmetry (Section 1 / Section 1.3), the Gaussian–Perron smoothed prime field, its $\mathrm{erfc}$ series representation, and the prime-force defect $\Delta_{X,\alpha}$ (Section 2), the vertical-strip logarithmic derivative bound away from singularities and existence of admissible horizontal heights (Section 3), the contour-shifted explicit prime-force defect formula (Section 3), finiteness and vanishing of crossed trivial zeros (Section 4), the exact selected-zero formula, universal critical-line selected-zero profile, and off-line linear $\log X$ spike (Section 5), the explicit nonlocal remainder decomposition (Section 6), the Gaussian damping functional, damping-region geometry, finite-window damping certificate, pole-damping asymptotics and smoothing-width criterion, and large-height Gaussian tail (Section 7 and Appendix A1), convergence of truncated prime-power sums and real-shift selected-zero identity (Section 8), and an unconditional existence proof of a simple critical-line zero $\rho_0 = \frac{1}{2} + i\gamma_0$ ($14 < \gamma_0 < 671$) verifying joint non-vacuity of the main hypotheses.
- **Conditional results**: Theorem `thm:full-remainder-localization` and Corollary `cor:conditional-full-profile` (Section 7 and Appendix A1) are proved conditionally under the paper's four explicit damping, pole, and shifted-contour hypotheses; Theorem `thm:rh-full-local-profile` (Section 7) and Appendix A2 (`lem:rh-zero-localization`, `lem:rh-pole-trivial`, `lem:rh-contour-decay`) take Mathlib's `RiemannHypothesis` as an explicit hypothesis binder.
- **Numerical illustrations outside theorem scope**: Section 8's floating-point overlay plot (`fig:prime-side-first-zero-overlay`), numerical discrepancy table (`tab:prime-side-robustness`), and Appendix A3's surface visualization (`fig:selected-zero-profiles`) are numerical diagnostics not used in the proofs; the analytic real-shift formula and convergence of the truncated prime-power field $P_{X,\alpha}^{(N)}(s) \to P_{X,\alpha}(s)$ from Section 8 are formalized.

## Module Structure

| Module | Source sections | Main declarations |
| --- | --- | --- |
| [`Papers/arxiv_2607_04316.lean`](Papers/arxiv_2607_04316/) | Root export | Re-exports all 8 submodules |
| [`Basic.lean`](Papers/arxiv_2607_04316/Basic.lean) | Sec. 1 / Sec. 1.3 (Def. of $B(s)$, Remarks, `rem:symmetry`) | `xiArchimedeanTerm`, `logDeriv_riemannXi_eq_add_logDeriv_riemannZeta`, `logDeriv_riemannZeta_eq_neg_tsum`, `horizontalXiForce`, `horizontalXiForce_eq_mul_deriv_log_norm`, `horizontalXiForce_one_half_sub` |
| [`PrimeSmoothing.lean`](Papers/arxiv_2607_04316/PrimeSmoothing.lean) | Sec. 2 (Def. of $P_{X,\alpha}$, Prime-side rep., Def. of $\Delta_{X,\alpha}$), Sec. 8 | `gaussianPerronKernel`, `smoothedPrimeIntegral`, `smoothedPrimeField`, `gaussianPerronWeight`, `gaussianPerronWeightIntegral_eq_erfc`, `smoothedPrimeField_eq_tsum`, `primeForceDefect`, `truncatedPrimePowerField`, `tendsto_truncatedPrimePowerField` |
| [`StripLogDeriv.lean`](Papers/arxiv_2607_04316/StripLogDeriv.lean) | Sec. 3 (`lem:log-derivative-away`, `lem:admissible-heights`), App. A1 (`lem:zero-counting-input`) | `IsNontrivialZero`, `zeroMult`, `IsSimpleNontrivialZero`, `exists_sum_zeroMult_abs_sub_le`, `norm_logDeriv_riemannZeta_le_of_separated`, `IsAdmissibleHeightSeq`, `exists_admissibleHeightSeq`, `canonicalAdmissibleSeq` |
| [`LocalProfiles.lean`](Papers/arxiv_2607_04316/LocalProfiles.lean) | Sec. 5 (`lem:exact-local`, `thm:central-profile`, `thm:offline-spike`), Sec. 8 | `singleZeroLocal`, `criticalLineProfile`, `singleZeroLocal_eq_exact`, `singleZeroLocal_critical_asymp`, `tendstoUniformlyOn_singleZeroLocal_critical`, `inv_log_mul_singleZeroLocal_asymp`, `tendsto_abs_singleZeroLocal_atTop_of_ne_half`, `singleZeroLocal_critical_ofReal_pos` |
| [`DampingGeometry.lean`](Papers/arxiv_2607_04316/DampingGeometry.lean) | Sec. 7 (`prop:damping-geometry`, `prop:finite-window-certificate`, pole remark), App. A1 (`lem:large-height-tail`) | `gaussianDamping`, `gaussianDamping_lt_zero_iff`, `finiteWindowMargin`, `finite_window_damping_certificate`, `largeHeightThreshold`, `large_height_gaussian_tail`, `pole_damping_of_sufficient`, `sufficient_pole_damping_iff`, `sufficient_pole_damping_of_one_le` |
| [`ExplicitFormula.lean`](Papers/arxiv_2607_04316/ExplicitFormula.lean) | Sec. 3 (`thm:explicit-defect`), Sec. 4 (`prop:trivial-zero`), Sec. 6 (`prop:explicit-remainder`) | `defectIntegrand`, `crossedZeroSum`, `nonSelectedZeroSum`, `poleContribution`, `trivialZeroContribution`, `shiftedContourLimit`, `nonlocalRemainder`, `trivialZeroContribution_eq_zero_on_compact`, `explicit_field_defect`, `explicit_defect`, `explicit_nonlocal_remainder` |
| [`ConditionalLocalization.lean`](Papers/arxiv_2607_04316/ConditionalLocalization.lean) | Sec. 7 (`thm:full-remainder-localization`, `cor:conditional-full-profile`), App. A1 | `exists_ne_one_and_riemannZeta_ne_zero_near_zero`, `tail_nonSelectedZeroSum_bound`, `pole_term_bound`, `shifted_contour_verticalIntegrable_and_bound`, `full_remainder_localization`, `conditional_full_local_profile`, `cor_conditional_full_profile`, `tendstoUniformlyOn_primeForceDefect_conditional` |
| [`RHProfile.lean`](Papers/arxiv_2607_04316/RHProfile.lean) | Sec. 7 (`thm:rh-full-local-profile`), App. A2 (`lem:rh-zero-localization`, `lem:rh-pole-trivial`, `lem:rh-contour-decay`) | `rh_zero_localization`, `rh_pole_and_trivial_zero_bounds`, `rh_shifted_contour_decay`, `rh_full_remainder_bound`, `rh_full_local_profile`, `rh_full_local_profile_rpow`, `tendstoUniformlyOn_primeForceDefect_of_RH`, `rh_implies_conditional_localization_hypotheses`, `exists_simple_criticalLine_zero_gt_fourteen`, `exists_rh_local_profile_witness` |
