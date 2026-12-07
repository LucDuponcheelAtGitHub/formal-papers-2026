# Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness (`arXiv:2610.29192v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`, `arXiv:2610.29192`), inside `namespace Papers.arxiv_2610_29192`.

## Formalization Notes

Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`, `arXiv:2610.29192`).

None.

## Source & Attribution

- **Title**: *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness*
- **Author(s)**: Dimitris Oikonomou, Nicolas Loizou
- **Copyright**: Copyright © 2026 Dimitris Oikonomou, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29192 (`arXiv:2610.29192`, formalized version `arXiv:2610.29192v1`, submitted 2026-10-21); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, theorems, remarks, and deterministic analytical verification claims in Sections 1–3, Section 4.1, and Appendices B–D and E.1 of `arXiv:2610.29192v1` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses:

- General Hilbert-space results are stated over arbitrary complete real inner product spaces `(H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`, reusing `Optimization.IsGeneralizedSmooth` and `TauCeti.IsPolyakLojasiewicz`.
- One-dimensional counterexamples and necessary collinear scaling constructions (Proposition 2.1, Theorem 2.2, and Section 4.1 / Appendix E.1) are stated directly on `ℝ`.
- Section 4.2 and Appendix E.2 report stochastic minibatch deep neural network experiments (ResNet-20/32 on CIFAR-10/100) outside the deterministic mathematical scope of the paper and are not formalized.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_29192/Defs.lean` | Optimal value `infVal`, curvature smoothness classes (`IsSmoothObjective`, `gradCurvatureScale`, `IsL0L1Objective`, `lossCurvatureScale`, `IsH0H1Objective`), admissible scales (`IsAdmissibleCurvatureScale`), $\mu$-PL (`IsPLObjective`), relative gradient distortion (`relGradDistortion`), SAM / USAM / collinear / CS-SAM / CS-GD updates, and rate constants (`expSlope`, `expRemOmega`, `csSamChi`, `csSamC0`) | Section 1, Section 2.1–2.2, Section 3, Algorithm 1 |
| `Papers/arxiv_2610_29192/EndpointFailures.lean` | Fixed-radius SAM two-cycle and non-convergence on $f(x) = x^2 / 2$ (`prop_endpoint_failures_sam`), USAM sign alternation and divergence on $f(x) = x^4 / 4$ (`prop_endpoint_failures_usam`), and necessary collinear multiplier scaling (`thm_necessary_scaling`) | Section 2.1, Appendix C |
| `Papers/arxiv_2610_29192/CurvatureScales.lean` | Differential Grönwall inequality for absolutely continuous functions (`lem_gronwall`), loss-scale self-bounding and zero-scale dichotomy (`lem_selfbound`, `lem_zeroscale`), and admissibility of constant, $(L_0, L_1)$, and $(H_0, H_1)$ curvature scales (`prop_admissible_smooth`, `prop_admissible_gradScale`, `prop_admissible_lossScale`) | Section 2.2, Appendix B (Lemmas B.1, B.7, B.8), Appendix C |
| `Papers/arxiv_2610_29192/AdmissibleStep.lean` | Exponential remainder monotonicity, local gradient and Taylor bounds (`lem_local`), optimality-gap lower bound (`lem_gap`), CS-SAM step geometry (`lem_geometry`), uniform distortion control (`thm_relative_control`), per-step descent (`lem_descent`), convex Fejér contraction (`lem_fejer`), and quadratic-decrease sequence recursion (`lem_recursion`) | Section 2.2 (Theorem 2.5), Appendix B (Lemmas B.2–B.6, B.9), Appendix C |
| `Papers/arxiv_2610_29192/GradScaleRates.lean` | SAM and USAM distortion bounds under $L$- and $(L_0, L_1)$-smoothness, gradient-scale descent (`descent_gradScale`), Theorem 3.1 nonconvex, convex, and PL rates (`thm_L_rates`), and $\rho = 0$ CS-GD recovery including $\gamma = \log 2$ (`csGd_L_rates`, `csGd_L_rates_log_two`) | Section 2.1 (eqs. (6)–(7)), Section 3.1 (Theorem 3.1), Appendix C, Appendix D.1 |
| `Papers/arxiv_2610_29192/LossScaleRates.lean` | $(L_0, L_1) \implies (H_0, H_1)$ scale dominance and class inclusion (`gradCurvatureScale_le_lossBound`, `IsL0L1Objective.isH0H1Objective`, `prop_admissible`), loss-scale descent (`descent_lossScale`), Theorem 3.2 nonconvex, convex, and PL rates (`thm_H_rates`), $\rho = 0$ CS-GD recovery (`csGd_H_rates`, `csGd_H_rates_log_two`), and Remark 3.3 step distinction (`csSamStep_gradScale_ne_lossScale_quarticObj`) | Section 2.2 (Proposition 2.4(iv)), Section 3.2 (Theorem 3.2, Remark 3.3), Appendix C, Appendix D.2 |
| `Papers/arxiv_2610_29192/Verification.lean` | Parameter regime $\rho = \gamma = 1/8$, analytical quadratic and quartic trajectory and distortion verification, and Hilbert-space radial quartic-quadratic (`hilbertQuarticObj`) proving joint non-vacuity and concrete CS-SAM rate instantiations beyond classical smoothness (`joint_nonvacuity_beyond_smoothness`, `hilbertQuarticObj_csSam_rates`) | Section 4.1, Appendix E.1 |
| `Papers/arxiv_2610_29192.lean` | Umbrella export of all modules for `Papers.arxiv_2610_29192` | Full formalization |
