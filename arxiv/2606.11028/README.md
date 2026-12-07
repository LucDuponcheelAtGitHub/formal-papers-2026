# Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill Functions (`arxiv-2606.11028`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ismail Belgacem, *Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill Functions* (`arXiv:2606.11028`).

## Source & Attribution

- **Title**: *Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill Functions*
- **Author(s)**: Ismail Belgacem
- **Copyright**: Copyright © 2026 Ismail Belgacem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11028 (`arXiv:2606.11028v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

This formalization covers every mathematical definition, proposition, theorem, remark, and analytical comparison in `paper1_corrected.tex` (`arXiv:2606.11028`), built on canonical `Mathlib` (`Real.sigmoid`, `ContDiff`, `HasFDerivAt`, `Matrix`) and `PaperLib` (`PropositionalLogic.PropFormula`, `ODE.IsGlobalODESolutionIci`, `Matrix.gershgorinRowDisk`, `Dynamics.HasNegSchwarzianOn`) carriers strictly inside `namespace Papers.arxiv_2606_11028`. Numerical ODE integration plots (Figures 2–6, R/Mathematica solver outputs) are empirical illustrations outside formal proof, while all mathematical properties of the underlying models and Table 2 parameters (Section 5) are proved formally.

## Module Structure

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2606_11028.LogisticDefs` | Sections 2, 3.3, 4.4 | `logisticPos`, `logisticNeg`, `hillPos`, `hillNeg`, `logitInv`, `logisticPosAntideriv`, Schwarzian bounds, slope matching, rescaling equivalence, scalar integrating-factor box invariance, Barbalat's lemma |
| `Papers.arxiv_2606_11028.TwoGeneOscillator` | Section 3.1 (Theorem 3.1) | `OscillatorParams`, `oscillatorField`, `oscillatorJacobian`, `oscillatorEquilibrium`, `theorem_no_hopf` |
| `Papers.arxiv_2606_11028.ToggleSwitch` | Section 3.2 (Proposition 3.2) | `ToggleParams`, `toggleField`, `toggleJacobian`, `toggleMap`, `proposition_toggle`, `toggle_hyperbolic_dichotomy`, `symm_toggle_bistable_iff`, `symm_toggle_pitchfork` |
| `Papers.arxiv_2606_11028.DeMorganAndWellPosedness` | Sections 4.1–4.2 (Propositions 4.1–4.2) | `deMorganPhi`, `deMorganPhiVec`, `booleanSystemField`, `ParallelNetwork`, `toggleParallelNetwork`, `parallelField`, `proposition_demorgan`, `proposition_wellposedness` |
| `Papers.arxiv_2606_11028.BooleanRecovery` | Section 4.3 (Theorem 4.3) | `boolVertex`, `thresholdMargin`, `booleanSystemJacobian`, `theorem_boolean_recovery`, `toggle_boolean_recovery` |
| `Papers.arxiv_2606_11028.TraynardModel` | Section 5 (Traynard 11-gene network) | `traynardRules`, `traynardField`, `traynardPhi_*`, `traynard_global_bounds_and_exp_ceiling`, `traynard_finite_time_entry`, `traynard_no_proliferative_fixedPoint`, `traynardBoolStep_eq_self_iff`, `traynard_quiescent_boolean_recovery`, `traynard_distinct_quiescent_equilibria` |
| `Papers.arxiv_2606_11028.SamuilikAndControl` | Sections 6–7 & Conclusion (Proposition 7.1) | `samuilikWeightedSum`, `wsOr`, `dmOr`, `dmNor`, `feedbackLinearLaw`, `proposition_tracking`, `proposition_tracking_nonvacuous`, `logisticNegScaled`, `satBoundary` |
| `Papers.arxiv_2606_11028` | Root umbrella | Publicly re-exports all seven submodules |

## Paper-to-Lean Correspondence

| Paper Result | Source Location (`paper1_corrected.tex`) | Lean Declaration (`Papers.arxiv_2606_11028.*`) |
| --- | --- | --- |
| Theorem 3.1 (`thm:no_hopf`) — Global asymptotic stability and absence of Hopf bifurcation | `paper1_corrected.tex:503-570` | `theorem_no_hopf` |
| Proposition 3.2 (`prop:toggle`) — Dynamics of the logistic toggle switch (parts (i)–(iv)) | `paper1_corrected.tex:603-683` | `proposition_toggle`, `toggle_hyperbolic_dichotomy`, `symm_toggle_bistable_iff`, `symm_toggle_pitchfork` |
| Proposition 4.1 (`prop:demorgan`) — Structural properties of the De Morgan map $\Phi$ | `paper1_corrected.tex:915-999` | `proposition_demorgan` |
| Proposition 4.2 (`prop:wellposedness`) — Global well-posedness and forward invariance | `paper1_corrected.tex:1081-1147` | `proposition_wellposedness` |
| Theorem 4.3 (`thm:boolean_recovery`) — Boolean fixed-point recovery and exponential stability | `paper1_corrected.tex:1177-1264` | `theorem_boolean_recovery`, `toggle_boolean_recovery` |
| Section 4.4 (`sec:weight_equivalence`) — Fixed-weight vs. weighted formulation equivalence | `paper1_corrected.tex:1285-1406` | `logisticPos_weighted_eq_rescaled`, `logisticNeg_weighted_eq_rescaled` (in `LogisticDefs`) |
| Section 5 (`ex:traynard`) — Traynard 11-gene cell-cycle model, Table 2 parameters, Boolean fixed-point analysis & recovery | `paper1_corrected.tex:1408-1663` | `traynardRules`, `traynardPhi_*`, `traynard_global_bounds_and_exp_ceiling`, `traynard_no_proliferative_fixedPoint`, `traynardBoolStep_eq_self_iff`, `traynard_quiescent_boolean_recovery` |
| Section 6 (`sec:comparison_literature`, Remark `rem:samuilik_collapse`, AND/OR/NOR gates) | `paper1_corrected.tex:1665-2338` | `samuilikRepression_midpoint_neg`, `samuilikRepression_benchmark_oscillator_collapse`, `deriv_mixed_wsOr`, `deriv_mixed_dmOr_neg`, `dmNor_eq_one_sub_dmOr`, `samuilikPrescribedTheta_neg_of_neg_weights` |
| Proposition 7.1 (`prop:tracking`) — Exact exponential tracking via feedback linearisation | `paper1_corrected.tex:2429-2458` | `proposition_tracking`, `proposition_tracking_nonvacuous`, `feedbackLinearLaw_bounded_on_Icc` |
