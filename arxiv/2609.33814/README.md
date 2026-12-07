# Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear Memory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel J. K. Chin and Maximilian Schiffer, *"Annealed Sinkhorn with
Momentum: Certified Unregularized Optimal Transport in Linear Memory"*
([`arXiv:2609.33814v1`](https://arxiv.org/abs/2609.33814), `math.OC`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear Memory*
- **Author(s)**: Samuel J. K. Chin, Maximilian Schiffer
- **Copyright**: Copyright © 2026 Samuel J. K. Chin, Maximilian Schiffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33814 (`arXiv:2609.33814v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Main Results

Every mathematical definition, lemma, proposition, corollary, algorithm recursion, and appendix
derivation in `arXiv:2609.33814v1` is formalized inside `namespace Papers.arxiv_2609_33814` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem
axioms and zero conditional hypotheses. Empirical GPU wall-clock timings, floating-point DOTmark
ablation curves, and visual color-transfer benchmark tables in Section 4 and Appendices G–H are
experimental evaluations rather than mathematical theorems; all mathematical definitions and exact
identities introduced in those sections (the `2 × 2` momentum/kernel ablation, Debiased Annealed
Sinkhorn `θ_k`, matched-temperature schedule ratios, running-best bounds, certification delay, and
barycentric projection) are formalized.

Reusable unregularized discrete optimal transport duality, matrix oscillation, and one- and
two-sided Altschuler–Niles-Weed–Rigollet marginal-feasibility plan rounding are developed in
`PaperLib/MeasureTheory/OptimalTransport/PlanRounding.lean` on top of `TauCeti`'s canonical
`Matrix.transportPolytope`, `Matrix.HasMarginals`, `Matrix.IsDiagonalScaling`, `Matrix.relEntropy`,
`Matrix.entropicTransportObjective`, `Matrix.sinkhornUpdate`, and `Matrix.logSinkhornUpdate`
carriers.

Key formalized results in `Papers/arxiv_2609_33814/`:

- **Non-Recursive Primal Update (`bdrsX_eq_diag_hadamardPow_diag`,
  `bdrsX_succ_eq_diag_hadamardPow_diag`, `bdrsX_succ_eq_diagonal_mul_hadamardPow`,
  `bdrsX_succ_apply_eq_exp`)**: Unrolls the primal–dual BDRS matrix iterate into
  `X^{k+1} = \mathrm{diag}(a^k) K^{\odot(k+1)} \mathrm{diag}(b^k)` and its entrywise exponential
  representation `\exp(\log a_i^k + \log b_j^k - \frac{k+1}{\eta} C_{ij})`, together with exact
  column feasibility `sum_bdrsX_succ_eq_col`.
- **Equivalence with IPOT (`L = 1`) and MDOT Entropic Path (`bdrs_eq_ipot`,
  `mdot_subproblem_eq_entropicPath`, `mdot_eq_ipot_along_entropicPath`)**: Establishes exact
  iterate coincidence between primal–dual BDRS and warm-started IPOT with a single inner Sinkhorn
  step, and proves that exact MDOT and exact IPOT trace the identical entropic regularization path
  under matched step sizes `\gamma_{k+1} = \gamma_k + \Delta\gamma_k`.
- **Cumulative Dual Updates and Standalone Dual BDRS (`bdrs_cumulative_dual_updates`,
  `dualBdrs_eq_bdrs`)**: Eliminates both the `m × n` primal plan `X^k` and step multipliers
  `u^k, v^k`, proving that the vector-only Dual BDRS recursion reproduces `(a^k, b^k, X^{k+1})`
  identically at every iteration `k`.
- **Annealed Sinkhorn with Momentum and Debiased Annealed Sinkhorn
  (`dualBdrs_is_annealedSinkhorn_with_momentum`, `log_dualBdrsExtrap_eq`,
  `ablationSinkhorn_false_false_eq`, `ablationSinkhorn_true_true_eq`,
  `dasTheta_invLinearTemp_eq_ite`)**: Formalizes the `2 × 2` kernel/momentum modification relative
  to standard Annealed Sinkhorn under `\eta_k = \eta / (k + 1)`, proves unit inertial extrapolation
  in log column scalings `\log \widetilde{b}^{k-1} = \log b^{k-1} + (\log b^{k-1} - \log b^{k-2})`,
  and derives the closed-form Debiased Annealed Sinkhorn parameter `\theta_1 = 0`,
  `\theta_k = 1 / k` (`k ≥ 2`).
- **Overrelaxed BDRS, BPRS Relation, and Temperature Matching (`bprsHalf_eq_bprsSingle`,
  `bprsInterpUpdate_one`, `bprsInterpUpdate_two`, `dualObdrs_eq_obdrs`,
  `dualObdrs_eq_obdrs_of_mem_Ico`, `dualObdrs_one_eq_dualBdrs`, `matchedTemp_floor_mismatch`,
  `matchedTerminalTemp_eq`)**: Proves equivalence of half-step and single-step BPRS, derives the
  standalone linear-memory Dual O-BDRS recursion unifying annealed and geometric overrelaxed
  Sinkhorn for `\lambda \in [1, 2)` via the row-substitution identity
  `\alpha^{k-1} \odot (\alpha^k \oslash \alpha^{k-1})^{\odot 1/\lambda} = \widehat{\alpha}^k`,
  proves exact recovery of BDRS and Dual BDRS at `\lambda = 1`, and establishes both temperature
  matching identities.
- **Anytime Primal–Dual Certificate and Stabilized Log-Domain Upper Bound
  (`primalDualCertificate`, `primalDualCertificate_unitCost`, `dualBdrs_primalDualCertificate`,
  `dualObdrs_primalDualCertificate`, `stableUpperBound_eq_certUpperBound`,
  `one_le_stableColDenom_and_le_card`, `stableColMeanCost_bounds`)**: Proves Kantorovich dual
  feasibility of `(f, g)` and feasible one-sided column repair `\widehat{Z} \in \Pi(r, c)` with
  `L \le p^\star \le \langle C, \widehat{Z}\rangle \le U` and `0 \le \langle C, \widehat{Z}\rangle
  - p^\star \le U - L`, instantiated unconditionally on both Dual BDRS and Dual O-BDRS, together
  with exact column-max-shifted log-domain evaluation free of denominator underflow (`1 \le D_j \le
  |I|`).
- **Log-Domain Dual O-BDRS Execution, Certification Delay, and Non-Vacuity
  (`exp_logObdrs_eq_dualObdrs`, `logObdrs_stopping_soundness`, `oracleStopIter_le_certStopIter`,
  `one_le_certDelay`, `one_le_budgetCertDelay`, `dualBdrs_certifiedGap_stopping`,
  `dualObdrs_certifiedGap_stopping`, `barycentricProjection_mem_of_convex`,
  `exists_nondegenerate_obdrs_certificate_witness`)**: Proves exact exponentiation equivalence of
  the `LogSumExp` Dual O-BDRS solver, certified `\tau`-optimality upon termination, conservatism
  `D(\tau) \ge 1` of exact and budget-capped certification delay, convex-set invariance of
  barycentric projection, and joint satisfiability on a concrete non-degenerate `2 × 2` instance.

## Module Map

| Source location (`arXiv:2609.33814v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| General OT duality, oscillation, and Altschuler–Niles-Weed–Rigollet plan rounding | `PaperLib/MeasureTheory/OptimalTransport/PlanRounding.lean` | `Matrix.unregularizedTransportCost`, `Matrix.unregularizedDualValue`, `Matrix.unregularizedTransportValue`, `Matrix.exists_unregularizedTransportValue_eq_dual`, `Matrix.osc`, `Matrix.rowFeasibleRepair`, `Matrix.roundPlan` |
| §2 Background & Lemma 1 (`main_content.tex`, Appendix A) | `Papers/arxiv_2609_33814/Defs.lean` | `shannonEntropy`, `entropicRegObjective`, `unregularizedOt_strongDuality`, `gibbsKernel`, `invLinearTemp`, `overrelaxedTemp`, `bdrsState`, `sum_bdrsX_succ_eq_col`, `bdrsX_succ_eq_diag_hadamardPow_diag`, `bdrsX_succ_apply_eq_exp` |
| §3.1 BDRS = IPOT & MDOT path (`main_content.tex`, Appendix B) | `Papers/arxiv_2609_33814/IpotMdot.lean` | `ipotState`, `bdrs_eq_ipot`, `mdotSubproblemObjective`, `ipotSubproblemObjective`, `mdot_subproblem_eq_entropicPath`, `mdot_eq_ipot_along_entropicPath` |
| §3.2 Dual BDRS, Corollary 1, Remark 1 & DAS (`main_content.tex`, Appendix C, Appendix G.1) | `Papers/arxiv_2609_33814/DualBdrs.lean` | `bdrs_cumulative_dual_updates`, `dualBdrsState`, `dualBdrs_eq_bdrs`, `annealedSinkhornPlan`, `ablationSinkhornState`, `dualBdrs_is_annealedSinkhorn_with_momentum`, `dasTheta_invLinearTemp_eq_ite` |
| §3.3 Overrelaxed BDRS, BPRS & temperature matching (`main_content.tex`, Appendices D, E, G.2) | `Papers/arxiv_2609_33814/OverrelaxedBdrs.lean` | `stepCorrection`, `bprsHalf_eq_bprsSingle`, `bprsInterpUpdate`, `obdrsState`, `obdrs_one_eq_bdrs`, `dualObdrsState`, `mul_geomOverrelax_div_rpow_inv`, `dualObdrs_eq_obdrs`, `matchedTemp_floor_mismatch`, `matchedTerminalTemp_eq` |
| §3.4 Primal–Dual Certificate & Algorithm 2 (`main_content.tex`, Appendix F) | `Papers/arxiv_2609_33814/PrimalDualCertificate.lean` | `certPlan`, `certDualF`, `certDualG`, `certLowerBound`, `certUpperBound`, `certRepairedPlan`, `primalDualCertificate`, `primalDualCertificate_unitCost`, `stableUpperBound`, `one_le_stableColDenom_and_le_card`, `stableUpperBound_eq_certUpperBound` |
| §3.4 Shared scalings, §3.5 Algorithm 1 & `2 × 2` witness (`main_content.tex`) | `Papers/arxiv_2609_33814/LogDomainExecution.lean` | `dualObdrs_one_eq_dualBdrs`, `dualBdrs_primalDualCertificate`, `dualObdrs_primalDualCertificate`, `matrixLse`, `logObdrsState`, `exp_logObdrs_eq_dualObdrs`, `logObdrs_stopping_soundness`, `exists_nondegenerate_obdrs_certificate_witness` |
| §4 & Appendices G.3–G.4 Certification delay & barycentric projection | `Papers/arxiv_2609_33814/CertificationDelay.lean` | `bestUpperBound`, `bestLowerBound`, `oracleGap`, `certifiedGap`, `oracleStopIter_le_certStopIter`, `one_le_certDelay`, `one_le_budgetCertDelay`, `dualBdrs_certifiedGap_stopping`, `dualObdrs_certifiedGap_stopping`, `barycentricProjection_mem_of_convex` |
| Umbrella export | `Papers/arxiv_2609_33814.lean` | Exports all seven paper modules |
