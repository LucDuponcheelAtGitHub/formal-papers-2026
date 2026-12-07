# Lean 4 Formalization of `arXiv:2607.00552v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *L2-L2-gain bounds for quadratic output systems*
- **Author(s)**: Birgit Hillebrecht
- **Copyright**: Copyright © 2026 Birgit Hillebrecht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00552 (`arXiv:2607.00552v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization proves all mathematical results of Birgit Hillebrecht's preprint
`arXiv:2607.00552v2` (`Hil26.tex`) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Specifically, the formalization covers:
- **Section 1** (`\eqref{eq:base_ext}`–`\eqref{eq:fullvectf}`, `\eqref{eq::boundsups}`): LQO system
  dynamics, function-space norms, bivariate outputs, kernels, and transfer function row
  vectorizations.
- **Section 2**: $L_1$ and $L_2$ regularity and association transforms (`lem:assoc`, Lemma 1),
  frequency-$L_1$ intermediate bound (`lem:y-twonorm-bound-Y-onenorm`, Lemma 2), the
  state-quadratic $L_2$-$L_2$ gain bound (`thm:central`, Theorem 1), Remark 1
  (`remark1_thm1_bound_ne_assoc_hinfNorm`), and auxiliary spectral/semidefinite specializations
  showing that for positive/negative semidefinite $M_i$ the supremum over $\Omega \in \mathbb{R}$
  is attained at $\Omega = 0$.
- **Section 3 & Appendix A**: $\omega$-parametrized complex semi-inner product
  $\langle \widetilde{G}_1, \widetilde{G}_2 \rangle_\omega$ (`def:innerprod`, Definition 1),
  induced seminorm and supremum identification (Remark 2), $\omega$-error expansion (Remark 3),
  Kronecker partial-fraction decomposition (`lem:partial-fraction-decomposition`, Proposition 1),
  and complex Sylvester-equation trace evaluation (`thm:lyap_formulation`, Theorem 2).
- **Sections 4–5**: Bilinear output $L_2$-$L_2$ gain bound (`thm:onlyR`, Theorem 3), single-output
  $\mathcal{H}_2$ identification (Remark 5), pure quadratic throughput $L_4$ / $L_2 \cap L_\infty$
  bounds and $L_2$ unboundedness counterexample (`sec:throughput`, `\eqref{eq:onlyP}`), and
  combined bilinear-plus-throughput $\mathcal{H}_\infty$ gain bound (`\eqref{eq:PR}`).
- **Sections 6–7**: Full LQO $L_2$-$L_2$ gain bound for $\mathcal{P} = 0$ (`thm:full`, Theorem 4),
  standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`), and exact rational
  verification of the Section 7 numerical example (`\eqref{eq:example}`), proving the sharp gain
  constant $\sqrt{3598925 / 19808792} \approx 0.42624 < 0.43$.

The empirical Python simulations in Table 1 (`tab:gains`, `Hil26.tex:472-482`) and the qualitative
discussion in Remark 4 and Section 8 (`sec:discussion`) are non-theorem empirical/expository
material.

---

## Module Map

All declarations live in `namespace Papers.arxiv_2607_00552` and are re-exported by
[`Papers/arxiv_2607_00552.lean`](Papers/arxiv_2607_00552/).

| Module | Paper Content | Key Declarations |
| --- | --- | --- |
| [`Norms.lean`](Papers/arxiv_2607_00552/Norms.lean) | Section 1 notation (`vec`, `vtf`, norms) | `vecNorm`, `vecKronecker`, `frobNorm`, `spectralNorm`, `vtf`, `spectralNorm_eq_frobNorm_of_unique` |
| [`Defs.lean`](Papers/arxiv_2607_00552/Defs.lean) | Section 1 (`\eqref{eq:base_ext}`–`\eqref{eq:fullvectf}`), `\eqref{eq::boundsups}` | `MemTimeL2`, `MemTimeLinf`, `causalState`, `linOutput`, `quadStateOutput`, `bilinOutput`, `thruOutput`, `lqoFullOutput`, `bivarTransferQuad`, `bivarTransferFull_row_eq_vec`, `timeLinfNorm_quadStateOutput_le_sSup_bivarQuadStateOutput` |
| [`FrequencyBridge.lean`](Papers/arxiv_2607_00552/FrequencyBridge.lean) | Hurwitz decay, Plancherel/Parseval bridge | `det_sub_ne_zero_of_isHurwitzStable`, `exists_exp_decay_frobNorm`, `causalL2Fourier`, `timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq`, `integral_exp_neg_imag_mul_exp_smul`, `parseval_exp_smul_mul` |
| [`StateFrequency.lean`](Papers/arxiv_2607_00552/StateFrequency.lean) | State regularity, frequency identity, `\eqref{eq:CD}` | `causalState_memTimeLinf`, `causalState_memTimeL2`, `causalL2Fourier_causalState_ae`, `ltiHinfNorm`, `timeL2Norm_linOutput_le_ltiHinfNorm` |
| [`QuadraticStateGain.lean`](Papers/arxiv_2607_00552/QuadraticStateGain.lean) | Section 2 (Lemma 1 `lem:assoc`, Lemma 2, Theorem 1 `thm:central`) | `assoc_quadKernel`, `assoc_quadStateOutput`, `timeL2NormSq_quadStateOutput_le_freqL1Norm`, `timeL2NormSq_quadStateOutput_le_sum_sSup`, `timeL2Norm_quadStateOutput_le`, `symmMatrixAbs`, `sSup_integral_vecNormSq_bivarTransferQuad_eq_of_semidef`, `timeL2Norm_quadStateOutput_le_of_semidef` |
| [`SylvesterInnerProduct.lean`](Papers/arxiv_2607_00552/SylvesterInnerProduct.lean) | Section 3 & Appendix A (Def. 1, Remarks 2 & 3, Thm. 2, Prop. 1) | `sylvesterSol`, `shiftSylvesterSol`, `det_kroneckerSum_sub_imag_ne_zero`, `kronecker_resolventMat_eq_partialFraction`, `innerProdZ`, `antiDiagInnerProd`, `shiftedAntiDiagLFNormSq`, `antiDiagInnerProd_self_eq`, `sSup_shiftedAntiDiagLFNormSq_eq_sum_sSup`, `shiftedAntiDiagLFNormSq_sub_eq`, `antiDiagInnerProd_eq_sylvester_trace` |
| [`BilinearAndThroughput.lean`](Papers/arxiv_2607_00552/BilinearAndThroughput.lean) | Sections 4–5 (Theorem 3 `thm:onlyR`, Remark 5, `\eqref{eq:onlyP}`, `\eqref{eq:PR}`) | `timeL2NormSq_bilinOutput_le`, `timeL2Norm_bilinOutput_le`, `ltiH2Norm`, `timeL2Norm_bilinOutput_le_ltiH2Norm_of_unique`, `timeL2Norm_thruOutput_le`, `exists_memTimeL2_not_memTimeL2_thruOutput`, `timeL2Norm_bilinThruOutput_le` |
| [`FullGainAndExample.lean`](Papers/arxiv_2607_00552/FullGainAndExample.lean) | Sections 6–7 (Theorem 4 `thm:full`, Example `\eqref{eq:example}`) | `lqoFullOutput_memTimeL2_of_P_zero`, `timeL2Norm_lqoFullOutput_le`, `sec7A_isHurwitzStable`, `sec7_antiDiagLFNormSq_eq`, `sec7_gain_const_eq`, `sec7_sSup_gain_const_eq`, `sec7_exact_gain_bound`, `sec7_exact_gain_const_lt_paper`, `sec7_paper_gain_bound` |
| [`NonVacuity.lean`](Papers/arxiv_2607_00552/NonVacuity.lean) | Standing-hypothesis non-vacuity and Remark 1 | `standing_hypotheses_nonvacuous`, `remark1_thm1_bound_ne_assoc_hinfNorm` |
