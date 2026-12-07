# Fluid Antenna Multiple Access for Noise Modulation (`arXiv:2608.30104v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hadi Zayyani and Felipe A. P. de Figueiredo, *"Fluid Antenna Multiple Access for Noise Modulation"* (`arXiv:2608.30104v1`, compiled source `fama_noisemod_fama_journal.tex`).

## Scope

- **Verification status**: Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Formalized content**: Covers all analytical definitions, identities, inequalities, Theorem 1, and Corollaries 1–2 from Sections II–VIII of `arXiv:2608.30104v1`. Empirical Monte Carlo simulation plots in Section VIII-B are numerical illustrations rather than mathematical theorems and are not formalized.

## Module & Section Correspondence

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_30104/Model.lean`](Papers/arxiv_2608_30104/Model.lean) | Section II | Two-level NoiseMod power levels `P_0, P_1` (`noiseModLowLevel`, `noiseModHighLevel`), received variance `V_{k,b} = σ_w^2 + J_k + H_k P_b`, finite-sample energy statistic `T_k` and `Gamma(N_s, 1)` law (`hasLaw_normalizedEnergy_gammaMeasure`), Jakes correlation matrix `R_k` and positive semidefiniteness via Jacobi–Anger (`jakesCorrelationMatrix_posSemidef`), and integer-`μ` `κ`-`μ` joint fading law (`kappaMuJointMeasure`). |
| [`Papers/arxiv_2608_30104/Detector.lean`](Papers/arxiv_2608_30104/Detector.lean) | Section III | Maximum-likelihood energy threshold `η_ML(V_0, V_1)` (`mlEnergyThreshold`), strict bounds `V_0 < η_ML < V_1`, likelihood intersection (`gammaPDFReal_eq_at_mlEnergyThreshold`), exact conditional BEP `p_e(N_s, V_0, V_1)` (`exactCondBEP`), scale invariance (`exactCondBEP_scale_inv`), bounds `0 < p_e < 1 / 2`, regularized incomplete Gamma tail formula (`exactCondBEP_eq_gammaMeasure_prob`), and variance-ratio parameterization `p_e(N_s, ρ)` (`bepOfRatio`). |
| [`Papers/arxiv_2608_30104/Interference.lean`](Papers/arxiv_2608_30104/Interference.lean) | Section IV | Port marginal projection (`map_port_kappaMuJointMeasure`), single-port integer-`μ` `κ`-`μ` noncentral chi-squared law (`hasLaw_kappaMuSinglePort_noncentralChiSquared`, `hasLaw_kappaMuPort_noncentralChiSquared`), single-port MGF (`kappaMu_mgf_eq`), and random-bit aggregate interference MGF (`aggregateInterference_mgf_eq`). |
| [`Papers/arxiv_2608_30104/InterferenceMoments.lean`](Papers/arxiv_2608_30104/InterferenceMoments.lean) | Section IV | Closed-form single-port mean and variance (`kappaMu_mean_eq`, `kappaMu_variance_eq`) and exact mean (`aggregateInterference_mean_eq`) and variance (`aggregateInterference_variance_eq`) of random-bit aggregate interference. |
| [`Papers/arxiv_2608_30104/InterferenceClosure.lean`](Papers/arxiv_2608_30104/InterferenceClosure.lean) | Section IV | Conditional common-scale MGF closure (`commonScale_aggregateInterference_mgf_eq`) and unconditional mixture non-closure (`twoLevelMixture_ne_singleKappaMu`). |
| [`Papers/arxiv_2608_30104/Selection.lean`](Papers/arxiv_2608_30104/Selection.lean) | Section V | Exact derivative `dp_e / dρ = -z f_N(z) / (2 ρ) < 0` (`hasDerivAt_bepOfRatio`), strict antitonicity (`strictAntiOn_bepOfRatio`), **Theorem 1** optimal noise-aware port selection `k^* = argmax_k H_k / (σ_w^2 + J_k)` (`isMinOn_exactCondBEP_iff_isMaxOn_noiseAwareMetric`), **Corollary 1** SIR limit and weak-interference counterexample (`tendsto_noiseAwareMetric_zero_noise`, `sir_suboptimal_weak_interference`), and **Corollary 2** intrinsic finite-sample BEP floor (`intrinsicBEPFloor`, `tendsto_bepOfRatio_atTop_intrinsicBEPFloor`). |
| [`Papers/arxiv_2608_30104/IndependentPortsAndSensing.lean`](Papers/arxiv_2608_30104/IndependentPortsAndSensing.lean) | Sections VI, VII, VIII | Conditional metric CDF (`condMetricCDF`), bit-vector and binomial order-statistic mixtures (`prob_forall_ports_le_eq_iidPortMaxCDFVector`, `iidPortMaxCDFVector_eq_binomial`), exact average BEP (`iidPortAverageBEP`), Jensen optimism gap vs. naive `F_Z^{N_p}` (`naiveUnconditionalMaxCDF_le_exact`, `naiveUnconditionalMaxCDF_lt_exact`), Rao–Blackwellized conditional Monte Carlo unbiasedness and variance (`rbmcBEPEstimator_mean_eq`, `rbmcBEPEstimator_variance_eq`), silent and pilot probing Gamma laws (`hasLaw_silentProbingEnergy`, `hasLaw_pilotProbingEnergy`), constrained two-variance calibration boundary collapse and continuous threshold limit (`constrainedCalibVariances_boundary_optimal`, `tendsto_mlEnergyThreshold_right`), acquisition overhead (`acquisitionSamples`, `dataSampleFraction`), and co-channel load-scaling metrics (`nominalMaxLoad`, `conservativeMaxLoad`, `conservativeMaxLoad_le_nominalMaxLoad`). |

## Source & Attribution

- **Title**: *Fluid Antenna Multiple Access for Noise Modulation*
- **Author(s)**: Hadi Zayyani, Felipe A. P. de Figueiredo
- **Copyright**: Copyright © 2026 Hadi Zayyani, Felipe A. P. de Figueiredo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30104 (`arXiv:2608.30104v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
