# On the Impossibility of Estimating the Average Mixing Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nathan A. Judd and Amedeo Roberto Esposito, *On the Impossibility of
Estimating the Average Mixing Time* (`arXiv:2610.10860`, October 2026).

## Source & Attribution

- **Title**: *On the Impossibility of Estimating the Average Mixing Time*
- **Author(s)**: Nathan A. Judd, Amedeo Roberto Esposito
- **Copyright**: Copyright © 2026 Nathan A. Judd, Amedeo Roberto Esposito (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10860 (`arXiv:2610.10860v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical claims in the compiled source `main.tex`
(every definition, assumption, lemma, proposition, theorem, corollary, and mathematical remark)
are formalized in `namespace Papers.arxiv_2610_10860` and exported by `Papers/arxiv_2610_10860.lean`.
Every theorem compiles without `sorry` strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external
megatheorem axioms.

Non-vacuity witnesses (`delayedRegister_nonvacuous`, `assumption2_witness`, and
`checkerboard_nonvacuous`) explicitly verify that all standing hypotheses (`Assumption1`,
`Assumption2`, disjoint tolerance bands, nonempty separating subclasses, and strictly positive
sample-complexity bounds) are jointly inhabited on concrete parameters.

## Module Overview

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2610_10860/Defs.lean` | $\beta$-mixing coefficient (`betaMixingCoeff`), average mixing time (`averageMixingTime`), uniform ergodicity (`isUniformlyErgodicMatrix`), tolerance band (`toleranceBand`), lag effective support and envelope (`lagEffectiveSupport`, `effectiveSupportEnvelope`), stationary trajectory law (`trajectoryLaw`), estimator failure probability (`estimatorFailureProb`), Bernoulli KL and Rademacher KL bound, `lem_confidence_log_refinement`, trajectory KL chain rule, and two-point Bretagnolle–Huber / Le Cam lower bounds. |
| `Papers/arxiv_2610_10860/BinomialTV.lean` | Rademacher product total-variation function `rademacherBlockTV` ($B_k(a)$), continuity, inverse `rademacherBlockTVInv`, and binomial/lattice threshold helpers. |
| `Papers/arxiv_2610_10860/BinomialAtom.lean` | Stirling/binomial lower atom bound `lem_binomial_atom` (`lem:binomial-atom`). |
| `Papers/arxiv_2610_10860/BinomialDerivative.lean` | Binomial tail identity `lem_h_equivalence` (`lem:h-equivalence`), Lipschitz continuity, and almost-everywhere derivative `lem_binomial_equivalent_derivative` (`lem:binomial-equivalent-derivative`). |
| `Papers/arxiv_2610_10860/BinomialInverse.lean` | Finite-scale Lipschitz inverse `prop_finite_binomial_inverse` (`prop:finite-binomial-inverse`) with constant $L = \sqrt{2\pi} e^{17}$ (`rademacherLipConst`). |
| `Papers/arxiv_2610_10860/DelayedRegister.lean` | Delayed-register chain `delayedRegisterMatrix` ($P^{\mathrm{dr}}_{k,a}$), ergodicity/stationarity `lem_delayed_register_kernel`, pre-flush and block formulas `lem_dr_pre_flush_block_formulas`, mixing-time scales `lem_delayed_register_mixing_scales`, main theorem `thm_register_lower` (`thm:register-lower`), confidence refinement `rem_dr_confidence_log_refinement`, and `delayedRegister_nonvacuous`. |
| `Papers/arxiv_2610_10860/CheckerboardLagBounds.lean` | Threshold $\xi_0 = 1/20$, `Assumption1`, lag-profile scalars `rrR`, `rrP`, `rrW`, `rrB`, `rrHinge`, and analytic bounds `lem_rr_confidence_lag_bounds` ($s_{0,1} = 33R/10$), `lem_rr_localised_lag_bounds` ($s_{0,2} = 16R/5$), and `2R`/`4R`/`10R` envelopes. |
| `Papers/arxiv_2610_10860/CheckerboardProfile.lean` | Checkerboard state space `CheckerboardState`, control/hidden block split `blockSplitEquiv`, `splitTheta`, kernel `rareRefreshMatrix`, `lem_checkerboard_kernel`, $t$-step profile `lem_common_average_mixing_coefficient`, `lem_checkerboard_mixing_scales`, and envelope bounds `eq_rr_theorem_target_scale`, `eq_rr_theorem_J_scale`. |
| `Papers/arxiv_2610_10860/CheckerboardConfidence.lean` | Common-coefficient matrices `commonRareRefreshMatrix`, calibrations `rrConfC0`, `rrConfC1`, `lem_rr_confidence_calibration`, one-step/trajectory KL bounds, `thm_rr_confidence_component`, and `rem_rr_confidence_log_refinement`. |
| `Papers/arxiv_2610_10860/MomentMatching.lean` | Bernstein constant `bernsteinAbsConst`, universal constants `cAcc`, `cSize`, `cInf` (`app:rr-constants`), and symmetric moment-matching priors `momentMatchMeasure₀`, `momentMatchMeasure₁` on $[-1, 1]$ with positive-part separation. |
| `Papers/arxiv_2610_10860/PoissonParity.lean` | Product-Poisson parity laws `poissonParityLaw`, shifted cross-moment identity `eq_loc_shifted_poisson_cross`, Poisson mixture `poissonParityMixture`, and factorial-tail $L^2$/TV bound. |
| `Papers/arxiv_2610_10860/PoissonReconstruction.lean` | Product-TV tensorization `tvDist_pi_le_sum`, Poissonized sequence law `poissonSeqLaw`, sufficiency/reconstruction kernel `poissonHistReconKernel`, and `< 1/80` Poissonized mixture TV bound `pi_poissonParityMixture_tvDist_lt`. |
| `Papers/arxiv_2610_10860/Poissonization.lean` | Uniform Poisson lower tail `poissonMeasure_ge_gt_half` and de-Poissonization data-processing inequalities (`dePoissonization_tvDist_le`, `half_tvDist_fixed_lt_of_poisson`). |
| `Papers/arxiv_2610_10860/CheckerboardVaryingPrior.lean` | Size parameters `rrM`, `rrEll`, `Assumption2`, witness `assumption2_witness`, translated priors `rrLocMu0`, `rrLocMu1`, `lem_loc_hidden_coefficient_support`, `lem_coefficient_validity_check`, separating events `rrLocU0`, `rrLocU1`, subclasses `rrLocP0`, `rrLocP1`, and `lem_loc_profile_concentration`. |
| `Papers/arxiv_2610_10860/CheckerboardMarkAlphabet.lean` | Refresh/block-parity mark alphabet `RRSymbol`, single-step mark distribution `rrSymbolMeasure`, ancillary variables `rrAncMeasure`, and deterministic trajectory reconstruction map `reconKernel`. |
| `Papers/arxiv_2610_10860/CheckerboardVaryingCoupling.lean` | Trajectory reconstruction identity `reconKernel_comp_pi_eq_trajectoryLaw` coupling `m - 1` i.i.d. marks to `trajectoryLaw` of `rareRefreshMatrix`. |
| `Papers/arxiv_2610_10860/CheckerboardVaryingExperiment.lean` | Prior pushforward, Poissonized vs. fixed-length mark kernels, `< 1/40` fixed-mark TV bound `rrFixedMark_half_tvDist_lt`, conditioning TV bound, and $R$-scale Le Cam lower bound `rrSupport_R_lower_bound`. |
| `Papers/arxiv_2610_10860/CheckerboardVarying.lean` | Hard class `rrHardClass`, `rrHardClass_properties`, varying-coefficient support bound `thm_rr_support_component`, combined converse `cor_rr_matched_maximum`, log refinement `rem_rr_combined_confidence_log_refinement`, and `checkerboard_nonvacuous`. |
| `Papers/arxiv_2610_10860.lean` | Root umbrella importing all 18 modules. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 3 (`beta`, `t_mix^sharp`, `I_P`, `J_env`, `P_P^(m)`) | `betaMixingCoeff`, `averageMixingTime`, `toleranceBand`, `lagEffectiveSupport`, `effectiveSupportEnvelope`, `trajectoryLaw`, `estimatorFailureProb` |
| Theorem `thm:register-lower` | `thm_register_lower`, `thm_register_lower_at_K0` |
| Assumption `asm:1` | `Assumption1` |
| Assumption `asm:2` | `Assumption2`, `assumption2_witness` |
| Hard class `eq:rr-hard-class` & scales `eq:rr-theorem-target-scale`, `eq:rr-theorem-J-scale` | `rrHardClass`, `rrHardClass_properties` |
| Theorem `thm:rr-confidence-component` | `thm_rr_confidence_component` |
| Theorem `thm:rr-support-component` | `thm_rr_support_component`, `thm_rr_support_component_pointwise` |
| Corollary `cor:rr-matched-maximum` | `cor_rr_matched_maximum`, `cor_rr_matched_maximum_pointwise` |
| Remark `rem:confidence-log-refinement` | `rem_dr_confidence_log_refinement`, `rem_rr_confidence_log_refinement`, `rem_rr_combined_confidence_log_refinement` |
| Lemma `lem:delayed-register-kernel` | `lem_delayed_register_kernel` |
| Lemma `lem:dr-pre-flush-block-formulas` | `lem_dr_pre_flush_block_formulas` |
| Proposition `prop:finite-binomial-inverse` | `prop_finite_binomial_inverse` |
| Lemma `lem:delayed-register-mixing-scales` | `lem_delayed_register_mixing_scales` |
| Lemma `lem:checkerboard-kernel` | `lem_checkerboard_kernel` |
| Lemma `lem:common-average-mixing-coefficient` | `lem_common_average_mixing_coefficient` |
| Lemma `lem:checkerboard-mixing-scales` | `lem_checkerboard_mixing_scales` |
| Lemma `lem:rr-confidence-calibration` | `lem_rr_confidence_calibration` |
| Lemma `lem:loc-hidden-coefficient-support` | `lem_loc_hidden_coefficient_support` |
| Lemma `lem:coefficient-validity-check` | `lem_coefficient_validity_check` |
| Lemma `lem:loc-profile-concentration` | `lem_loc_profile_concentration` |
| Lemma `lem:confidence-log-refinement` | `lem_confidence_log_refinement` |
| Lemma `lem:h-equivalence` | `lem_h_equivalence` |
| Lemma `lem:binomial-equivalent-derivative` | `lem_binomial_equivalent_derivative` |
| Lemma `lem:binomial-atom` | `lem_binomial_atom` |
| Lemma `lem:rr-confidence-lag-bounds` | `lem_rr_confidence_lag_bounds` |
| Lemma `lem:rr-localised-lag-bounds` | `lem_rr_localised_lag_bounds` |
| Appendix `app:rr-constants` | `bernsteinAbsConst`, `cAcc`, `cSize`, `cInf` |

## Upstream Carriers Used

This formalization builds directly on canonical shared carriers and theorems from `Mathlib`,
`TauCeti`, and `PaperLib`:
- Finite Markov chains, stochastic/primitive matrices, mixing times, and Dobrushin contraction:
  `PaperLib.Probability.MarkovChain.FiniteMixing`,
  `PaperLib.Probability.MarkovChain.MixingMcDiarmid`,
  `TauCeti.Probability.Kernel.Matrix.Basic`, `TauCeti.Probability.Process.MarkovChain`.
- Total variation and kernel data processing:
  `TauCeti.MeasureTheory.Measure.TotalVariation.Basic`,
  `TauCeti.MeasureTheory.Measure.TotalVariation.Countable`,
  `PaperLib.Probability.Coupling.DoeblinMinorization`.
- Kullback–Leibler divergence and Bretagnolle–Huber inequality:
  `Mathlib.InformationTheory.KullbackLeibler.Basic`,
  `Mathlib.InformationTheory.KullbackLeibler.DataProcessing`,
  `TauCeti.InformationTheory.KullbackLeibler.Basic`,
  `PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`.
- Polynomial approximation and Bernstein constant for $|x|$:
  `PaperLib.NumericalAnalysis.Approximation.AbsApprox`,
  `PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation`,
  `PaperLib.NumericalAnalysis.Approximation.Equioscillation.Remez`.
- Concentration, Poisson distributions, and Stirling bounds:
  `PaperLib.Probability.Concentration.Cantelli`,
  `PaperLib.Probability.Concentration.Bennett`,
  `Mathlib.Probability.Moments.SubGaussian`,
  `Mathlib.Probability.Distributions.Poisson.Basic`,
  `TauCeti.Probability.Distributions.Poisson.Basic`,
  `PaperLib.Analysis.SpecialFunctions.StirlingBinet`.
