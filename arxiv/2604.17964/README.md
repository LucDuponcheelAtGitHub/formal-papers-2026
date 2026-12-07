# Mismatch Capacity under Stochastic Decoding (`arXiv:2604.17964v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francesc Molina** and **Albert Guillén i Fàbregas**, *Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`, compiled source `TIT_vsub.tex`, 797 lines).

All definitions, finite-blocklength error-probability bounds, general information-spectrum mismatch capacity formulas, observations, special cases, discrete-memoryless channel (DMC) product-metric theorems (showing unconditionally that the Csiszár–Narayan conjecture holds with equality for mismatched stochastic likelihood decoders), and counterexamples together with sharp repairs for source-statement discrepancies are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorems or conjecture axioms. All declarations live inside `namespace Papers.arxiv_2604_17964`.

## Source & Attribution

- **Title**: *Mismatch Capacity under Stochastic Decoding*
- **Author(s)**: Francesc Molina, Albert Guillen i Fabregas
- **Copyright**: Copyright © 2026 Francesc Molina, Albert Guillen i Fabregas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17964 (`arXiv:2604.17964v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All 17 leaf modules below live under `Papers/arxiv_2604_17964/` (`globs = ["Papers.arxiv_2604_17964.+"]`):

- [`Defs.lean`](Papers/arxiv_2604_17964/Defs.lean): Message-indexed codebooks (`StochasticCode`, `codebookPMF_apply_of_injective`), code rates, stochastic likelihood decoders, matched and product metrics, channel/metric/input sequences, decoder error probabilities, and `EReal`-valued matched and mismatched information densities.
- [`ProbabilityLimits.lean`](Papers/arxiv_2604_17964/ProbabilityLimits.lean): `PMF` tail probabilities, Markov bound, information-spectrum limits (`pliminf`, literal `plimsup`, Han's `plimsupHan`, `epsPliminf`), spectral matched/mismatched rates, operational capacities (`isStochAchievableRate_iff_injective`), strong converse predicate, and `PMF`-sequence uniform integrability.
- [`ProbabilityBounds.lean`](Papers/arxiv_2604_17964/ProbabilityBounds.lean): Spectral inequality Lemma 1 (Appendix A), tilted mismatched densities, RCU bound (Eq. (25)), ensemble-averaged error (`ensembleStochErrorProb`), Feinstein achievability (Eq. (27), Theorem 1, `exists_code_pe_achiev_ensemble`), Verdú–Han mismatched converse (Theorem 2), and deterministic matched bounds (Section 3, Observation 1).
- [`UniformIntegrability.lean`](Papers/arxiv_2604_17964/UniformIntegrability.lean): Second-moment uniform integrability criterion, bridge to `MeasureTheory.UniformIntegrable` on `Measure.infinitePi`, scaling invariance, and Lemma 2 (Appendix B) via a normalized output-marginal bound.
- [`CapacityAndExpectation.lean`](Papers/arxiv_2604_17964/CapacityAndExpectation.lean): Theorem 3 (general mismatch capacity formula, Eqs. (38)–(39)), Section 3 Observations 1–5 (matched capacity equality, `s = 1` tilting invariance, strong converse via `plimsupHan`, `ε`-mismatch capacity, generalized decoding `f(q)`), Proposition 1, and the repaired Corollary 1 (Eq. (68)).
- [`SpecialCases.lean`](Papers/arxiv_2604_17964/SpecialCases.lean): Section 4.A (pairwise tie probability and comparison with maximum-metric capacity, including monotone compositions `f(q)`) and Section 4.B (power-tilted metrics `q^α`, `α = 0`, monotonicity for `1 ≤ α`, and the `(n, ∞)` monotone limit `tendsto_mismatchCapacity_rpowMetric_atTop`).
- [`DMCRates.lean`](Papers/arxiv_2604_17964/DMCRates.lean): Multi-letter DMC GMI, LM, and expected mismatched rates (Eqs. (87)–(88)), Fekete superadditivity and convergence of `supExpectedMismatchRate`, KL-divergence rewriting, BSC `(p, p')` calculation, and matched/erasures-only formulas.
- [`DMCProductCodes.lean`](Papers/arxiv_2604_17964/DMCProductCodes.lean): Block-padding equivalences, Hoeffding/Chebyshev concentration for product PMFs, and product-space i.i.d. achievability (`gmiRate_le_mismatchCapacity`, `gmiCapacity_le_mismatchCapacity`, `IsBlockIIDAchievableRate`, `isStochAchievableRate_of_iid_o_n`).
- [`DMCCCAchievability.lean`](Papers/arxiv_2604_17964/DMCCCAchievability.lean): Empirical types, uniform type-class PMFs via Sanov bounds, Hoeffding concentration on constant-composition codebooks, and fixed-`k` LM achievability (`lmRate_le_mismatchCapacity`, `lmCapacity_le_mismatchCapacity`).
- [`DMCTypeQuantization.lean`](Papers/arxiv_2604_17964/DMCTypeQuantization.lean): Round-down empirical type quantization with pointwise dominance, metric envelopes, and `L¹`-style integrand truncation estimates.
- [`DMCQuantizationLoss.lean`](Papers/arxiv_2604_17964/DMCQuantizationLoss.lean): Quantitative continuity of `lmRate` under dominated empirical-type quantization and subexponential type-count bounds.
- [`DMCCCScaling.lean`](Papers/arxiv_2604_17964/DMCCCScaling.lean): Constant-composition achievability (`HasBlockComposition`, `IsBlockCCAchievableRate`) under diverging blocklengths `k_n = o(log n)` (`isStochAchievableRate_of_cc_o_log_n`).
- [`DMCCapacity.lean`](Papers/arxiv_2604_17964/DMCCapacity.lean): Main DMC characterization Theorem 4 (Eqs. (90)–(92)) and Section 4.C Observations 1–6.
- [`ErrataSpectrum.lean`](Papers/arxiv_2604_17964/ErrataSpectrum.lean): Counterexamples under standard Lean axioms for literal `\liminf` in Definition 4 (Eq. (7)) (`plimsup_lit_strong_converse_false`) and unrestricted achievability in Theorem 3 at `q ≡ 0` (`thCM_achievability_zero_metric_false`).
- [`ErrataExpectationNoUI.lean`](Papers/arxiv_2604_17964/ErrataExpectationNoUI.lean): Counterexample under standard Lean axioms showing Proposition 1 / Corollary 1 fail without uniform integrability even for `0 < q ≤ 1` (`corExp_without_ui_false`).
- [`ErrataExpectationMonotonicity.lean`](Papers/arxiv_2604_17964/ErrataExpectationMonotonicity.lean): Counterexample under standard Lean axioms showing the blockwise supremum in the proof of Corollary 1 (`TIT_vsub.tex`, line 555) is neither monotone nor convergent in general, even when uniform integrability holds for every input sequence (`corExp_sup_seq_not_monotone_and_not_convergent`).
- [`ErrataObs5Gap.lean`](Papers/arxiv_2604_17964/ErrataObs5Gap.lean): Counterexample under standard Lean axioms showing Section 4.C Observation 5 fails under an unrestricted infimum over all `k`-letter input distributions (`obs5_mismatch_gap_inf_all_false`).

## Source-to-Lean Correspondence

Section 5 (Conclusion) of `TIT_vsub.tex` is a prose summary of the results proved in Sections 2–4. Every formalizable compiled item in Sections 2–4 and Appendices A–B maps to declarations in `Papers.arxiv_2604_17964`:

| Source item / section (`TIT_vsub.tex` lines) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition 1 (188–190) | `StochasticCode`, `codeRate`, `codebookPMF`, `codebookPMF_apply_of_injective`, `isStochAchievableRate_iff_injective` | `Defs.lean`, `ProbabilityLimits.lean`; explicit `0 < M` guard |
| Definition 2, Eq. (2) (193–199) | `StochasticMetric`, `stochDecoderDenom`, `stochDecoderProb` | `Defs.lean`; `0 / 0 = 0` erasure convention |
| Definition 3 (202–221) | `InputDistSeq`, `ChannelSeq`, `MetricSeq`, `matchedMetric`, `prodMetric` | `Defs.lean` |
| Definition 4, Eqs. (6)–(7) (222–237) | `pliminf`, `plimsup`, `plimsupHan` | `ProbabilityLimits.lean`; literal `\liminf` vs. Han's `\limsup` |
| Definitions 5–6 (240–246) | `IsDetAchievableRate`, `channelCapacity`, `IsStochAchievableRate`, `mismatchCapacity` | `ProbabilityLimits.lean` |
| Eqs. (11)–(14) (248–273) | `matchedInfoDensity`, `mismatchedInfoDensity`, `spectralInfInfoRate`, `spectralSupInfoRate`, `spectralInfMismatchRate`, `spectralSupMismatchRate`, `spectralSupMismatchRateHan` | `Defs.lean`, `ProbabilityLimits.lean` |
| Lemma 1, Appendix A (276–285, 724–748) | `spectralInfMismatchRate_le_spectralInfInfoRate`, `spectralSupMismatchRate_le_spectralSupInfoRate`, `spectralSupMismatchRateHan_le_spectralSupInfoRateHan` | `ProbabilityBounds.lean` |
| Eqs. (21)–(23) (320–327) | `stochCorrectProb`, `stochErrorProb`, `detErrorProb`, `detErrorProb_eq_avgBlockError` | `Defs.lean` |
| Theorem 1, Eqs. (25), (27) (330–351) | `ensembleStochErrorProb`, `exists_code_rcu_s`, `exists_code_feinstein_s`, `exists_code_feinstein_s_seq`, `exists_code_pe_achiev`, `exists_code_pe_achiev_ensemble` | `ProbabilityBounds.lean`; `q ≠ 0` on joint support in Eq. (25) |
| Theorem 2 (354–394) | `pe_converse_oneShot`, `pe_converse`, `pe_converse_of_eq` | `ProbabilityBounds.lean`; holds for all `ξ : ℝ` |
| Theorem 3, Eqs. (38)–(39) (397–459) | `mismatchCapacity_eq_iSup_spectralInf`, `thCM_achievability_iff`, `thCM_converse`, `mismatchCapacity_converse_of_gt` | `CapacityAndExpectation.lean`; see [Formalization Notes](#formalization-notes) for `q ≡ 0` |
| Sec. 3 Obs. 1 (463–474) | `exists_det_code_feinstein`, `det_pe_converse`, `channelCapacity_eq_iSup_spectralInfInfo`, `mismatchCapacity_matched`, `mismatchCapacity_le_matched`, `mismatchCapacity_le_channelCapacity` | `ProbabilityBounds.lean`, `CapacityAndExpectation.lean` |
| Sec. 3 Obs. 2 (476–478) | `tiltedSpectralInf_le_mismatchCapacity`, `iSup_tiltedSpectralInf_eq_mismatchCapacity` | `CapacityAndExpectation.lean` |
| Sec. 3 Obs. 3 (480–484) | `HasStrongConverse`, `hasStrongConverse_iff` | `ProbabilityLimits.lean`, `CapacityAndExpectation.lean`; repaired via `plimsupHan` |
| Sec. 3 Obs. 4 (486–494) | `epsPliminf`, `epsSpectralInfMismatchRate`, `IsEpsStochAchievableRate`, `epsMismatchCapacity`, `epsMismatchCapacity_eq_iSup` | `ProbabilityLimits.lean`, `CapacityAndExpectation.lean` |
| Sec. 3 Obs. 5 (496–504) | `compMetric`, `exists_code_pe_achiev_comp`, `pe_converse_comp`, `mismatchCapacity_comp` | `CapacityAndExpectation.lean` |
| Proposition 1 (509–542) | `ui_bddAbove_abs_mean`, `propExp`, `propExp_of_finite` | `CapacityAndExpectation.lean` |
| Corollary 1, Eq. (68) (545–556) | `corExp_repaired_liminf`, `corExp_repaired_liminf_of_finite` | `CapacityAndExpectation.lean`; repaired with UI + `liminf` |
| Sec. 4.A (Eqs. (69)–(75), 561–597) | `pairwiseTieProb`, `normMaxMetricDensity`, `maxMetricRate`, `maxMetricCapacity`, `pairwiseTieProb_le_div_of_monotone`, `mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb`, `spectralInfMismatchRate_comp_le_maxMetricRate`, `mismatchCapacity_le_maxMetricCapacity`, `mismatchCapacity_comp_le_maxMetricCapacity` | `SpecialCases.lean` |
| Sec. 4.B (Eqs. (79), (82), 599–618) | `rpowMetric`, `normTiltedMismatchDensity_rpow`, `mismatchCapacity_rpowMetric_zero`, `mismatchCapacity_rpowMetric_eq`, `iSup_tiltedSpectralInf_rpowMetric_eq`, `mismatchCapacity_rpow_le_of_le`, `mismatchCapacity_le_mismatchCapacity_rpow`, `iSup_mismatchCapacity_rpowMetric_le_maxMetricCapacity`, `tendsto_mismatchCapacity_rpowMetric_atTop` | `SpecialCases.lean` |
| Lemma 2, Appendix B (630–639, 751–794) | `isPMFSeqUniformIntegrable_of_secondMoment_bdd`, `uniformIntegrable_infinitePi_of_secondMoment_bdd`, `secondMoment_normMismatchDensity_le`, `lemma_UI_uniform`, `lemma_UI`, `lemma_UI_of_finite`, `lemma_UI_uniformIntegrable` | `UniformIntegrability.lean` |
| Eqs. (87)–(88) (645–649) | `gmiRate`, `lmRate`, `gmiRateSup`, `lmRateSup`, `gmiCapacity`, `lmCapacity`, `expectedMismatchRate`, `supExpectedMismatchRate` | `DMCRates.lean` |
| Theorem 4, Eqs. (90)–(92) (650–669) | `mismatchCapacity_dmc_eq`, `toReal_mismatchCapacity_dmc_eq`, `tendsto_gmiCapacity_dmc`, `tendsto_lmCapacity_dmc`, `tendsto_supExpectedMismatchRate_dmc`, `thCM_DMCadd`, `gmiCapacity_le_mismatchCapacity`, `lmCapacity_le_mismatchCapacity` | `DMCProductCodes.lean`, `DMCCCAchievability.lean`, `DMCCapacity.lean` |
| Sec. 4.C Obs. 1 (673) | `IsBlockIIDAchievableRate`, `HasBlockComposition`, `IsBlockCCAchievableRate`, `exists_blockPMF_tendsto_mismatchCapacity`, `exists_iid_o_n_achievable`, `exists_cc_o_log_n_achievable` | `DMCProductCodes.lean`, `DMCCCScaling.lean`, `DMCCapacity.lean` |
| Sec. 4.C Obs. 2 (675) | `tendsto_lmCapacity_sub_supExpectedMismatchRate_zero`, `tendsto_gmiCapacity_sub_supExpectedMismatchRate_zero` | `DMCCapacity.lean` |
| Sec. 4.C Obs. 3 (677) | `gmiRate_bsc_uniform`, `mismatchCapacity_bsc_eq_channelCapacity`, `mismatchCapacity_bsc_half` | `DMCRates.lean`, `DMCCapacity.lean` |
| Sec. 4.C Obs. 4 (679–683) | `lmRateSup_le_inv_mul_log_ncard_support`, `limsup_lmRateSup_nonpos_of_subexp_support`, `eventually_exp_support_of_achieving_pos_capacity` | `DMCRates.lean`, `DMCCapacity.lean` |
| Sec. 4.C Obs. 5 (685–702) | `mismatchGap`, `zero_le_mismatchGap`, `mismatchCapacity_dmc_eq_lim_sub_klDiv`, `mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet`, `mismatchGap_le_liminf_optimalInputSet` | `DMCRates.lean`, `DMCCapacity.lean`; repaired on `optimalInputSet` |
| Sec. 4.C Obs. 6 (704–714) | `mismatchCapacity_matchedMetric_dmc`, `mismatchCapacity_erasureOnlyMetric_dmc` | `DMCCapacity.lean` |

## Canonical Shared Foundations

This formalization builds directly on canonical information-theoretic and probabilistic infrastructure in `Mathlib`, `TauCeti`, and `PaperLib`:

- **Channels and capacity (`PaperLib.InformationTheory.ChannelCapacity.{Defs,Mismatched}`)**: `DiscreteChannel`, `channelJointPMF`, `channelOutputPMF`, `dmcExtend`, `channelMutualInfo`, `infoCapacity`, `optimalInputSet`, `ChannelBlockCode`, `avgBlockError`, `binarySymmetricChannel`, `infoCapacity_binarySymmetricChannel`, and `Real.qaryEntropyBase` (via `CoveringRate`).
- **Kullback–Leibler divergence and finite PMFs (`TauCeti.InformationTheory.KullbackLeibler.Finite`, `TauCeti.Probability.ProbabilityMassFunction.Finite`)**: `klDiv`, `klDiv_self`, and finite-alphabet PMF summation helpers.
- **Method of types and concentration**: Sanov / type-class bounds (`PaperLib.Probability.LargeDeviations.Sanov`) and Hoeffding's inequality (`PaperLib.Probability.Concentration.Hoeffding`).
- **Subadditive limits**: Fekete's lemma (`PaperLib.Analysis.Subadditive.PositiveFekete`).
- **Measure-theoretic uniform integrability**: `MeasureTheory.UniformIntegrable` on `Measure.infinitePi` (`Mathlib.MeasureTheory.Function.UniformIntegrable`, `Mathlib.Probability.ProductMeasure`).

## Formalization Notes

Four compiled source statements require explicit qualifications or repairs; each discrepancy is verified by an explicit counterexample theorem under standard Lean axioms and paired with its repaired theorem below:

1. Definition 4 (Eq. (7), `TIT_vsub.tex:234`) & Section 3 Observation 3 (`480–483`): `plimsup_lit_strong_converse_false`, repaired via `plimsupHan` in `hasStrongConverse_iff`.
2. Theorem 3 achievability (Eq. (39), `404–409`): `thCM_achievability_zero_metric_false`, repaired via `thCM_achievability_iff`.
3. Corollary 1 (Eq. (68), `545–556`): omitted uniform integrability (`corExp_without_ui_false`) and non-monotonicity / non-convergence in the proof (`corExp_sup_seq_not_monotone_and_not_convergent`), repaired via `corExp_repaired_liminf` and `corExp_repaired_liminf_of_finite`.
4. Section 4.C Observation 5 (`695–702`): unrestricted `inf_{P_{X^k}} D` bound (`obs5_mismatch_gap_inf_all_false`), repaired on `optimalInputSet` via `mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet` and `mismatchGap_le_liminf_optimalInputSet`.

In addition, the formalization incorporates the following routine domain guards and proof adaptations:
- Code sizes carry `0 < M` so `M⁻¹` and `(1/n) log M` are well-defined (`Defs.lean`), and `stochDecoderProb` assigns `0` when `stochDecoderDenom = 0` (`0 / 0 = 0` erasure convention in `ℝ≥0∞`).
- `StochasticCode` (`Defs.lean`) models a message-indexed codebook `Fin M → (Fin n → X)` without requiring distinct codewords (`Function.Injective encoder`), matching random-coding ensembles where codewords are drawn i.i.d.; `codebookPMF_apply_of_injective` shows that `codebookPMF` reduces literally to `(1/M) * 1{x ∈ C}` whenever `Function.Injective enc`, and `isStochAchievableRate_iff_injective` (`ProbabilityLimits.lean`) proves unconditionally that restricting to injective (distinct-codeword) codebooks leaves `IsStochAchievableRate` and `mismatchCapacity` unchanged.
- In Eq. (25) (`ProbabilityBounds.lean`), `exists_code_rcu_s` explicitly requires `q(x, y) ≠ 0` on the joint support `P(x) W(y | x) ≠ 0`, while the Feinstein bounds (`exists_code_feinstein_s`, `exists_code_pe_achiev`, `exists_code_pe_achiev_ensemble`) hold unconditionally.
- In Theorem 2 (`ProbabilityBounds.lean`), `pe_converse_oneShot` holds for all `ξ : ℝ` (the proof prose on line 368 mentions `\xi > 0` before setting `\xi = R_n - \gamma`).
- In Appendix B (`TIT_vsub.tex`, line 788), the lower bound `\mathbb{E}[q^n(\bar{X}^n, y^n)] \ge q_\star^n / |\mathcal{X}|^n` need not hold for arbitrary input distributions `P_{X^n}`. `UniformIntegrability.lean` proves `lemma_UI` without that step by normalizing `q' = q / q_{\max}` and bounding `\mathbb{E}[q'^n(\bar{X}^n, y^n)] \ge q_\star^n P_{Y^n}(y^n)` on `W^n`-supported outputs, reducing the second-moment bound to `\sum_{y^n} P_{Y^n}(y^n) (\log P_{Y^n}(y^n))^2`.
- In Section 4.B (`TIT_vsub.tex`, lines 599–618), the prose on line 601 announces three special cases while listing two (`0 < \alpha < \infty` and `1 \le \alpha < \infty`). `SpecialCases.lean` formalizes `α = 0` (`mismatchCapacity_rpowMetric_zero`), `0 < α < ∞` (`mismatchCapacity_rpowMetric_eq`), monotonicity on `[1, ∞)` (`mismatchCapacity_rpow_le_of_le`), and the `(n, ∞)` monotone limit as `α → ∞` (`iSup_mismatchCapacity_rpowMetric_le_maxMetricCapacity`, `tendsto_mismatchCapacity_rpowMetric_atTop`).
- In Section 4.C Observation 1 (`TIT_vsub.tex`, line 673), `IsBlockIIDAchievableRate` (`DMCProductCodes.lean`) and `IsBlockCCAchievableRate` (`DMCCCScaling.lean`, using `HasBlockComposition`) explicitly encode the `k_n`-block i.i.d. (`padBlockPMF`) and quantized constant-composition (`ν n → Q n` in `L¹`, `uniformOnFinset (T n)`) ensemble distributions, ensemble-average error convergence, and codeword support membership in the theorem statements themselves (`isStochAchievableRate_of_iid_o_n`, `isStochAchievableRate_of_cc_o_log_n*`, `exists_iid_o_n_achievable`, `exists_cc_o_log_n_achievable`).
- In Section 4.C Observation 3 (`DMCCapacity.lean`), `mismatchCapacity_bsc_eq_channelCapacity` specifies the strict open regime `0 < p' ≤ p < 1/2` so the tilted exponent `s = \log((1 - p)/p) / \log((1 - p')/p')` lies in `(0, 1]`, and `mismatchCapacity_bsc_half` handles the zero-capacity boundary `p = 1/2`.

### Source-Statement Discrepancies and Repairs (`arXiv:2604.17964v1`)

The notes below record discrepancies encountered while formalizing **Francesc Molina** and **Albert Guillén i Fàbregas**, *Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`, compiled source `TIT_vsub.tex`), together with Lean 4 counterexample theorems verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and the corresponding sharp repaired theorems proved in `Papers.arxiv_2604_17964`.

---

### 1. `\liminf` vs. `\limsup` in `\mathrm{p}\limsup` and Strong Converse (`TIT_vsub.tex:234, 480–483`)

- **Compiled source statement**: Definition 4 (Eq. (7), `TIT_vsub.tex:234`) writes
  $$\mathrm{p}\limsup_{n\to\infty} X_n \triangleq \inf\Bigl\{\alpha \in \mathbb{R} : \liminf_{n\to\infty} \mathbb{P}[X_n \ge \alpha] = 0\Bigr\},$$
  using `\liminf` rather than `\limsup`. Section 3 Observation 3 (`TIT_vsub.tex:480–483`) states that a channel-metric pair `(W, q)` satisfies the strong converse property (`P_e(\mathcal{C}_n) \to 1` whenever `\liminf_{n\to\infty} R_n > \widetilde{C}_q(W)`) if and only if `\sup_P \underline{I}_q(X; Y) = \sup_P \overline{I}_q(X; Y)`.
- **Discrepancy**: With `\liminf_{n\to\infty} \mathbb{P}[X_n \ge \alpha] = 0` literally as written (`plimsup`), equality `\sup_P \underline{I}_q = \sup_P \overline{I}_q` does not imply the strong converse. On a binary channel that is noiseless (`W_n(y^n | x^n) = \mathbf{1}\{y^n = x^n\}`) at odd blocklengths and completely noisy uniform at even blocklengths, with matched metric `q_n = W_n`, every input distribution sequence satisfies `\liminf_{n\to\infty} \mathbb{P}[(1/n)\imath_{q^n} \ge \alpha] = 0` along the even subsequence for every `\alpha > 0`. Hence `\sup_P \underline{I}_q = \sup_P \overline{I}_q = 0` and `\widetilde{C}_q(W) = 0`, yet codes of rate `\log 2 > 0` achieve zero error probability at all odd blocklengths.
- **Counterexample theorem (`ErrataSpectrum.lean`)**: `Papers.arxiv_2604_17964.plimsup_lit_strong_converse_false`.
- **Sharp repair (`ProbabilityLimits.lean`, `CapacityAndExpectation.lean`)**: Replacing `\liminf` with Han's standard `\limsup_{n\to\infty} \mathbb{P}[X_n \ge \alpha] = 0` (`plimsupHan` / `spectralSupMismatchRateHan`) restores the strong converse equivalence in `Papers.arxiv_2604_17964.hasStrongConverse_iff`.

---

### 2. Theorem 3 Achievability Clause When `q \equiv 0` (`TIT_vsub.tex:404–409`)

- **Compiled source statement**: Theorem 3 (Eq. (39), `TIT_vsub.tex:404–409`) states unconditionally that there exists a code sequence `\{\mathcal{C}_n\}_{n\ge1}` with `|\mathcal{C}_n| = M_n`, `\liminf_{n\to\infty} (1/n) \log M_n \le \sup_P \underline{I}_q(X; Y)`, and `\limsup_{n\to\infty} P_e(\mathcal{C}_n) = 0`.
- **Discrepancy**: For non-negative metrics (`TIT_vsub.tex:216`), `\underline{I}_q(X; Y)` is not guaranteed to be non-negative (as noted at `TIT_vsub.tex:286`). When `q \equiv 0` (`q^n(x^n, y^n) = 0` everywhere), `mismatchedInfoDensity` is `-\infty` (`\bot`), so `spectralInfMismatchRate = \bot` for every `P` and `\sup_P \underline{I}_q(X; Y) = \bot`. Every code sequence with `M_n \ge 1` has `(1/n) \log M_n \ge 0`, so `\liminf_{n\to\infty} (1/n) \log M_n \le \bot` cannot hold, and under the decoder convention (`0 / 0 = 0`) every code has error probability `1` at every blocklength (`mismatchCapacity = \bot`).
- **Counterexample theorems (`ErrataSpectrum.lean`)**: `Papers.arxiv_2604_17964.thCM_achievability_zero_metric_false`, supported by `stochErrorProb_zero_metric`, `spectralInfMismatchRate_zero_metric`, and `mismatchCapacity_zero_metric`.
- **Sharp repair (`CapacityAndExpectation.lean`)**: `Papers.arxiv_2604_17964.thCM_achievability_iff` establishes that `(0 : EReal) ≤ ⨆ P, spectralInfMismatchRate W q P` is both necessary and sufficient for the existence of a code sequence achieving `⨆ P, spectralInfMismatchRate W q P ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop` with vanishing error probability, while `Papers.arxiv_2604_17964.mismatchCapacity_eq_iSup_spectralInf` holds unconditionally in `EReal` (with both sides equal to `\bot` when no non-negative rate is achievable).

---

### 3. Corollary 1: Omitted Uniform Integrability and Non-Monotonicity (`TIT_vsub.tex:545–556`)

- **Compiled source statement**: Corollary 1 (Eq. (68), `TIT_vsub.tex:545–556`) applies Proposition 1 to claim unconditionally that
  $$\widetilde{C}_{\boldsymbol{q}}(\boldsymbol{W}) \le \sup_{\boldsymbol{P}_{\boldsymbol{X}}} \liminf_{n\to\infty} \frac{1}{n}\mathbb{E}[\imath_{q^n}(X^n, Y^n)] \le \lim_{n\to\infty} \sup_{P_{X^n}} \frac{1}{n}\mathbb{E}\!\left[\log\frac{q^n(X^n, Y^n)}{\mathbb{E}[q^n(\bar{X}^n, Y^n)\mid Y^n]}\right]\!,$$
  and the proof (`TIT_vsub.tex:555`) states that `\sup_{P_{X^n}} (1/n) \mathbb{E}[\imath_{q^n}(X^n, Y^n)]` is non-decreasing in `n` and convergent.
- **Discrepancy (a) — Omitted uniform integrability**: Corollary 1 omits the uniform integrability hypothesis on `\{(1/n) \imath_{q^n}(X^n, Y^n)\}_{n \ge 1}` required in Proposition 1. Without uniform integrability, even when `0 < q^n(x^n, y^n) \le 1` everywhere, a general (non-product) binary channel-metric sequence can concentrate rare large negative information densities on a shrinking probability `2^{-n}` event (pulling `\mathbb{E}[\cdot]` downward relative to `\mathrm{p}\liminf`) so that `\widetilde{C}_{\boldsymbol{q}}(\boldsymbol{W}) \ge \log 2` while `\liminf_{n\to\infty} (1/n) \mathbb{E}[\imath_{q^n}(X^n, Y^n)] \le (\log 2) / 2` for every input distribution sequence `P`.
- **Counterexample theorem (a) (`ErrataExpectationNoUI.lean`)**: `Papers.arxiv_2604_17964.corExp_without_ui_false`.
- **Discrepancy (b) — Non-monotonicity and non-convergence**: Even when `0 < q^n \le 1` everywhere and uniform integrability (`IsNormMismatchUI`) holds for every input distribution sequence `P`, the sequence `n \mapsto \sup_{P_{X^n}} (1/n)\mathbb{E}[\imath_{q^n}(X^n, Y^n)]` need neither be non-decreasing nor converge for general channel-metric sequences. An alternating binary channel-metric sequence (uniform channel at odd `n`, noiseless matched channel at even `n`) satisfies `IsNormMismatchUI` for every `P`, yet its blockwise expectation supremum equals `0` at odd `n` and at least `(\log 2)/2` at even `n \ge 2`.
- **Counterexample theorem (b) (`ErrataExpectationMonotonicity.lean`)**: `Papers.arxiv_2604_17964.corExp_sup_seq_not_monotone_and_not_convergent`.
- **Sharp repairs (`CapacityAndExpectation.lean`, `DMCRates.lean`)**: `Papers.arxiv_2604_17964.corExp_repaired_liminf` and `Papers.arxiv_2604_17964.corExp_repaired_liminf_of_finite` prove the sharp upper bound with explicit uniform integrability hypotheses (`IsNormMismatchUI`) and `Filter.liminf` in `n`. In the specialized setting of discrete-memoryless channels with product metrics (Theorem 4), uniform integrability holds by `lemma_UI` and Fekete's lemma yields convergence of `supExpectedMismatchRate` (`tendsto_supExpectedMismatchRate`).

---

### 4. Section 4.C Observation 5: Unrestricted Infimum in the Mismatch Capacity Gap Bound (`TIT_vsub.tex:695–702`)

- **Compiled source statement**: Section 4.C Observation 5 (`TIT_vsub.tex:695–702`) bounds the mismatch capacity gap `\eta \triangleq C(W) - \widetilde{C}_q(W)` by
  $$0 \le \eta \le \lim_{k\to\infty} \inf_{P_{X^k}} \frac{1}{k} D(P_{X^k} W^k \| \widetilde{P}_{X^k Y^k}) \qquad \text{and} \qquad 0 \le \eta \le \inf_{P_{X^k}} \frac{1}{k} D(P_{X^k} W^k \| \widetilde{P}_{X^k Y^k}),$$
  taking the infimum over all `k`-letter input distributions `P_{X^k}`.
- **Discrepancy**: For any deterministic (Dirac) input distribution `P_{X^k} = \delta_{x^k}`, the metric-induced joint distribution `\widetilde{P}_{X^k Y^k}` coincides identically with `P_{X^k} W^k`, so `D(P_{X^k} W^k \| \widetilde{P}_{X^k Y^k}) = 0`. Consequently, the infimum over all `P_{X^k}` equals `0` for every `k \ge 1` (and in the limit `k \to \infty`), even when `\eta > 0`. For the noiseless binary channel `W(y | x) = \mathbf{1}\{y = x\}` with constant metric `q(x, y) = 1`, `C(W) = \log 2` nats and `\widetilde{C}_q(W) = 0`, giving `\eta = \log 2 > 0`, while the unrestricted infimum vanishes at every `k \ge 1`.
- **Counterexample theorem (`ErrataObs5Gap.lean`)**: `Papers.arxiv_2604_17964.obs5_mismatch_gap_inf_all_false`.
- **Sharp repair (`DMCRates.lean`, `DMCCapacity.lean`)**: Restricting `P_{X^k}` to capacity-achieving input distributions (`P \in \mathrm{optimalInputSet}(\mathrm{dmcExtend}\, k\, W)`), for which `(1/k) I(X^k; Y^k) = C(W)`, validates the gap bounds in `Papers.arxiv_2604_17964.sub_div_klDiv_le_supExpectedMismatchRate`, `Papers.arxiv_2604_17964.mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet`, and `Papers.arxiv_2604_17964.mismatchGap_le_liminf_optimalInputSet`.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2604_17964
lake exe axioms \
  --module Papers.arxiv_2604_17964.DMCCapacity \
  --module Papers.arxiv_2604_17964.SpecialCases \
  --module Papers.arxiv_2604_17964.ErrataSpectrum \
  --module Papers.arxiv_2604_17964.ErrataExpectationNoUI \
  --module Papers.arxiv_2604_17964.ErrataExpectationMonotonicity \
  --module Papers.arxiv_2604_17964.ErrataObs5Gap
```
