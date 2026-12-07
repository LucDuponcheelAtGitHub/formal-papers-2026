# Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund**, *"Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`).

## Source & Attribution

- **Title**: *Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with Privacy*
- **Author(s)**: Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund
- **Copyright**: Copyright © 2026 Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23096 (`arXiv:2606.23096v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems (Theorems 1–10), corollaries (Corollaries 1–4), assumptions (Assumptions 1–2), and mathematical remarks (including Remark 4 on local differential privacy vs. mutual-information privacy, Remark 8 on the multi-armed Fano binary relative-entropy scaling, Section III.C / VI.G weak-vs.-strict quantile comparisons, and Section VI.F privacy-budget asymptotics) in `arXiv:2606.23096v1` are formalized inside `namespace Papers.arxiv_2606_23096` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Theorem Correspondence

| Paper Section / Result (`arXiv:2606.23096v1`) | Module (`Papers/arxiv_2606_23096/`) | Key Lean Declarations (`Papers.arxiv_2606_23096`) |
| :--- | :--- | :--- |
| Section III.B, Definitions 1–4 (ISDM minimax risk, quantile, strict & lower minimax quantiles) | `Defs.lean` | `expectedLoss`, `minimaxRisk`, `lossQuantile`, `strictMinimaxQuantile`, `lowerMinimaxQuantile` |
| Section III.C & Section VI.G (Weak vs. strict quantiles, atom witnesses, weak-tail upper-bound bridge) | `Defs.lean` | `weakLossQuantile`, `weakMinimaxQuantile`, `strictMinimaxQuantile_le_weakMinimaxQuantile`, `strictMinimaxQuantile_le_of_weak_tail_le`, `weak_tail_strict_tail_atom_witness`, `lossQuantile_zero_of_weak_tail_ge_atom_witness` |
| Section IV.A, Theorem 1 (Quantile-to-expectation conversion in ISDM) | `Defs.lean` | `mul_lossQuantile_le_expectedLoss`, `quantile_to_expectation` |
| Section IV.A, Theorem 2 (Lower minimax quantile relation in ISDM) | `Defs.lean` | `lowerMinimaxQuantile_le_strictMinimaxQuantile`, `strictMinimaxQuantile_le_lowerMinimaxQuantile_sub`, `countable_strictMinimaxQuantile_ne_lowerMinimaxQuantile`, `le_lowerMinimaxQuantile_of_lt_iInf_iSup`, `le_strictMinimaxQuantile_of_lt_iInf_iSup`, `lower_minimax_quantile_relation` |
| Section IV.B (Binary $f$-divergences, left monotonicity, event & prior-averaged contractions) | `BinaryFDivergence.lean` | `bernoulliLaw`, `fanoBinaryDiv`, `fDiv_bernoulliLaw_mono_left_of_ge`, `fDiv_bernoulliLaw_measureReal_le_fDiv`, `fDiv_bernoulliLaw_integral_le` |
| Section IV.B, Theorem 3 (High-probability interactive Fano) | `Fano.lean` | `refSuccessProb`, `algSuccessProb`, `IsFanoAdmissibleLevel`, `IsFanoSupAdmissibleLevel`, `fanoOptEpsilon`, `fanoSupOptEpsilon`, `hp_interactive_fano`, `hp_interactive_fano_sup`, `hp_interactive_fano_of_uniform_bound` |
| Section IV.C, Theorem 4 (High-probability interactive Le Cam) | `LeCam.lean` | `tvNorm`, `tvNorm_le_sqrt_one_sub_exp_neg_klDiv`, `lecamLogBound`, `hp_interactive_lecam_tv`, `hp_interactive_lecam_tv_iSup`, `hp_interactive_lecam_kl`, `hp_interactive_lecam` |
| Section V.A (Two-stage & composed MI-private decision classes, Remark 4 LDP-to-MI inclusion) | `MIPrivacy.lean` | `twoStagePrivateMinimaxQuantile`, `IsMIPrivateRule`, `MIPrivateClass`, `privateStrictMinimaxQuantile`, `privateLowerMinimaxQuantile`, `twoStagePrivateMinimaxQuantile_eq_privateStrictMinimaxQuantile`, `IsLocalDPKernel`, `mutualInfo_compProd_le_of_isLocalDPKernel`, `privateStrictMinimaxQuantile_le_ldpStrictMinimaxQuantile` |
| Section V.B, Corollary 1 (Private quantile-to-expectation conversion) | `MIPrivacy.lean` | `private_quantile_to_expectation` |
| Section V.B, Corollary 2 (Private lower minimax quantile relation) | `MIPrivacy.lean` | `private_lower_minimax_quantile_relation`, `privateLowerMinimaxQuantile_le_privateStrictMinimaxQuantile` |
| Section V.B, Corollary 3 (Private high-probability interactive Fano) | `MIPrivacy.lean` | `private_hp_interactive_fano`, `private_hp_interactive_fano_sup`, `privateFanoOptEpsilon`, `privateFanoSupOptEpsilon` |
| Section V.B, Corollary 4 (Private high-probability interactive Le Cam) | `MIPrivacy.lean` | `private_hp_interactive_lecam`, `private_hp_interactive_lecam_tv`, `private_hp_interactive_lecam_kl` |
| Section V.C, Assumption 1 (Noise floor for coordinatewise Gaussian MI privacy) | `GaussianPrivatization.lean` | `scalarGaussianChannel`, `coordGaussianKernel`, `mutualInfo_pi_coordGaussianKernel`, `gaussianNoiseFloor`, `HasGaussianNoiseFloor` |
| Section V.C, Assumption 2 (Two-point hardness under Gaussian privatization) | `GaussianPrivatization.lean` | `HasGaussianTwoPointHardness` |
| Section V.C, Theorem 5 (Gaussian MI-private minimax quantile meta-theorem) | `GaussianPrivatization.lean` | `gaussian_private_minimax_quantile` |
| Section VI.A, Theorem 6 (Classical Gaussian mean estimation) | `GaussianMeanEstimation.lean` | `gaussianSampleLaw`, `MeanEstimator`, `DetMeanEstimator`, `meanEstSqLoss`, `gaussian_mean_estimation_minimax_quantile`, `det_gaussian_mean_estimation_minimax_quantile`, `gaussian_mean_estimation_nonvacuous` |
| Section VI.B, Theorem 7 (Classical two-armed Gaussian bandit and adaptive KL decomposition) | `BanditModel.lean` | `BanditTranscript`, `BanditPolicy`, `banditTranscriptLaw`, `armPullCount`, `klDiv_banditTranscriptLaw`, `gaussianBanditLaw`, `BoundedBanditMeans`, `boundedBanditLoss`, `two_armed_gaussian_bandit_minimax_quantile`, `two_armed_gaussian_bandit_minimax_quantile_of_le`, `two_armed_gaussian_bandit_nonvacuous` |
| Section VI.C, Theorem 8 ($K$-armed Gaussian bandit via interactive Fano) | `KArmedBandit.lean` | `revKLGen`, `fDiv_revKLGen_eq_klDiv_symm`, `ofReal_binaryKLDiv_le_fanoBinaryDiv_revKLGen`, `fanoHardBanditModel`, `uniformHardArmPrior`, `k_armed_gaussian_bandit_minimax_quantile`, `k_armed_gaussian_bandit_minimax_quantile_of_le`, `k_armed_gaussian_bandit_nonvacuous`, `three_armed_gaussian_bandit_witness` |
| Section VI.C, Remark 8 (Binary relative-entropy confidence scaling) | `KArmedBandit.lean` | `mul_binaryKLDiv_inv_nat_eq`, `binaryKLDiv_one_half_one_sub_eq_half_lecamLogBound` |
| Section VI.D, Theorem 9 (Coordinatewise Gaussian MI-private mean estimation) | `GaussianMeanEstimation.lean` | `GMeanEstRule`, `gmiMeanEstJointSY`, `mutualInfo_gmiMeanEstJointSY`, `hasGaussianNoiseFloor_gmiMeanEst`, `hasGaussianTwoPointHardness_gmiMeanEst`, `private_gaussian_mean_estimation_minimax_quantile`, `private_gaussian_mean_estimation_nonvacuous` |
| Section VI.E, Theorem 10 (Coordinatewise Gaussian MI-private two-armed bandit) | `PrivateBandit.lean` | `GPrivateBanditRule`, `gmiBanditJointSY`, `snd_gmiBanditJointSY`, `nsmul_scalarGaussianChannelMI_le_mutualInfo_gmiBanditJointSY`, `hasGaussianNoiseFloor_gmiTwoArmBandit`, `hasGaussianTwoPointHardness_gmiTwoArmBandit`, `private_two_armed_gaussian_bandit_minimax_quantile`, `private_two_armed_gaussian_bandit_minimax_quantile_of_le`, `private_two_armed_gaussian_bandit_minimax_quantile_of_ge`, `private_two_armed_gaussian_bandit_nonvacuous` |
| Section VI.F (Privacy-budget monotonicity and non-private limit comparison) | `GaussianPrivatization.lean`, `GaussianMeanEstimation.lean`, `PrivateBandit.lean` | `gaussianNoiseFloor_pos`, `antitoneOn_gaussianNoiseFloor`, `tendsto_gaussianNoiseFloor_atTop`, `antitoneOn_private_mean_lower_bound`, `nonprivate_lt_private_mean_lower_bound`, `tendsto_private_mean_lower_bound_atTop`, `antitoneOn_private_bandit_lower_bound`, `tendsto_private_bandit_lower_bound_atTop` |
