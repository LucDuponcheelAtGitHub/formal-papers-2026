# Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy (`arXiv:2603.11523v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`), compiled from `usenix.tex` (lines 1–1325 up to `\end{document}`).

## Source & Attribution

- **Title**: *Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy*
- **Author(s)**: Mingen Pan
- **Copyright**: Copyright © 2026 Mingen Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11523 (`arXiv:2603.11523v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Mathematical Coverage & Scope Boundaries**: Formalizes the mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 1–5 and Appendices A–D of `arXiv:2603.11523v2` (Section 6 consists of empirical experiments and runtime plots rather than mathematical theorems), subject to the following exact mathematical boundaries:
  - *$\mathcal{L}_2$ vs. $\mathcal{L}_1$ $P$-optimality*: $\mathrm{URP}(P, Q^*)$ is strictly $P$-optimal in worst-case $\mathcal{L}_2$ risk (`urp_optRecon_pOptimal_dist`, `urp_optRecon_pOptimal_freq`), whereas the asymptotic $\mathcal{L}_1$ $P$-optimality claims (`eq:urp_p_optimal`, `eq:urp_l1_optimal`, and `usenix.tex:507–509, 535–537`) fail for asymmetric $P$ (`erratum_p_optimality_l1_asymmetric_counterexample`); [`StrictLowerBound.lean`](Papers/arxiv_2603_11523/StrictLowerBound.lean) establishes the universal $\mathcal{L}_1$ strict lower bounds directly via `simplexLAN_worstDistL1Loss_lower_bound` and `simplexLAN_worstFreqL1Loss_lower_bound`.
  - *Exact `Proposition 1` achievability*: The universal finite-$n$ $\mathcal{L}_2$ and unconditional asymptotic $\mathcal{L}_1$ lower bounds in `proposition1_strict_l2_optimality` hold for all $d \ge 2, n \ge 1, \varepsilon > 0$, while exact `=` achievability holds whenever $d \le e^\varepsilon + 1$ or $k^* = d / (e^\varepsilon + 1) \in \mathbb{N}$ (`erratum_prop1_nonintegral_kStar_counterexample` disproves exact equality for non-integral $k^*$).
  - *Unconditional non-regular asymptotic $\mathcal{L}_1$ lower bounds*: Combining local asymptotic normality (`hasLAN_freqSimplex`, `HasLAN`), Hájek–Le Cam local asymptotic minimaxity (`localAsymptoticMinimax_bowlShaped`, `localAsymptoticMinimax_min_bowlShaped`), and non-i.i.d. Berry–Esseen conditional smoothing (`ConditionalBerryEsseen.lean`), the universal minimax asymptotic $\mathcal{L}_1$ lower bounds (`universal_distL1Loss_asymptotic_lower_bound`, `universal_distL1Loss_asymptotic_lower_bound_kOne`, `universal_freqL1Loss_asymptotic_lower_bound`, `universal_freqL1Loss_asymptotic_lower_bound_kOne`, and `proposition1_strict_l2_optimality`) hold **unconditionally across all arbitrary estimator sequences** `est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ` without assuming local regularity, unbiasedness, linearity, or URP structure. (Local pointwise Cramér–Rao `cramerRao_distL1_asymptotic_lower_bound` at a fixed $\theta$ retains `IsLocallyRegularDistEst`, and `universal_urp_freqL1Loss_asymptotic_lower_bound*` provide exact convergence limits for URP linear estimators.)
- **Source Discrepancies**: Nine mathematical discrepancies in `arXiv:2603.11523v2` discovered during formalization are documented with repaired theorems and 11 compiling genuine-carrier counterexamples in [Formalization Notes](#formalization-notes) and [`Counterexamples.lean`](Papers/arxiv_2603_11523/Counterexamples.lean).

## Canonical Shared Carriers

The formalization builds directly on canonical shared definitions and theorems:
- **Differential privacy kernels**: `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsPureDP` (`PaperLib.InformationTheory.DifferentialPrivacy`).
- **Probability distributions & Gaussian moments**: `TauCeti.Probability.categoricalMeasure`, `TauCeti.Probability.sampleMeasure`, `TauCeti.Probability.variance_weighted_coordinate_sum`, `TauCeti.Probability.integral_abs_gaussianReal`, `TauCeti.Probability.gaussianReal_map_linear_combination`, `TauCeti.Probability.map_affine_multivariateGaussian`.
- **Central limit theorem, Berry–Esseen & moment convergence**: `tendstoInDistribution_sum_of_lyapunov`, `tendsto_integral_abs_rpow_gaussianReal_of_tendstoInDistribution`, `abs_measureReal_sum_le_sub_cdf_gaussianReal_le`, `abs_cdf_gaussianReal_affine_sub_le` (`PaperLib.Probability.CentralLimitTheorem`).
- **Asymptotic normality & Hájek–Le Cam local minimaxity**: `HasLAN`, `HasLAN.of_tendstoInDistribution`, `hasLAN_linearPerturbPi`, `IsBowlShaped`, `existsUnique_hajek_convolution`, `localAsymptoticMinimax_bowlShaped`, `localAsymptoticMinimax_min_bowlShaped` (`PaperLib.Statistics.Asymptotic`).
- **Source coding & entropy**: `InformationTheory.pmfEntropyBase`, `InformationTheory.IsPrefixFreeCode`, `pmfEntropyBase_le_expectedCodeLength` (`PaperLib.InformationTheory.Entropy.SourceCoding`).
- **Matrix spectrum & Carathéodory**: `Matrix.IsHermitian.eigenvalues`, `eq_pos_convex_span_of_mem_convexHull` (`Mathlib`).

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2603_11523` and are re-exported by [`Papers/arxiv_2603_11523.lean`](Papers/arxiv_2603_11523/):

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_11523/Defs.lean) | Sec. 2.1–2.3 | `IsLDPMechanism`, `perturbMatrix`, `IsUnbiasedRecon`, `linearEstimator`, `freqL1Loss`/`freqL2Loss`/`distL1Loss`/`distL2Loss`, `var_linearEstimator_freq` (`thm:var_for_any_P`), `expectation_and_var_linearEstimator_dist` (`thm:var_theta`) |
| [`Configurations.lean`](Papers/arxiv_2603_11523/Configurations.lean) | Sec. 2.4–2.5 | `ExtremalMechanism`, `ExtremalMechanism.sum_support_mul_baseProb` (`lem:constant_sp`), `SymmetricMechanism`, `symReconMatrix`, `symEstimator_expectation_and_var` (`thm:sym_exp_var`) |
| [`Extremalization.lean`](Papers/arxiv_2603_11523/Extremalization.lean) | Sec. 2.4 | `extremalization_exists` (Kairouz–Oh–Viswanath extremalization), `extremalizeEstimator_preserves_risks` |
| [`Permutations.lean`](Papers/arxiv_2603_11523/Permutations.lean) | Sec. 2.6 | `permColMatrix`, `perm_conj_avg` (`lem:perm_A`) |
| [`UniformPermutation.lean`](Papers/arxiv_2603_11523/UniformPermutation.lean) | Sec. 2.6, 3.1–3.2 | `urpPerturb`, `urpRecon`, `urpSymmetricMechanism` (`thm:URP_sym`), `urp_unbiasedRecon` (`thm:perm_Q_unbiased`), `urp_var_formula` (`lem:var_m_mean`, `thm:perm_var_aI+bJ`), `urp_worstDistL2Loss`, `urp_worstFreqL2Loss` (`eq:L2_to_QP_norm`) |
| [`AsymptoticRisk.lean`](Papers/arxiv_2603_11523/AsymptoticRisk.lean) | Sec. 2.2, 2.6, App. A.3 | `tendsto_sqrt_mul_distL1Loss_linearEstimator`, `tendsto_sqrt_mul_freqL1Loss_linearEstimator` (`thm:l1_approx`), `tendsto_sqrt_mul_worstDistL1Loss_urp_eq_l2`, `tendsto_sqrt_mul_worstFreqL1Loss_urp_eq_l2` (`cor:l1_to_l2`) |
| [`FisherOptimality.lean`](Papers/arxiv_2603_11523/FisherOptimality.lean) | Sec. 3.1–3.2, App. B.1–B.2 | `fisherUnconstrained`, `fisherConstrainedInv`, `cramerRao_distL2_lower_bound` (`thm:L2_fisher`), `cramerRao_distL1_asymptotic_lower_bound` (`IsLocallyRegularDistEst`, `linearEstimator_isLocallyRegularDistEst`, `exists_isLocallyRegularDistEst_witness`), `optReconMatrix_minimizes_trace` (`thm:optimized_q`, `eq:urp_p_optimal`), `var_theta_to_f` (`thm:var_theta_to_f`), `IsAsymptoticPOptimalDistL1`/`IsAsymptoticPOptimalFreqL1`, `urp_optRecon_pOptimal_dist`, `urp_optRecon_pOptimal_freq` ($\mathcal{L}_2$ $P$-optimality) |
| [`UnbiasedInjectivityAndSpectral.lean`](Papers/arxiv_2603_11523/UnbiasedInjectivityAndSpectral.lean) | Sec. 3.3, App. B.3 | `injective_perturbMatrix_mulVec_of_isUnbiasedDistEst`, `injective_perturbMatrix_mulVec_of_isUnbiasedFreqEst`, `injective_perturbMatrix_mulVec_of_isLocallyRegularDistEst`, `trace_inv_ge_of_posDef_mulVec_allOnes`, `sum_sqrt_fisherConstrainedInv_diag_ge` |
| [`OptimalSymmetric.lean`](Papers/arxiv_2603_11523/OptimalSymmetric.lean) | Sec. 3.3, App. B.5–B.7 | `OSCMechanism`, `OSCMechanism.sum_support_and_baseProb` (`lem:sp_and_p`), `OSCMechanism.pStar_eq_and_qStar_eq` (`lem:p_q_star_k`), repaired `OSCMechanism.var_freq_eq` (`lem:var_lb`), `optimalFreqL2Star`, `optimalFreqL2KOne`, `oscFreqL2Loss_sub_optimalFreqL2Star`, `oscFreqL2Loss_le_optimal_mul_one_add_alphaMinus`, `oscFreqL2Loss_midpoint_min_eq` (`cor:l1_l2_deviation`) |
| [`ConstantSupportOptimality.lean`](Papers/arxiv_2603_11523/ConstantSupportOptimality.lean) | Sec. 3.3, App. B.3–B.4 | `constant_support_optimality` (`thm:constant_support_optimality`), `trace_fisherUnconstrained_extremal_le`, `trace_fisherUnconstrained_extremal_le_kOne`, `osc_optReconMatrix_eq_symReconMatrix`, `osc_worstFreqL2Loss_eq_urp_optRecon` (`thm:optimized_urp_reconstruction`) |
| [`CommunicationCost.lean`](Papers/arxiv_2603_11523/CommunicationCost.lean) | Sec. 4, 5.1, 5.3, App. C | `subsetSelectionMatrix`, `subsetSelectionOSCMechanism`, `wssPairSystem_simplex_iff_osc`, `communication_cost_ub` (`thm:communication_cost_ub`: $m \le \frac{d(d-1)}{2}+1$, entropy and prefix-free code bounds), `communication_cost_ub_l2` |
| [`CountMeanSketchMixture.lean`](Papers/arxiv_2603_11523/CountMeanSketchMixture.lean) | Sec. 5.2, App. D | `OCMSHash`, `ocmsRawHash_unique_for_distinct_pairs` (`lem:uniform_pairwise_distinctness`), `ocmsPerturb`, `ocmsHighWeight`, repaired `ocmsPerturb_eq_mixture` (`thm:cms_equivalance`) |
| [`CountMeanSketch.lean`](Papers/arxiv_2603_11523/CountMeanSketch.lean) | Sec. 5.2, App. D | `ocmsSplitRecon`, repaired `ocmsSplitEst_expectation_and_var` (`cor:cms_var`), `ocms_worstFreqL2Loss_le_alpha`, `ocms_worstFreqL2Loss_le_rounded`, `ocms_asymptotic_freqL1Loss_le` (`cor:cms_deviation`) |
| [`SimplexLAN.lean`](Papers/arxiv_2603_11523/SimplexLAN.lean) | Sec. 1, 3.3 | `simplexLAN_worstDistL1Loss_lower_bound` (general non-regular minimax distribution $L_1$ lower bound via uniform-prior LAN + `localAsymptoticMinimax_bowlShaped`) |
| [`FreqSpectralLB.lean`](Papers/arxiv_2603_11523/FreqSpectralLB.lean) | Sec. 1, 3.3 | `extremalize_fisherUnconstrained_props`, `sum_sqrt_fisherInv_sub_inv_d_ge` (spectral sum-of-roots lower bound on $(A^{-1})_{x,x} - 1/d$) |
| [`ConditionalBerryEsseen.lean`](Papers/arxiv_2603_11523/ConditionalBerryEsseen.lean) | Sec. 1, 3.3 | `gaussianAbsLoss`, `isBowlShaped_sum_gaussianAbsLoss`, `lintegral_gaussianAbsLoss_gaussianReal`, `abs_integral_abs_sub_gaussianReal_le`, `indicatorAvg_integral_abs_sub_ge` |
| [`FreqReparamLAN.lean`](Papers/arxiv_2603_11523/FreqReparamLAN.lean) | Sec. 1, 3.3 | `liminf_worstFreqL1Loss_eq_top_of_not_injective`, `freqReparamMat`, `freqReparamFisher_posDef_and_inv`, `hasLAN_freqSimplex` |
| [`FreqSimplexLAN.lean`](Papers/arxiv_2603_11523/FreqSimplexLAN.lean) | Sec. 1, 3.3 | `simplexLAN_worstFreqL1Loss_lower_bound` (general non-regular minimax frequency $L_1$ lower bound via conditional Berry–Esseen + reparameterized LAN) |
| [`StrictLowerBound.lean`](Papers/arxiv_2603_11523/StrictLowerBound.lean) | Sec. 1, 3.3 | `optimalDistL2Star`, `optimalDistL2KOne`, `sqrt_optimalFreqL2Star_eq`, `sqrt_optimalFreqL2KOne_eq`, `sqrt_optimalDistL2_eq`, `optimalDistL2Star_le_worstDistL2Loss`, `optimalDistL2KOne_le_worstDistL2Loss`, `optimalFreqL2Star_le_worstFreqL2Loss`, `optimalFreqL2KOne_le_worstFreqL2Loss`, unconditional `universal_distL1Loss_asymptotic_lower_bound(_kOne)` and `universal_freqL1Loss_asymptotic_lower_bound(_kOne)`, `universal_urp_freqL1Loss_asymptotic_lower_bound(_kOne)` |
| [`OptimalityAchievability.lean`](Papers/arxiv_2603_11523/OptimalityAchievability.lean) | Sec. 1, 3.3 | `OSCMechanism.tendsto_sqrt_mul_worstFreqL1Loss`, `OSCMechanism.tendsto_sqrt_mul_worstDistL1Loss`, `OSCMechanism.strictlyOptimal_of_k_eq_kStar` (`Corollary 3.1`), `strict_optimality_kStar_achievable` (`thm:optimized_l1_l2`), `deviation_near_optimal_achievable` (`cor:l1_l2_deviation`), `strict_optimality_kOne_achievable` (`cor:l1_l2_k=1`), unconditional `proposition1_strict_l2_optimality` (Proposition 1 lower bounds and $d \le e^\varepsilon + 1 \lor k^* \in \mathbb{N}$ achievability) |
| [`Counterexamples.lean`](Papers/arxiv_2603_11523/Counterexamples.lean) | Formalization notes | 11 genuine-carrier counterexample theorems proving falsity of each source discrepancy listed in [Formalization Notes](#formalization-notes) |

## Formalization Notes

This document records mathematical discrepancies identified in Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`, compiled source `usenix.tex` lines 1–1325) under the paper's standing assumptions ($d \ge 2$, $n \ge 1$, $\varepsilon > 0$), together with compiling genuine-carrier counterexamples in [`Counterexamples.lean`](Papers/arxiv_2603_11523/Counterexamples.lean) and sharp repaired theorems.

---

### 1. Missing $d$ in Proposition 1 and $\pi$ vs. $\sqrt{\pi}$ Denominator in Asymptotic $L_1$ Risk

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 96, 99 (`Proposition 1`); line 615 (`thm:optimized_l1_l2`); line 643 (`cor:l1_l2_k=1`).
- **Discrepancy**:
  1. `Proposition 1` (`usenix.tex:96, 99`) states $\mathcal{L}_1^*(n) \approx \sqrt{\frac{2 \mathcal{L}_2^*(n)}{\pi}}$, omitting the dimension factor $d$ inside the square root. Because coordinate-sum $L_1$ loss sums $d$ coordinates whose coordinate variances sum to $\mathcal{L}_2^*(n)$, symmetric equalization gives $\lim_{n \to \infty} \sqrt{n}\,\mathcal{L}_1^*(n) = \sqrt{\frac{2 d (n \mathcal{L}_2^*(n))}{\pi}}$ (matching `cor:l1_to_l2`, `usenix.tex:422-428`).
  2. `thm:optimized_l1_l2` (`usenix.tex:615`) and `cor:l1_l2_k=1` (`usenix.tex:643`) print $\pi$ instead of $\sqrt{\pi}$ in the denominator of the closed-form asymptotic $\mathcal{L}_1^*(n)$ expressions for both frequency and distribution estimation.
- **Counterexamples**:
  - `erratum_prop1_missing_d_counterexample` (`Counterexamples.lean`): at $d = 4$, $\varepsilon = \ln 3$, $k = 1 = \frac{d}{e^\varepsilon + 1}$, an $\varepsilon$-LDP OSC mechanism achieves $\mathcal{L}_2^*(n)$ for all $n \ge 1$ and exact limits $\lim_{n\to\infty}\sqrt{n}\mathcal{L}_1(n) = \sqrt{2 d (1 \cdot \mathcal{L}_2^*(1))/\pi} > \sqrt{2 (1 \cdot \mathcal{L}_2^*(1))/\pi}$ for both frequency and distribution estimation.
  - `erratum_thm_optimized_l1_l2_pi_denom_counterexample` ($d = 4, \varepsilon = \ln 3, k = 1$) and `erratum_cor_l1_l2_kOne_pi_denom_counterexample` ($d = 2, \varepsilon = \ln 3, k = 1$) in `Counterexamples.lean`: prove the exact limits strictly exceed the $\pi$-denominator expressions.
- **Repaired theorems**: `sqrt_optimalFreqL2Star_eq`, `sqrt_optimalFreqL2KOne_eq`, `sqrt_optimalDistL2_eq`, `universal_distL1Loss_asymptotic_lower_bound`, `universal_distL1Loss_asymptotic_lower_bound_kOne`, `universal_freqL1Loss_asymptotic_lower_bound`, `universal_freqL1Loss_asymptotic_lower_bound_kOne` ([`StrictLowerBound.lean`](Papers/arxiv_2603_11523/StrictLowerBound.lean)); `OSCMechanism.strictlyOptimal_of_k_eq_kStar`, `strict_optimality_kStar_achievable`, `strict_optimality_kOne_achievable` ([`OptimalityAchievability.lean`](Papers/arxiv_2603_11523/OptimalityAchievability.lean)).

---

### 2. Sign of $\theta\theta^T$ in `thm:L2_fisher`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` line 458 (`thm:L2_fisher`; contrast Appendix B.1 `usenix.tex:952, 987` and `eq:urp_p_optimal` `usenix.tex:465, 487`, which use $-\theta\theta^T$).
- **Discrepancy**: Line 458 prints $L_2^\downarrow(P, \theta, n) = \frac{1}{n}\mathrm{Tr}(\mathscr{I}_U^{-1} + \theta\theta^T)$ instead of $\frac{1}{n}\mathrm{Tr}(\mathscr{I}_U^{-1} - \theta\theta^T)$.
- **Counterexample**: `erratum_thm_L2_fisher_plus_sign_counterexample` (`Counterexamples.lean`): at $d = 2$, $n = 1$, $\varepsilon = \ln 2$, `subsetSelectionMatrix 2 (Real.log 2) 1` is an $\varepsilon$-LDP mechanism with injective `P.mulVec` whose unbiased estimator attains `distL2Loss` $= 9/2 < 11/2 = \mathrm{Tr}(\mathscr{I}_U^{-1} + \theta\theta^T)$ at uniform $\theta = (\frac{1}{2}, \frac{1}{2})$.
- **Repaired theorems**: `fisherConstrainedInv`, `distL2LowerBound`, `cramerRao_var_ge`, `cramerRao_distL2_lower_bound` ([`FisherOptimality.lean`](Papers/arxiv_2603_11523/FisherOptimality.lean)).

---

### 3. Omitted Symmetry Hypothesis in `thm:constant_support_optimality` and `thm:optimized_urp_reconstruction`, and Missing $d$ in $\overline{P}^{-1}$

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 560–563, 1057 (`thm:constant_support_optimality`); lines 573–578, 1074 (`thm:optimized_urp_reconstruction`); line 1061 (Appendix B.4 formula for $\overline{P}^{-1}$).
- **Discrepancy**:
  1. `thm:constant_support_optimality` and `thm:optimized_urp_reconstruction` implicitly assume row symmetry $S^T P = (p^* - q^*) I_d + q^* J_d$ (or apply URP symmetrization): among general asymmetric extremal mechanisms with constant support $k_o \equiv k$, neither the closed-form symmetric reconstruction $Q^*$ nor worst-case Fisher optimality over mixed-support mechanisms with equal $(\sum_o p_o, k_{\mathrm{avg}})$ need hold, because $\mathrm{Tr}(\mathscr{I}_U^{-1})$ (convex/Schur-convex under symmetrization) differs from $\mathscr{I}_U$ when `fisherUnconstrained P (1/d)` is not a circulant/symmetric $a I + b J$ matrix.
  2. Line 1061 writes $\overline{P}^{-1} = \frac{1}{(e^\varepsilon - 1)k + d} P_O^{-1}$, omitting a factor of $d$ (and assuming $p_o > 0$); under $\theta = \frac{1}{d}\mathbf{1}$, $\overline{P}_o = \frac{p_o ((e^\varepsilon - 1)k + d)}{d}$, so $(\overline{P}_o)^{-1} = \frac{d}{p_o ((e^\varepsilon - 1)k + d)}$.
- **Counterexample**: `erratum_thm_constSupport_and_optRecon_asymmetry_counterexample` (`Counterexamples.lean`): at $d = 4, \varepsilon = \ln 2$, `asymPerturb` ($k_o \equiv 2$ with non-uniform `asymBaseProb`) and `mixPerturb` ($k_o \in \{1, 3\}$) share $\sum_o p_o = 2/3$ and $k_{\mathrm{avg}} = 2$, yet `asymPerturb` has strictly larger Fisher trace ($40/9 > 152/35$) while incurring strictly larger $\mathrm{URP}(P, Q^*)$ risk ($429/16 > 408/16$), `optReconMatrix asymPerturb 0 0 = 25/16 ≠ 88/16 = optReconMatrix asymPerturb 0 2` even though `asymPairSupport 0 0 = 1 = asymPairSupport 2 0`, and `(avgRowVec asymPerturb 0)⁻¹ ≠ 1 / (asymExtremal.baseProb 0 * ((e^ε - 1) * 2 + 4))`.
- **Repaired theorems**: `constant_support_optimality` (proving the universal lower bound $\mathrm{oscFreqL2Loss}(d, n, \varepsilon, k_{\mathrm{avg}}) \le \mathcal{L}_2(\mathrm{URP}(P, Q^*), n)$ for all extremal mechanisms), `osc_optReconMatrix_eq_symReconMatrix`, and `osc_worstFreqL2Loss_eq_urp_optRecon` (assuming `OSCMechanism`, i.e., extremal + symmetric + constant support) in [`ConstantSupportOptimality.lean`](Papers/arxiv_2603_11523/ConstantSupportOptimality.lean).

---

### 4. Sign Error in `lem:var_lb` (Eq. `eq:var_fx_as_k`) and Eq. `eq:l2_k`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` line 607 (`lem:var_lb` / Eq. `eq:var_fx_as_k`) and line 1200 (Eq. `eq:l2_k`).
- **Discrepancy**: Both displays print $+$ instead of $-$ before the $f(x)$-linear term $\frac{k^2(e^\varepsilon - 1) + k(2d - e^\varepsilon - 1) + d - d^2}{n k (d - k)(e^\varepsilon - 1)} f(x)$ (and the corresponding constant in $\mathcal{L}_2$).
- **Counterexample**: `erratum_lem_var_lb_plus_sign_counterexample` (`Counterexamples.lean`): for `subsetSelectionOSCMechanism` at $d = 3, k = 1, n = 1, \varepsilon = \ln 2$ and $X = (0)$, the true coordinate variance at $x = 0$ is $4 \ne 2$ and the true worst-case frequency $L_2$ risk is $10 \ne 8$.
- **Repaired theorems**: `oscVarConst`, `oscVarSlope`, `oscFreqL2Loss`, `OSCMechanism.var_freq_eq`, and `OSCMechanism.worstFreqL2Loss_eq` ([`OptimalSymmetric.lean`](Papers/arxiv_2603_11523/OptimalSymmetric.lean)).

---

### 5. Optimistic $\alpha_+$ vs. Conservative $\alpha_-$ in `cor:l1_l2_deviation`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 628–633 (`cor:l1_l2_deviation`) and lines 1222–1226 (Appendix B.7).
- **Discrepancy**: Evaluating the rounding deviation at $\Delta k = +1/2$ yields $\alpha_+$ (`oscDeviationAlphaPlus`), which holds at the exact half-integer midpoint $k^* = m + 1/2$ when minimizing over $\{m, m + 1\}$ (since $L_2(k^* + 1/2) < L_2(k^* - 1/2)$), whereas for an arbitrary nearest integer $k$ satisfying $|k - k^*| \le 1/2$ (including when the unique nearest integer is $< k^*$), the sharp worst-case bound is governed by $\Delta k = -1/2$, i.e., $\alpha_-$ (`oscDeviationAlphaMinus`).
- **Counterexample**: `erratum_cor_l1_l2_deviation_alphaPlus_counterexample` (`Counterexamples.lean`): at $d = 10, n = 1, \varepsilon = \ln(57/10)$, $k^* = 100/67$ satisfies $e^\varepsilon + 1 \le d$ and unique nearest integer $k = 1$ ($|1 - k^*| = 33/67 \le 1/2$), yet both Subset Selection $k = 1$ and $\min(L_2(1), L_2(2))$ strictly exceed $\mathcal{L}_2^*(1)(1 + \alpha_+)$.
- **Repaired theorems**: `oscDeviationAlphaMinus`, `oscFreqL2Loss_le_optimal_mul_one_add_alphaMinus`, and `oscFreqL2Loss_midpoint_min_eq` ([`OptimalSymmetric.lean`](Papers/arxiv_2603_11523/OptimalSymmetric.lean)); `deviation_near_optimal_achievable` ([`OptimalityAchievability.lean`](Papers/arxiv_2603_11523/OptimalityAchievability.lean)).

---

### 6. Prior vs. Conditional Mixture Weights in `thm:cms_equivalance` and `cor:cms_var`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 697–698 (`thm:cms_equivalance`) and line 709 (`cor:cms_var`; Appendix D lines 1277–1294).
- **Discrepancy**: When $d' \bmod B \ne 0$, conditioning an OCMS response on the input $x$ weights the high-capacity sub-configuration $S^{(1)}$ ($k_1 = \lfloor d'/B \rfloor + 1$) by the conditional probability
  $$w_1 = \frac{(d' \bmod B)\big((\lfloor d'/B \rfloor + 1)(e^\varepsilon - 1) + d'\big)}{d'(e^\varepsilon + B - 1)}$$
  (`ocmsHighWeight dp B ε`) rather than the prior bucket fraction $(d' \bmod B)/B$, which agrees with $w_1$ if and only if $B \mid d'$ or $\varepsilon = 0$.
- **Counterexample**: `erratum_thm_cms_equivalence_and_var_weights_counterexample` (`Counterexamples.lean`): at $d' = 5, B = 3, n = 1, \varepsilon = 1, X = (0)$, `ocmsHighWeight 5 3 1 ≠ 2/3` and the exact variance of `ocmsSplitRecon` strictly differs from $\frac{2}{3} \mathrm{Var}(S^{(1)}) + \frac{1}{3} \mathrm{Var}(S^{(2)})$.
- **Repaired theorems**: `ocmsHighWeight`, `ocmsHighWeight_eq_mod_div_iff`, `ocmsPerturb_eq_mixture` ([`CountMeanSketchMixture.lean`](Papers/arxiv_2603_11523/CountMeanSketchMixture.lean)); `ocmsSplitEst_expectation_and_var`, `ocmsSplitEst_var_eq_osc_mixture` ([`CountMeanSketch.lean`](Papers/arxiv_2603_11523/CountMeanSketch.lean)).

---

### 7. Hash-Range Rounding Error in `cor:cms_deviation`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` line 717 (`cor:cms_deviation`).
- **Discrepancy**: `cor:cms_deviation` asserts the $(1 + \alpha)(1 + \beta)$ factor (where $\alpha$ corresponds to deviation $\Delta = 1$) for $B = \mathrm{round}(1 + e^\varepsilon)$. While $\Delta = 1$ holds when $B = 1 + e^\varepsilon$ is an integer, rounding $1 + e^\varepsilon$ to an integer $B$ introduces an additional shift $|d'/B - d'/(1+e^\varepsilon)| \le \frac{d'}{2 B (e^\varepsilon + 1)}$, requiring $\Delta = \frac{d'}{2 B (e^\varepsilon + 1)} + 1$ (`ocmsAlphaDelta`) in general.
- **Counterexample**: `erratum_cor_cms_deviation_rounded_B_counterexample` (`Counterexamples.lean`): at $d = 100, d' = 101, B = 4, \varepsilon = \ln(11/4), n = 1$, we have $|B - (e^\varepsilon + 1)| = 1/4 \le 1/2$ and $e^\varepsilon + 1 < d$, yet the exact OCMS worst-case frequency $L_2$ risk strictly exceeds $\mathcal{L}_2^*(1)(1 + \alpha)(1 + \beta)$.
- **Repaired theorems**: `ocmsAlphaDelta`, `ocms_worstFreqL2Loss_le_alpha`, `ocms_worstFreqL2Loss_le_rounded`, `ocms_asymptotic_freqL1Loss_le` ([`CountMeanSketch.lean`](Papers/arxiv_2603_11523/CountMeanSketch.lean)).

---

### 8. Non-Integral $k^*$ Strict-Equality Limitation in `Proposition 1`

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 87–99 (`Proposition 1`; contrast lines 620–624, which impose integrality of $k^*$).
- **Discrepancy**: In the $d \ge e^\varepsilon + 1$ regime, `Proposition 1` asserts strict equality $\mathcal{L}_2^{\mathrm{opt}}(n) = \mathcal{L}_2^*(n)$ (and the corresponding asymptotic $\mathcal{L}_1$ equality) without requiring $k^* = \frac{d}{e^\varepsilon + 1} \in \mathbb{N}$. When $k^* \notin \mathbb{N}$, the universal lower bounds $\mathcal{L}_2^*(n)$ (all unbiased estimators) and $\sqrt{2 d n \mathcal{L}_2^*(n)/\pi}$ (all arbitrary distribution and frequency estimators) still hold, and exact equality holds whenever $d \le e^\varepsilon + 1$ or $k^* \in \mathbb{N}$, whereas strict equality fails in general when $k^* \notin \mathbb{N}$.
- **Counterexample**: `erratum_prop1_nonintegral_kStar_counterexample` (`Counterexamples.lean`): at $d = 3$ and $\varepsilon = \ln(3/2)$, we have $e^\varepsilon + 1 = 5/2 \le 3$ and $k^* = 6/5 \notin \mathbb{N}$, giving `optimalFreqL2Star 3 n (Real.log (3/2)) = 94 / (3 * n)` and `optimalDistL2Star 3 n (Real.log (3/2)) = 32 / n`. Yet for every $n \ge 1$, finite $m$, $\varepsilon$-LDP mechanism $M$, and unbiased estimator, `worstFreqL2Loss ≥ 32 / n > 94 / (3 * n)` and `worstDistL2Loss ≥ (98/3) / n > 32 / n`, and every arbitrary distribution estimator sequence satisfies `liminf √n * worstDistL1Loss ≥ 14 / √π > √(192 / π) = √(2 * 3 * (1 * optimalDistL2Star 3 1 ε) / π)`, with exact equality achieved by $k = 1$ Subset Selection.
- **Repaired theorems**: `proposition1_strict_l2_optimality`, `strict_optimality_kStar_achievable`, `strict_optimality_kOne_achievable` ([`OptimalityAchievability.lean`](Papers/arxiv_2603_11523/OptimalityAchievability.lean)); `optimalFreqL2Star_le_worstFreqL2Loss`, `optimalDistL2Star_le_worstDistL2Loss`, `universal_distL1Loss_asymptotic_lower_bound`, `universal_freqL1Loss_asymptotic_lower_bound`, `universal_urp_freqL1Loss_asymptotic_lower_bound` ([`StrictLowerBound.lean`](Papers/arxiv_2603_11523/StrictLowerBound.lean)).

---

### 9. Failure of Asymptotic $\mathcal{L}_1$ $P$-Optimality Claims for Asymmetric Mechanisms

- **Source location (`arXiv:2603.11523v2`)**: `usenix.tex` lines 439–441 (`Definition 6`), 465–468 (`eq:urp_p_optimal`, $\mathcal{L}_1$ part), 504 (`eq:urp_l1_optimal`), 507–509, and 535–537 (and `usenix.tex:543`, `1003–1018`). (Additionally, `Definition 6` writes $\mathrm{URP}(P, Q^*) \in \mathcal{R}(P)$ whereas $\mathrm{URP}(P, Q^*)$ enlarges the output alphabet to $\mathfrak{S}_d \times [m]$.)
- **Discrepancy**: While $\mathrm{URP}(P, Q^*)$ is strictly $P$-optimal in worst-case $\mathcal{L}_2$ loss (`urp_optRecon_pOptimal_dist`, `urp_optRecon_pOptimal_freq`) and achieves $L_2^\downarrow(P, \frac{1}{d}\mathbf{1}, n)$, the analogous $\mathcal{L}_1$ claims (`eq:urp_p_optimal` for $\mathcal{L}_1$, `eq:urp_l1_optimal`, and the asymptotic $\mathcal{L}_1$ $P$-optimality theorems at `usenix.tex:507–509, 535–537`) fail for general asymmetric mechanisms $P$. Because $\sum_x \sqrt{\mathrm{Var}_x(\theta)}$ is concave rather than linear in the coordinate variances, uniform random permutation equalizes all coordinate variances to the average trace, which can strictly increase $\sum_x \sqrt{\frac{2}{\pi}\mathrm{Var}_x}$ above both the Cramér–Rao bound at $\frac{1}{d}\mathbf{1}$ and the worst-case asymptotic $\mathcal{L}_1$ risk of the unpermuted estimator $\mathrm{LN}(P, Q^*) \in \mathcal{R}(P)$.
- **Counterexample**: `erratum_p_optimality_l1_asymmetric_counterexample` (`Counterexamples.lean`, using `pAsym3` and `qAsym3`): at $d = m = 3$ and $\varepsilon = \ln 3$ with
  $$P = \frac{1}{25}\begin{pmatrix} 15 & 5 & 5 \\ 5 & 11 & 9 \\ 5 & 9 & 11 \end{pmatrix}, \qquad Q^* = P^{-1} = \frac{1}{2}\begin{pmatrix} 4 & -1 & -1 \\ -1 & 14 & -11 \\ -1 & -11 & 14 \end{pmatrix},$$
  `pAsym3` is an injective $\ln 3$-LDP mechanism with `optReconMatrix pAsym3 = qAsym3`, yet $\lim_{n\to\infty}\sqrt{n}\,\mathcal{L}_1^{\mathrm{dist}}(\mathrm{URP}(P, Q^*), n) = \sqrt{325/\pi} > (5 + 10\sqrt{19})/(3\sqrt{\pi}) = \sqrt{n}\,L_1^\downarrow(P, \frac{1}{3}\mathbf{1}, n)$, $\lim_{n\to\infty}\sqrt{n}\,\mathcal{L}_1^{\mathrm{freq}}(\mathrm{URP}(P, Q^*), n) = \sqrt{321/\pi}$, and the unpermuted linear estimator `linearEstimator qAsym3` satisfies `√n * worstDistL1Loss ≤ √(316 / π)` and `√n * worstFreqL1Loss ≤ √(316 / π)` for all sufficiently large $n$, proving `¬ IsAsymptoticPOptimalDistL1` and `¬ IsAsymptoticPOptimalFreqL1`.
- **Repaired theorems and formalization handling**: `IsAsymptoticPOptimalDistL1`, `IsAsymptoticPOptimalFreqL1`, `urp_optRecon_pOptimal_dist`, `urp_optRecon_pOptimal_freq` ([`FisherOptimality.lean`](Papers/arxiv_2603_11523/FisherOptimality.lean)); the universal $\mathcal{L}_1$ lower bounds in [`StrictLowerBound.lean`](Papers/arxiv_2603_11523/StrictLowerBound.lean) avoid the invalid `eq:urp_l1_optimal` reduction by combining local asymptotic minimaxity ([`SimplexLAN.lean`](Papers/arxiv_2603_11523/SimplexLAN.lean), [`FreqSimplexLAN.lean`](Papers/arxiv_2603_11523/FreqSimplexLAN.lean)) directly with spectral Fisher sum-of-roots inequalities (`sum_sqrt_fisherConstrainedInv_diag_ge` in [`UnbiasedInjectivityAndSpectral.lean`](Papers/arxiv_2603_11523/UnbiasedInjectivityAndSpectral.lean) and `sum_sqrt_fisherInv_sub_inv_d_ge` in [`FreqSpectralLB.lean`](Papers/arxiv_2603_11523/FreqSpectralLB.lean)).
