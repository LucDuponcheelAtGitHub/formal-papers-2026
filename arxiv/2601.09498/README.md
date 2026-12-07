# Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy (`arXiv:2601.09498v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of `arXiv:2601.09498v2`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy*
- **Author(s)**: Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and Mikael Skoglund
  (KTH Royal Institute of Technology, Stockholm, Sweden; Inria Saclay, Palaiseau, France)
- **Copyright**: Copyright © 2026 Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and
  Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09498 (`arXiv:2601.09498v2`); DOI:
  https://doi.org/10.1109/ISIT62367.2026.11653807; 2026 IEEE International Symposium on
  Information Theory (ISIT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_09498.lean` and
  `Papers/arxiv_2601_09498/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint `arXiv:2601.09498v2`. No endorsement by or
  affiliation with the original authors or attribution parties is implied.

## Mathematical Scope

This formalization covers all compiled definitions, theorems, propositions, lemmas, corollaries,
remarks, and examples across Sections I--IV and Appendices A--E of `arXiv:2601.09498v2` inside
`namespace Papers.arxiv_2601_09498`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of canonical `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory.{IsProbDist, finTvDist, dobrushinCoeff, minimaxRisk}`,
`InformationTheory.{IsDiscreteMarkovKernel, outputMarginal, compKernel, IsPureLocalDP, IsPureDP,
pointwiseMaximalLeakage, pmlLikelihoodSup, pmlGainFuncRatio, pmlRandFuncRatio, IsEpsPML,
discreteChannelToKernel, discreteKLDiv, tvContractionCoeff, fDivContractionCoeff, fDiv, klDiv,
hellingerSq, chiSqDiv, idKernel, sampleMeasure, klDiv_pi_const}`, and the Bretagnolle--Huber
inequality in `PaperLib`):

1. **Discrete $f$-Divergences, Contraction Coefficients, and Le Cam Bounds (Sections I--II)**:
   - Discrete probability distributions (`uniformDist`, `diracDist`), Markov kernels, output
     marginals `InformationTheory.outputMarginal`, discrete $f$-divergences
     (`Papers.arxiv_2601_09498.discreteFDiv`, with generators `tvGen`, `klGen`, `hellingerGen`,
     `chiSqGen`, `InformationTheory.discreteKLDiv`, and `InformationTheory.{fDiv, klDiv,
     hellingerSq, chiSqDiv}` bridges), and contraction coefficients (`fDivContractionOn`,
     `fDivContraction`, `tvContractionOn`, `tvContraction`, bridged to
     `InformationTheory.{tvContractionCoeff, fDivContractionCoeff}`).
   - Dobrushin's two-point formula
     $\eta_{\mathrm{TV}}(K) = \sup_{x \ne x'} \mathrm{TV}(K_{Y|X=x} \Vert K_{Y|X=x'})$
     (Eq. (8), `Papers.arxiv_2601_09498.tvContraction_eq_discreteDobrushinCoeff`,
     equated with `ProbabilityTheory.dobrushinCoeff` and `InformationTheory.tvContractionCoeff`),
     and Le Cam's two-point minimax lower bound (Eq. (3), `finLeCamTwoPoint`,
     `le_cam_minimaxRisk_triangle_tv_lower_bound`).

2. **LDP, Pointwise Maximal Leakage, $(\varepsilon, c)$-PML Regions, and Invariance (Sections I,
   II-B, III-A, Appendices A, B, D)**:
   - Local differential privacy (Eq. (1), `satisfiesLDP`, `ldpMaxRatio`, bridged to
     `InformationTheory.{IsPureLocalDP, IsPureDP}`), the Kairouz--Oh--Viswanath contraction bound
     $\eta_{\mathrm{TV}}(K) \le \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$
     (Eq. (13), `discreteDobrushinCoeff_le_of_satisfiesLDP`), the $4 \times 4$
     motivating kernels `introK1` and `introK2` (`introK1_mem_pmlMechanismClass`,
     `not_introK2_mem_pmlMechanismClass`), Definition 1 (
     `pointwiseMaximalLeakage_eq_gainFuncView`, `pointwiseMaximalLeakage_eq_randFuncView`), and
     Proposition 1 (`satisfiesLDP_iff_satisfiesPMLOn_interiorSimplex`,
     `ldpMaxRatio_eq_iSup_pmlOutcomeMaxRatio`).
   - Thresholded prior uncertainty region
     $\mathcal{Q}_{\mathcal{X}}(c) = \{P_X \in \mathcal{P}(\mathcal{X}) : \min_x P_X(x) \ge c\}$
     (`priorRegion`, `vertexPrior`, `priorRegion_eq_convexHull_vertexPrior`), Definition 2
     (`localLeakageCapacity`, `satisfiesEpscPML`, `pmlMechanismClass`),
     Lemma 4 (`mem_pmlMechanismClass_iff`, `mem_pmlMechanismClass_iff_sup'_le`), Proposition 3
     (`outputMarginal_eq_zero_of_isEpsPML_subset_disclosure`, `subset_disclosure_zero_of_pml`),
     Lemma 1 (`card_zero_column_lt_of_lt_neg_log`,
     `card_zero_column_lt_of_mem_pmlMechanismClass`, `lemma1_literal_counterexample_zero_column`),
     maximal contraction `maxTVContraction` (defined via unrestricted `tvContraction K`, matching
     Eq. (18) on `0 ≤ c < 1 / N` by Lemma 2 while remaining non-degenerate at `c = 1 / N`), and
     Lemma 2 (Appendix B, `tvContractionOn_priorRegion_eq_tvContraction`,
     `maxTVContraction_eq_sSup_tvContractionOn_priorRegion`).

3. **Dobrushin Upper Bounds, Low-Privacy Collapse, and Extremal Binary Mechanisms (Sections III-A,
   III-B, III-C, Appendix C)**:
   - Universal upper bound (Theorem 1,
     `discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass`, `maxTVContraction_le_xiCoeff`),
     data processing inequality (`discreteFDiv_outputMarginal_le`), decomposable mechanisms
     (`decomposableKernel`), and Theorem 2 showing
     $\sup_{K \in \mathcal{M}(\varepsilon, c)} \eta_f(K) = 1$ for
     $\varepsilon \ge \log(\frac{2}{Nc})$ (
     `thm2_literal_counterexample_zero`, `thm2_literal_counterexample_zero_fin2`,
     `sSup_fDivContraction_eq_one_of_nonAffine`,
     `sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero`,
     `sSup_fDivContraction_eq_one_of_strictConvexOn`, `sSup_fDivContraction_chiSqGen_eq_one`).
   - Binary output reduction via deterministic post-processing (Lemma 3,
     Appendix C, `maxTVContraction_eq_maxTVContraction_fin2`),
     Theorem 3 (`maxTVContraction_le_of_lt_log`,
     `maxTVContraction_eq_of_lt_log`), two-level and balanced optimal mechanisms (Remark 2,
     `twoLevelVec`, `balancedOptimalKernel`), tight equality in Theorem 1
     (`maxTVContraction_eq_xiCoeff`):
     $$\eta_{\mathrm{TV}}(\varepsilon, c) = \min\left\{\frac{e^\varepsilon - 1}{e^\varepsilon(1 - |\mathcal{X}|c) + 1},\, 1\right\},$$
     Remark 1 (`tendsto_maxTVContraction_nhdsWithin_zero`,
     `maxTVContraction_one_div_card_of_le_log_two`, `maxTVContraction_one_div_card`,
     `remark1_literal_counterexample`), and Example 1 (
     `optimalBinaryInputKernel`, `mem_priorRegion_fin2_iff_l1_ball`).

4. **General $f$-Divergence Strong Data Processing Inequalities and Examples (Section IV,
   Appendix E)**:
   - Output likelihood ratio bounds $\Gamma_{\max}(\varepsilon, c) \le (1 - Nc)e^\varepsilon + 1$
     and $\Gamma_{\min}(\varepsilon, c) \ge ((1 - Nc)e^\varepsilon + 1)^{-1}$ (Proposition 2,
     Appendix E, `gammaMax_le_gammaUpperBound`, `gammaLowerBound_le_gammaMin`), Binette's reverse
     Pinsker inequality and private $f$-divergence bound (Section IV,
     `discreteFDiv_le_of_convexOn_Icc`, `discreteFDiv_outputMarginal_le_xiCoeff_mul`),
     Corollary 1 (`klDiv_toMeasure_outputMarginal_le_xiCoeff_mul`),
     and Corollary 2 (
     `hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul`).
   - Example 2 (`exampleRRK1`, `exampleCirculantK2`,
     `klDiv_toMeasure_outputMarginal_exampleRRK1_le`,
     `hellingerSq_toMeasure_outputMarginal_exampleCirculantK2_le`) and Example 3
     (`minimaxPrior0`, `minimaxPrior1`,
     `not_mem_priorRegion_minimaxPrior0_example`, `example3_literal_kl_factor_counterexample`,
     `minimaxRisk_iid_private_sqrt_lower_bound`, `minimaxRisk_iid_private_exp_lower_bound`,
     `iInf_risk_iid_private_sqrt_lower_bound`, `iInf_risk_iid_private_exp_lower_bound`,
     `example3_literal_bh_const_counterexample`, `sampleComplexity_iid_private_quarter_ge`,
     `xiCoeff_eq_one_of_log_one_div_two_mul_le`).
   - Note on Figure 1 (`sections/fdiv.tex`): `RelEntropy_comparisons.pdf`
     and `Hellinger_N5_3sing.pdf` plot numerical comparisons for `exampleRRK1` and
     `exampleCirculantK2` and contain no additional definitions or theorem statements beyond the
     proved bounds instantiated in `ApplicationsAndExamples.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2601_09498.*`) |
| :--- | :--- | :--- |
| Sections I--II (Preliminaries, Le Cam Eq. (3), Dobrushin Eq. (8)) | `Papers.arxiv_2601_09498.Basic` | `discreteFDiv`, `tvGen`, `klGen`, `hellingerGen`, `chiSqGen`, `discreteDobrushinCoeff`, `tvContractionOn_eq_tvContractionCoeff`, `ofReal_fDivContractionOn_eq_fDivContractionCoeff`, `tvContraction_eq_discreteDobrushinCoeff`, `finLeCamTwoPoint`, `le_cam_minimaxRisk_triangle_tv_lower_bound` |
| Sections I, II-B, III-A & Apps. A, B, D (LDP, Def. 1, Prop. 1, Def. 2, Lemmas 1, 2, 4, Prop. 3) | `Papers.arxiv_2601_09498.PrivacyRegions` | `satisfiesLDP`, `introK1`, `introK2`, `pointwiseMaximalLeakage_eq_gainFuncView`, `satisfiesLDP_iff_satisfiesPMLOn_interiorSimplex`, `priorRegion`, `pmlMechanismClass`, `subset_disclosure_zero_of_pml`, `card_zero_column_lt_of_lt_neg_log`, `maxTVContraction`, `tvContractionOn_priorRegion_eq_tvContraction`, `xiCoeff` |
| Sections III-A, III-B, III-C & App. C (Thm. 1 upper bound, Thm. 2, Lemma 3) | `Papers.arxiv_2601_09498.LowPrivacyAndReduction` | `discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass`, `decomposableKernel`, `thm2_literal_counterexample_zero`, `sSup_fDivContraction_eq_one_of_nonAffine`, `maxTVContraction_eq_maxTVContraction_fin2`, `binaryFeasibleSet` |
| Sections III-A, III-C (Thm. 3, Thm. 1 equality, Remarks 1--2, Ex. 1) | `Papers.arxiv_2601_09498.BinaryExtremal` | `twoLevelVec`, `balancedOptimalKernel`, `maxTVContraction_le_of_lt_log`, `maxTVContraction_eq_of_lt_log`, `maxTVContraction_eq_xiCoeff`, `maxTVContraction_one_div_card_of_le_log_two`, `maxTVContraction_one_div_card`, `optimalBinaryInputKernel` |
| Section IV & App. E (Prop. 2, Binette reverse Pinsker, Corollaries 1, 2) | `Papers.arxiv_2601_09498.GammaAndReversePinsker` | `gammaUpperBound`, `gammaLowerBound`, `gammaMax_le_gammaUpperBound`, `gammaLowerBound_le_gammaMin`, `discreteFDiv_le_of_convexOn_Icc`, `discreteFDiv_outputMarginal_le_xiCoeff_mul`, `klDiv_toMeasure_outputMarginal_le_xiCoeff_mul`, `hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul` |
| Section IV (Examples 2 and 3) | `Papers.arxiv_2601_09498.ApplicationsAndExamples` | `exampleRRK1`, `exampleCirculantK2`, `minimaxPrior0`, `minimaxPrior1`, `example3_literal_kl_factor_counterexample`, `example3_literal_bh_const_counterexample`, `minimaxRisk_iid_private_sqrt_lower_bound`, `minimaxRisk_iid_private_exp_lower_bound`, `sampleComplexity_iid_private_quarter_ge` |

## Formalization Notes

The following five minor statement discrepancies were verified in `arXiv:2601.09498v2`; each is
paired with a standard-Lean-axioms counterexample theorem and a sharp repaired theorem in
`namespace Papers.arxiv_2601_09498`:

1. **Unused All-Zero Column Exclusion in Lemma 1 (`sections/privacyregions.tex:20-23`, `arXiv:2601.09498v2`)**:
   - **Note**: Lemma 1 states that if $K \in \mathcal{M}(\varepsilon, c)$ and
     $\varepsilon < -\log((N - l)c)$ for some $l \in [N - 1]$, then $K$ has at most $l - 1$ zero
     elements in each column. Because an unreachable output symbol $y$ with $K_{Y|X=x}(y) = 0$
     for all $x \in \mathcal{X}$ has $(K \circ P_X)(y) = 0$ and never constrains
     $(\varepsilon, c)$-PML, the column bound requires restricting to reachable (nonzero) columns
     $\exists x \in \mathcal{X},\, K_{Y|X=x}(y) > 0$.
   - **Counterexample**: `Papers.arxiv_2601_09498.lemma1_literal_counterexample_zero_column`
     (`PrivacyRegions.lean`) exhibits the deterministic constant kernel on `Fin 2` in
     $\mathcal{M}(0, 1/4)$ with $0 < -\log((2 - 1)(1/4))$, whose second column has $2 \ge 1$ zeros.
   - **Repaired statements**: `Papers.arxiv_2601_09498.card_zero_column_lt_of_lt_neg_log` and
     `Papers.arxiv_2601_09498.card_zero_column_lt_of_mem_pmlMechanismClass`.

2. **Non-Affine Generator Hypothesis in Theorem 2 (`sections/lowprivacy.tex:3-10`, `arXiv:2601.09498v2`)**:
   - **Note**: Theorem 2 asserts $\sup_{K \in \mathcal{M}(\varepsilon, c)} \eta_f(K) = 1$ for
     $\varepsilon \ge \log(2/(Nc))$ and any convex, twice-differentiable generator $f$ with
     $f(1) = 0$. The affine generator $f \equiv 0$ satisfies all stated hypotheses yet yields
     $D_f \equiv 0$ and $\sup_K \eta_f(K) = 0 \ne 1$; the sharp condition is that $f$ is not
     affine on $(0, \infty)$ (e.g., $\exists t_0 > 0,\, f''(t_0) \ne 0$ or strict convexity).
   - **Counterexamples**: `Papers.arxiv_2601_09498.thm2_literal_counterexample_zero` and
     `Papers.arxiv_2601_09498.thm2_literal_counterexample_zero_fin2` (`LowPrivacyAndReduction.lean`).
   - **Repaired statements**: `Papers.arxiv_2601_09498.sSup_fDivContraction_eq_one_of_nonAffine`,
     `Papers.arxiv_2601_09498.sSup_fDivContraction_eq_one_of_secondDeriv_ne_zero`,
     `Papers.arxiv_2601_09498.sSup_fDivContraction_eq_one_of_strictConvexOn`, and
     `Papers.arxiv_2601_09498.sSup_fDivContraction_chiSqGen_eq_one`.

3. **Truncation by `1` in Remark 1 at $c = 1 / N$ (`sections/higherprivacy.tex:41-43`, `arXiv:2601.09498v2`)**:
   - **Note**: Within Theorem 3's hypothesis $0 \le \varepsilon < \log(2/(Nc)) = \log 2$ at
     $c = 1/N$, the identity $\eta_{\mathrm{TV}}(\varepsilon, 1/N) = e^\varepsilon - 1$ holds
     verbatim (`Papers.arxiv_2601_09498.maxTVContraction_one_div_card_of_le_log_two`). For
     unrestricted $\varepsilon \ge 0$, Theorem 1 truncates the value at $1$, yielding
     $\eta_{\mathrm{TV}}(\varepsilon, 1/N) = \min(e^\varepsilon - 1, 1)$.
   - **Counterexample (for $\varepsilon > \log 2$)**:
     `Papers.arxiv_2601_09498.remark1_literal_counterexample` (`BinaryExtremal.lean`) verifies on
     `Fin 2` with $c = 1/2$ and $\varepsilon = \log 3 > \log 2$ that
     `maxTVContraction (Fin 2) (Fin 2) (log 3) (1 / 2) = 1 < 2 = exp (log 3) - 1`.
   - **General statement**: `Papers.arxiv_2601_09498.maxTVContraction_one_div_card`.

4. **Box-Range Condition on $q$ in Remark 2 (`sections/higherprivacy.tex:44-54`, `arXiv:2601.09498v2`)**:
   - **Note**: The two-level entries $m = \frac{1 - e^\varepsilon c q}{1 + e^\varepsilon(1 - Nc)}$
     and $M = \frac{e^\varepsilon(1 - cq)}{1 + e^\varepsilon(1 - Nc)}$ define a valid stochastic
     vector $p \in [0, 1]^N$ if and only if $e^\varepsilon c q \le 1$ and
     $e^\varepsilon c (N - q) \le 1$ (strict inequalities for $p \in (0, 1)^N$). When $N$ is odd
     and $\log(\frac{1}{\lceil N/2 \rceil c}) < \varepsilon < \log(\frac{2}{Nc})$, no integer
     $q \in \{1, \dots, N - 1\}$ satisfies both bounds for $p \in [0, 1]^N$ (and at the endpoint
     $\varepsilon = \log(\frac{1}{\lceil N/2 \rceil c})$, no integer $q$ yields strict interior
     $p \in (0, 1)^N$).
   - **Counterexample**: `Papers.arxiv_2601_09498.twoLevelMaxVal_gt_one_and_twoLevelMinVal_lt_zero_fin3`
     (`BinaryExtremal.lean`) verifies on `Fin 3` with $c = 1/4$ and
     $\varepsilon = \log(9/4) \in [0, \log(8/3))$ that `twoLevelMaxVal = 27 / 25 > 1` for $q = 1$
     and `twoLevelMinVal = -2 / 25 < 0` for $q = 2$.
   - **Repaired statements**: `Papers.arxiv_2601_09498.binaryVecKernel_twoLevelVec_mem_pmlMechanismClass`
     gives the exact interior range, while
     `Papers.arxiv_2601_09498.balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff`
     constructs a balanced three-level mechanism in $\mathcal{M}(\varepsilon, c)$ achieving the
     Theorem 3 and Theorem 1 bound for all $N \ge 2$, $c \in (0, 1/N]$, and
     $0 \le \varepsilon < \log(2/(Nc))$.

5. **Prior Range, TV Factor `2 * δ`, and Bretagnolle--Huber Constant in Example 3 (`sections/fdiv.tex:60-97`, `arXiv:2601.09498v2`)**:
   - **Note**:
     (a) Membership of $P_{\theta_0} = [\frac{1}{4}-\delta, \frac{1}{4}+\delta, \frac{1}{4}, \frac{1}{4}]^\top$
     and $P_{\theta_1}$ in $\mathcal{Q}_{\mathrm{Fin}\,4}(c)$ (`sections/fdiv.tex:63`) requires
     $|\delta| \le \frac{1}{4} - c$ rather than $\delta \in (0, \frac{1}{4})$.
     (b) Because $\mathrm{TV}(P_{\theta_0} \Vert P_{\theta_1}) = 2|\delta|$, Corollary 1 yields
     factor $2\delta$ in `sections/fdiv.tex:68-77` (or factor $\delta$ when the perturbation is
     $\delta/2$).
     (c) Combining Le Cam's two-point method with Bretagnolle--Huber yields
     $R^\star \ge \frac{1 - \sqrt{1 - e^{-nB}}}{2} \ge \frac{1}{4}e^{-nB}$ rather than
     $\frac{1}{2}e^{-nB}$ (`sections/fdiv.tex:81-85`), and $R^\star \le \frac{1}{4}$ yields
     $n \ge \frac{\log(4/3)}{B}$ (`sections/fdiv.tex:87-94`).
   - **Counterexamples**: `Papers.arxiv_2601_09498.not_mem_priorRegion_minimaxPrior0_example`,
     `Papers.arxiv_2601_09498.example3_literal_kl_factor_counterexample`, and
     `Papers.arxiv_2601_09498.example3_literal_bh_const_counterexample`
     (`ApplicationsAndExamples.lean`).
   - **Repaired statements**: `Papers.arxiv_2601_09498.minimaxPrior0_mem_priorRegion`,
     `Papers.arxiv_2601_09498.minimaxPrior1_mem_priorRegion`,
     `Papers.arxiv_2601_09498.klDiv_pi_outputMarginal_minimaxPrior_half_le`,
     `Papers.arxiv_2601_09498.klDiv_pi_outputMarginal_minimaxPrior_le`,
     `Papers.arxiv_2601_09498.minimaxRisk_iid_private_sqrt_lower_bound`,
     `Papers.arxiv_2601_09498.minimaxRisk_iid_private_exp_lower_bound`,
     `Papers.arxiv_2601_09498.iInf_risk_iid_private_sqrt_lower_bound`,
     `Papers.arxiv_2601_09498.iInf_risk_iid_private_exp_lower_bound`, and
     `Papers.arxiv_2601_09498.sampleComplexity_iid_private_quarter_ge`.

**Definition convention for `maxTVContraction` at the boundary $c = 1 / N$**: In `PrivacyRegions.lean`,
`Papers.arxiv_2601_09498.maxTVContraction` is defined using the unrestricted contraction coefficient
`tvContraction K` rather than `tvContractionOn (priorRegion X c) K`. By Lemma 2
(`Papers.arxiv_2601_09498.maxTVContraction_eq_sSup_tvContractionOn_priorRegion`), this agrees
identically with Eq. (18) on $0 \le c < 1 / N$, while remaining non-degenerate at the boundary
$c = 1 / N$ (where $\mathcal{Q}_{\mathcal{X}}(1 / N)$ collapses to the singleton uniform
distribution), allowing Theorem 1, Theorem 3, and Remark 1 to hold uniformly at $c = 1 / N$.
