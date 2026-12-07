# Formalization of *Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO Networks*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO Networks*
- **Author(s)**: Zehua Li, Raviraj Adve, Israfil Bahceci, Yahia Ahmed
- **Copyright**: Copyright © 2026 Zehua Li, Raviraj Adve, Israfil Bahceci, Yahia Ahmed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04776 (`arXiv:2610.04776v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: Compiled LaTeX source `GC2026_FINAL_Oct2.tex` (`arXiv:2610.04776v1`).
- **Scope**: Formalizes all mathematical definitions, constructions, intermediate lemmas, theorems, corollaries, and proofs across Sections 2–5 and Appendices A–B (with the locally repairable statement discrepancies documented and counterexample-verified in [Formalization Notes](#formalization-notes)). In Section 5 ("Numerical Results and Discussions"), the compiled figures are empirical Monte Carlo simulation plots; the mathematical definitions of all clustering benchmarks (`betaFixedCluster`, `localDECluster`, `localInstCluster`, `instOptimalCluster`, `optimalDECluster`), their structural dominance theorems, and a concrete strict-subset optimality witness (`exists_strict_subset_optimal_witness`) are formalized in [`OptimalClustering.lean`](Papers/arxiv_2610_04776/OptimalClustering.lean).

## Module Architecture

### Paper Modules (`Papers.arxiv_2610_04776`)

- [`../arxiv_2610_04776.lean`](Papers/arxiv_2610_04776/): Top-level umbrella module re-exporting all submodules below.
- [`SystemModel.lean`](Papers/arxiv_2610_04776/SystemModel.lean): Section 2 ("System Model") and Section 3 deterministic-equivalent definitions.
  - Channel decomposition (`estimatedChannel`, `channelError`, `accessChannel`), received and compressed signals (`receivedSignal`, `compressedSignal`), and cluster vector/matrix concatenation (`clusterVec`, `clusterBlockDiag`).
  - Instantaneous combining, effective noise, interference, SIQNR, and rate (`estimateSymbol`, `effectiveNoise`, `interference`, `siqnr`, `achievableRate`).
  - Gaussian test-channel quantization model (`perAntennaReceivedVar`, `fronthaulAntennaRate`, `distortionFactor`, `distortionVar`, `fronthaulAntennaRate_eq_iff`, `diagonalGainMatrix`, `distortionCov`, `distortionCov_eq_diagonal`).
  - Proper complex Gaussian channel laws (`hasLaw_estimatedChannel`, `hasLaw_clusterNormalizedAndEstimatedChannel`), joint witness (`exists_systemModel_witness`), and repaired deterministic equivalents (`sgnlDE`, `nsDE`, `impfDE`, `intfDE`, `qn1DE`–`qn4DE`, `siqnrDE`, `rateDE`).
- [`HadamardQuarticDE.lean`](Papers/arxiv_2610_04776/HadamardQuarticDE.lean): Section 3 Lemma 2 and Appendix A.
  - Algebraic quartic Hadamard reduction (`sandwiched_quartic_hadamard_eq_vecMulVec`, `quartic_hadamard_eq_vecMulVec`, `hadamard_quartic_sub_trace_eq`) linking Lemma 2 and `QN_{4,u}`.
  - Proper complex Gaussian 4th/8th-moment kurtosis (`integral_norm_pow_four_sub_two_diag_sq_sq`), Cauchy–Schwarz `L²` variance bound without coordinate independence (`integral_hadamard_quartic_gap_sq_le_of_opNorm`), Chebyshev + Borel–Cantelli convergence (`tendsto_ae_hadamard_quartic_sub_trace_of_rate`, `tendsto_ae_hadamard_quartic_sub_trace`), and witness (`exists_hadamard_quartic_witness`).
- [`AsymptoticConcentration.lean`](Papers/arxiv_2610_04776/AsymptoticConcentration.lean): Section 3 MRC decomposition and matrix/Gaussian concentration tools.
  - Normalized MRC channels and exact SIQNR ratio identity (`mrcNormalizedChannel`, `mrcEstimatedChannel`, `sgnlStoch`–`qn4Stoch`, `siqnr_mrc_eq_stochasticRatio`).
  - Operator/Frobenius norm bounds (`l2_opNorm_le_frobenius`, `clusterBlockDiag_l2_opNorm_le`, `frobenius_mul_le_l2_opNorm_mul_frobenius`) and Gaussian quadratic/multi-user concentration (`quadForm_centered_moments`, `multiUserSum_fluctuation_pow_four_le`).
- [`AsymptoticDE.lean`](Papers/arxiv_2610_04776/AsymptoticDE.lean): Single-snapshot `L⁴`/`L²` concentration bounds for all eight MRC SIQNR components (`sgnl_fluctuation_l2`, `ns_fluctuation_bounds`, `impf_fluctuation_bounds`, `intf_fluctuation_bounds`, `qn1_fluctuation_bounds`–`qn4_fluctuation_bounds`, and `mrc_num_den_l2_bounds`).
- [`AsymptoticDEConvergence.lean`](Papers/arxiv_2610_04776/AsymptoticDEConvergence.lean): Almost-sure Section 3 convergence (`tendsto_ae_mrc_components_sub_de`, `tendsto_ae_siqnr_sub_siqnrDE`, `tendsto_ae_achievableRate_sub_rateDE`) via Borel–Cantelli.
- [`AsymptoticRateConvergence.lean`](Papers/arxiv_2610_04776/AsymptoticRateConvergence.lean): Integrability of `R_u` and expected-rate convergence `E[R_u] - R_u^o → 0` (`tendsto_integral_achievableRate_sub_rateDE`), rate-distortion fronthaul specialization under `0 < Lmin ≤ L_r / M` (`compression_distortionFactor_le`, `tendsto_ae_and_integral_rateDE_of_fronthaulRate`), and joint non-vacuity witness (`exists_asymptoticDE_witness`).
- [`OptimalClustering.lean`](Papers/arxiv_2610_04776/OptimalClustering.lean): Section 4, Appendix B, and Section 5 clustering benchmarks.
  - AWGN spatially uncorrelated specialization (`clusterCoeffA`, `clusterCoeffB`, `deSiqnrObjective`, `siqnrDE_awgn_uncorrelated_eq`).
  - Theorem 1 and Appendix B proof (`boxQuadRatio`, `ratioSortingPerm`, `optimalPrefixIndex`, `greedy_linear_den_le`, `window_quadOverLin_le_max`, `theorem1_boxQuadRatio_global_opt`).
  - Convexity on the nonnegative orthant and extreme-point optimality for `(P2)` and `(P1)` (`convexOn_boxQuadRatio`, `extremePoints_unitCube`, `optimalCluster`, `optimalClustering_global_P2`, `optimalClustering_global_P1`).
  - Section 5 benchmark definitions (`betaFixedCluster`, `localDECluster`, `localInstCluster`, `instOptimalCluster`, `optimalDECluster`), dominance inequalities, rate optimality (`rateDE_optimalDECluster_ge`), and concrete 3-AP 2-UE strict-subset witness (`exists_strict_subset_optimal_witness`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2610_04776/ErrataCounterexamples.lean): Standard-Lean-axioms counterexamples and discrepancy witnesses (`eq457_unrepaired_neq_sgnlDE`, `eq457_asymptotic_sgnl_witness`, `eq503_unrepaired_neq_qn4DE`, `qn4DE_eq_card_mul_singleApTerm_of_const`, `lemma1_fails_without_higher_moments`, `lemma2_fails_without_higher_moments`, `lemma2_rademacher_scaled_gap`).

### Supporting Random-Matrix Modules (`PaperLib.Probability.RandomMatrix`)

- [`../../PaperLib/Probability/RandomMatrix/QuadFormMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/QuadFormMoment.lean): Algebraic fourth-moment centered trace expansion and diagonal/off-diagonal bounds for quadratic forms `Xᴴ A X`.
- [`../../PaperLib/Probability/RandomMatrix/QuadraticFormTrace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/QuadraticFormTrace.lean): Random-matrix fourth-moment Hanson–Wright bounds, Borel–Cantelli almost-sure trace convergence (`ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace`), circularly symmetric complex Gaussian 4th/8th moments and coordinate independence (`ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian`), and missing-moment sharpness counterexample (`ProbabilityTheory.exists_missing_moment_trace_lemma_counterexample`).

## Formalization Notes

Four locally repairable statement discrepancies in `GC2026_FINAL_Oct2.tex` (`arXiv:2610.04776v1`) are documented below and accompanied by verified counterexamples:
1. Omitted transmit power factor $p_u$ in $\mathsf{Sgnl}_u^o$ (Section 3, Eq. (15); line 457).
2. Omitted cluster sum $\sum_{r \in \mathcal{C}_u}$ in $\mathsf{QN}_{4,u}^o$ (Section 3, Eq. (22); lines 502–505).
3. Omitted higher-moment hypotheses in Lemma 1 (Section 3, Eq. (12); lines 426–432).
4. Omitted circular complex-Gaussian / higher-moment hypotheses in Lemma 2 (Section 3, Eq. (13); lines 436–444) and Appendix A (lines 735–769).

All line numbers below refer to the compiled source `GC2026_FINAL_Oct2.tex` of Zehua Li, Raviraj Adve, Israfil Bahceci, and Yahia Ahmed, *Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO Networks* (`arXiv:2610.04776v1`). Each mathematical discrepancy below is locally repairable, does not affect downstream results once repaired, and is accompanied by a verified counterexample in `Papers/arxiv_2610_04776/ErrataCounterexamples.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Transmit Power Factor $p_u$ in $\mathsf{Sgnl}_u^o$ (Section 3, Eq. (15); `GC2026_FINAL_Oct2.tex:457`)

- **Compiled statement**: Immediately after defining $\mathsf{Sgnl}_u = p_u \lvert \mathbf{b}_{\mathcal{C}_u u}^{\mathsf{H}} \mathbf{b}_{\mathcal{C}_u u} \rvert^2$ (`GC2026_FINAL_Oct2.tex:456`), the deterministic equivalent in Eq. (15) (`GC2026_FINAL_Oct2.tex:457`) is written as
  $$\frac{1}{M_u^2} \Bigl(\sum_{r \in \mathcal{C}_u} \mathrm{tr}\,\mathbf{\Psi}_{ru}\Bigr)^2 = \mathsf{Sgnl}_u^o,$$
  omitting the transmit power factor $p_u$.
- **Consistency check**: Section 4 (Eq. (23), `GC2026_FINAL_Oct2.tex:532`) carries the leading factor $p_u$ in the numerator of $f_u(\mathcal{S}_u)$.
- **Repair formalized**: `Papers.arxiv_2610_04776.sgnlDE` includes `p u`:
  $$\mathsf{Sgnl}_u^o = \frac{p_u}{M_u^2} \Bigl(\sum_{r \in \mathcal{C}_u} \mathrm{Re}(\mathrm{tr}\,\mathbf{\Psi}_{ru})\Bigr)^2.$$
- **Verified counterexamples**:
  - `Papers.arxiv_2610_04776.eq457_unrepaired_neq_sgnlDE` (`M = 2`, 1 AP, $\mathbf{\Psi} = \mathbf{I}_2$, $p_u = 4$, giving unrepaired $1 \neq 4 = \mathsf{Sgnl}_u^o$).
  - `Papers.arxiv_2610_04776.eq457_asymptotic_sgnl_witness` (proper complex Gaussian channels with $p_u = 4$ converge almost surely to $4$, not to $1$).

### 2. Missing Cluster Summation $\sum_{r \in \mathcal{C}_u}$ in $\mathsf{QN}_{4,u}^o$ (Section 3, Eq. (22); `GC2026_FINAL_Oct2.tex:502–505`)

- **Compiled statement**: Lines 497–501 define $\mathsf{QN}_{4,u} = p_u \mathbf{b}_{\mathcal{C}_u, u}^{\mathsf{H}} (\mathbf{K}_{\mathcal{C}_u}^{\mathfrak{D}} \odot (\mathbf{b}_{\mathcal{C}_u, u}\mathbf{b}_{\mathcal{C}_u, u}^{\mathsf{H}}))\mathbf{b}_{\mathcal{C}_u, u}$ across all APs $r \in \mathcal{C}_u$, whereas Eq. (22) (`GC2026_FINAL_Oct2.tex:502–505`) omits the summation over $r \in \mathcal{C}_u$ and writes
  $$\frac{2 p_u}{M_u^2}\,\mathrm{tr}\,\mathbf{\Psi}_{ru} (\mathbf{K}_r^{\mathfrak{D}} \odot \mathbf{\Psi}_{ru}) = \mathsf{QN}_{4,u}^o$$
  with a free AP index $r$.
- **Consistency check**: In Section 4 (Eq. (25), `GC2026_FINAL_Oct2.tex:537`), the self-quantization contribution $p_u \kappa_r (2 - \tau^2) \beta_{ru}^2$ combines $\mathsf{QN}_{2,u}^o$ ($u' = u$) and $\mathsf{QN}_{4,u}^o$ summed over all APs $r \in \mathcal{C}_u$.
- **Repair formalized**: `Papers.arxiv_2610_04776.qn4DE` sums over `r ∈ C`:
  $$\mathsf{QN}_{4,u}^o = \frac{2 p_u}{M_u^2} \sum_{r \in \mathcal{C}_u} \mathrm{Re}\bigl(\mathrm{tr}(\mathbf{\Psi}_{ru} (\mathbf{K}_r^{\mathfrak{D}} \odot \mathbf{\Psi}_{ru}))\bigr).$$
- **Verified counterexamples**:
  - `Papers.arxiv_2610_04776.eq503_unrepaired_neq_qn4DE` (2 APs, $M = 2$, $p_u = 1$, $\kappa_r = 1$, $\mathbf{\Psi}_{ru} = \mathbf{I}_2$, giving `qn4DE = 1 / 2` versus single-AP term `1 / 4`).
  - `Papers.arxiv_2610_04776.qn4DE_eq_card_mul_singleApTerm_of_const` (exact factor $|\mathcal{C}_u|$ gap for spatially uniform parameters).

### 3. Omitted Higher-Moment Hypotheses in Lemma 1 (`GC2026_FINAL_Oct2.tex:426–432`)

- **Compiled statement**: Lemma 1 (Eq. (12)) assumes only that $\mathbf{A}_N$ is independent of $\mathbf{x}_N$ with uniformly bounded spectral norm and that $\mathbf{x}_N$ has i.i.d. entries of zero mean and variance $1/N$, omitting higher-moment hypotheses used by the cited trace lemma of Wagner et al. (2012) (which requires finite higher moments such as $L^4$ or bounded fourth-moment decay).
- **Discrepancy**: Second-moment hypotheses alone do not imply $\mathbf{x}_N^{\mathsf{H}}\mathbf{A}_N\mathbf{x}_N - \frac{1}{N}\mathrm{tr}\,\mathbf{A}_N \to 0$ almost surely, even when $\mathbf{A}_N = \mathbf{I}_N$ and the entries of $\mathbf{x}_N$ are independent, centered, and of variance $1/N$.
- **Repair formalized**: `PaperLib/Probability/RandomMatrix/QuadraticFormTrace.lean` establishes the general random-matrix trace lemma under fourth-moment (`L⁴` / `MemLp ... 4`) bounds and specializes it to proper complex Gaussian vectors $\mathcal{CN}(\mathbf{0}, N^{-1}\mathbf{I}_N)$ (used in Section 3, `GC2026_FINAL_Oct2.tex:422`).
- **Verified counterexample**: `Papers.arxiv_2610_04776.lemma1_fails_without_higher_moments` (row-wise i.i.d. $\{-1, 0, 1\}$ array with probabilities $\frac{1}{2(n+1)}, 1 - \frac{1}{n+1}, \frac{1}{2(n+1)}$, strengthening `ProbabilityTheory.exists_missing_moment_trace_lemma_counterexample` with `IdentDistrib`).

### 4. Omitted Circular Complex-Gaussian / Higher-Moment Hypotheses in Lemma 2 (`GC2026_FINAL_Oct2.tex:436–444`)

- **Compiled statement**: Lemma 2 (Eq. (13)) reads "Let $N$ and $\mathbf{x}_N$ be as in Lemma 1", inheriting only zero mean, variance $1/N$, and i.i.d. entries. However, Appendix A (`GC2026_FINAL_Oct2.tex:736–740`) computes $\mathbb{E}[|b_i|^4] = 2 d_i^2$ and $\mathbb{E}[|b_i|^8] = 24 d_i^4$, which require circularly symmetric complex-Gaussian kurtosis rather than arbitrary zero-mean variance-$1/N$ entries.
- **Discrepancy**:
  1. Without higher-moment control, the quartic trace fluctuation diverges infinitely often with probability $1$ even for $\mathbf{A}_N^{\mathfrak{D}} = \mathbf{B}_N = \mathbf{I}_N$.
  2. Even when all moments are finite (e.g., real i.i.d. Rademacher entries $\pm N^{-1/2}$), $\mathbb{E}[|x_i|^4] = N^{-2}$ rather than $2N^{-2}$, yielding a persistent deterministic scaled gap $N \Delta_N = -1 \neq 0$.
- **Repair formalized**: `Papers/arxiv_2610_04776/HadamardQuarticDE.lean` proves Lemma 2 under $\mathbf{x}_N \sim \mathcal{CN}(\mathbf{0}, N^{-1}\mathbf{I}_N)$ (matching `GC2026_FINAL_Oct2.tex:422`) and summable inverse-square schedules $\sum_n N_n^{-2} < \infty$ (matching `GC2026_FINAL_Oct2.tex:760–764`).
- **Verified counterexamples**:
  - `Papers.arxiv_2610_04776.lemma2_fails_without_higher_moments` (sparse $\pm\sqrt{n+1}$ array failing almost-sure convergence).
  - `Papers.arxiv_2610_04776.lemma2_rademacher_scaled_gap` (bounded Rademacher array with persistent scaled discrepancy $((n+1) : \mathbb{C}) \Delta_n = -1$).

### 5. Minor Notational Notes (Formalized with Intended Symbols)

- `GC2026_FINAL_Oct2.tex:428`: Prints lowercase $\mathbf{A}_n$ for $\mathbf{A}_N$.
- `GC2026_FINAL_Oct2.tex:497–501`: Prints comma subscript $\mathbf{b}_{\mathcal{C}_u, u}$ for $\mathbf{b}_{\mathcal{C}_u u}$.
- `GC2026_FINAL_Oct2.tex:518`: Prints $\beta_{rt}$ in $\mathbf{\Psi}_{ru} = (1-\tau^2)\beta_{rt}\mathbf{I}_M$ and $\tilde{\mathbf{\Psi}}_{ru} = \tau^2\beta_{rt}\mathbf{I}_M$ where Eqs. (24)–(25) (`GC2026_FINAL_Oct2.tex:535–539`) use $\beta_{ru}$; the formalization uses $\beta_{ru}$.
- `GC2026_FINAL_Oct2.tex:628`: In `Local$\gamma$-Fixed`, prints $\gamma_{u|r} = \gamma_r|_{\mathcal{C}_u = \{r\}}$ where $\gamma_u|_{\mathcal{C}_u = \{r\}}$ is intended; `localInstCluster` uses `siqnr {r} ... u`.
- `GC2026_FINAL_Oct2.tex:816`: In Appendix B, prints $U^* = A_{k^*}^2$ where the optimal transformed sum $U = \sum_r x_r$ (lines 777, 800, 812) is $U^* = A_{k^*}$ (producing optimal value $A_{k^*}^2 / B_{k^*}$); `theorem1_boxQuadRatio_global_opt` formalizes the intended sum $A_{k^*}$ and proves global optimality.
