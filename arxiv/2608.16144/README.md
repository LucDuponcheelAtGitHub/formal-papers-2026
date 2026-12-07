# Central Limit Theorem in Rényi Divergence for Lattice Random Variables

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Zhen Fu and Jiange Li, *"Central limit theorem in
Rényi divergence for lattice random variables"* (`arXiv:2608.16144`, version dated 2026-10-22),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and verified strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper declarations live inside `namespace Papers.arxiv_2608_16144`.

## Formalization Notes

The formalization of Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for
lattice random variables"* (`Renyi_CLT.tex`, `arXiv:2608.16144`,
version dated 2026-10-22), identified the following four mathematical misstatements in the compiled
preprint. Each is formally refuted on canonical carriers under all standing assumptions and
amended in Lean 4 under standard Lean axioms.

1. **Section 2.1 (`Renyi_CLT.tex`, line 608) — Subcritical Rényi equivalence lower-bound factor**:
   - **Printed claim**: For `0 < α < β < 1`,
     $$
     \frac{\alpha}{1-\alpha}\frac{1-\beta}{1-\alpha} D_\beta(P \Vert Q) \le D_\alpha(P \Vert Q)
     \le D_\beta(P \Vert Q).
     $$
   - **Note**: Whenever `1 - α < β < 1`, the lower-bound prefactor satisfies
     `\frac{\alpha}{1-\alpha}\frac{1-\beta}{1-\alpha} > 1`, contradicting monotonicity
     `D_α(P ‖ Q) ≤ D_β(P ‖ Q)` for any pair with `0 < D_β(P ‖ Q) < ∞`.
   - **Formal counterexample**: `erratum_sec2_subcritical_renyi_factor_false` in
     [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean), taking `P = rademacherMeasure`,
     `Q = subcriticalSkewMeasure` (Bernoulli `(-1, 1)` with weights `1/4, 3/4`), `α = 3/4`,
     `β = 7/8` (where the printed prefactor equals `3/2 > 1`).
   - **Formalization**: `renyiDiv_ofReal_subcritical_equiv` in
     [DivergenceBridges.lean](Papers/arxiv_2608_16144/DivergenceBridges.lean) proves the valid lower-bound factor
     `((α / (1 - α)) * ((1 - β) / β))`.

2. **Section 2.1 (`Renyi_CLT.tex`, line 630) — Global inequality between `D_α` and relative Tsallis entropy `T_α`**:
   - **Printed claim**: After defining `T_α(P ‖ Q)` for all orders `α ∈ [0, ∞]`, line 630 states
     `D_α(P ‖ Q) ≤ T_α(P ‖ Q)` unconditionally.
   - **Note**: Because `log x ≤ x - 1` (`e^u - 1 ≥ u` reverses when multiplying/dividing by
     negative `α - 1`), `D_α(P ‖ Q) ≤ T_α(P ‖ Q)` holds for `1 ≤ α ≤ ∞`, whereas the reverse
     inequality `T_α(P ‖ Q) ≤ D_α(P ‖ Q)` holds for `0 ≤ α ≤ 1` and is strict whenever
     `0 < α < 1`, `P ≠ Q`, and `D_α(P ‖ Q) < ∞`.
   - **Formal counterexample**: `erratum_sec2_renyi_le_tsallis_subcritical_false` (from
     `tsallisRelEntropy_lt_renyiDiv_of_subcritical`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean), taking `α = 1/2`,
     `P = rademacherMeasure`, and `Q = subcriticalSkewMeasure`.
   - **Formalization**: `tsallisRelEntropy_le_renyiDiv` (`0 ≤ α ≤ 1`) and
     `renyiDiv_le_tsallisRelEntropy` (`1 ≤ α ≤ ∞`) in
     [DivergenceBridges.lean](Papers/arxiv_2608_16144/DivergenceBridges.lean).

3. **Section 3 (`lem:gaussian-moment-a`, `Renyi_CLT.tex`, lines 910 and 945) — Missing square on `h` in exponential error rate**:
   - **Printed claim**: Lemma `lem:gaussian-moment-a` (line 910) states
     `∑_{k ∈ ℤ} f(x_{n,k}) q_{n,k} = ∫ f(x) φ(x) dx + O(e^{-π^2 n / h})`, and the denominator
     at line 945 writes `1 - e^{-π^2 n / h}` (before correctly displaying `O(e^{-π^2 n / h^2})` at
     line 949).
   - **Note**: For general polynomials `f`, Poisson summation in `lem:gaussian-moment-a`
     gives the true decay rate `exp(-π^2 n / h^2)` (line 949), which is strictly slower than
     `exp(-π^2 n / h)` whenever `h > 1`. Even for the constant polynomial `f = 1`, whose sharp
     rate in `eq:gaussian-moment` / `eq:normalizing-const` is `exp(-2 π^2 n / h^2)`, decay is still
     strictly slower than `exp(-π^2 n / h)` whenever `h > 2`.
   - **Formal counterexample**: `erratum_sec3_gaussian_moment_bigO_false` in
     [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean) exhibits the standardized
     maximal-span-`5` (`a = 0`, `h = 5 > 2`) lattice measure `wideSpanMeasure` supported on
     `{-5, 0, 5}` with weights `(1/50, 24/25, 1/50)` and proves that even for `f = 1` the error
     is not `O(exp(-π^2 n / 5))`.
   - **Formalization**: `exists_abs_sum_eval_mul_quantizedGaussianWeight_sub_integral_le` in
     [GaussianMoments.lean](Papers/arxiv_2608_16144/GaussianMoments.lean) proves the repaired general-polynomial
     `O(exp(-π^2 n / h^2))` bound (with denominator `1 - exp(-π^2 n / h^2)`), while
     `abs_quantizedGaussianMassSum_sub_one_le` establishes the sharp `O(exp(-2 π^2 n / h^2))` rate
     for `f = 1`.

4. **Section 8.1 (`Renyi_CLT.tex`, line 1930, proof of `thm:main`) — Unlogged coefficients in the `D_α` expansion**:
   - **Printed step**: After writing `A_{n,α} = 1 + ∑ b_j n^{-j} + o(⋯)` in `(A_n to 1)` (line
     1924), line 1930 applies `log` to `A_{n,α}` and reuses the same bulk coefficients `b_j` inside
     `(α - 1)^{-1} ∑_{j=1}^{⌊s/2 - 1⌋} b_j n^{-j}` for `D_α(S_n ‖ Z_n)`.
   - **Note**: Expanding `log(1 + ∑_{r ≥ 1} b_r n^{-r})` gives new logarithmic coefficients
     `c_j` differing from `b_j` starting at `j = 2` whenever `b₁ ≠ 0` (e.g., `c_2 = b_2 - b_1^2 / 2`
     since `b₁ = (α(α-1)/12) γ_3^2`). Note that the theorem statement `thm:main` (lines 242–244)
     only asserts the existence of cumulant-polynomial coefficients `c_j`, which remains completely
     true.
   - **Formal counterexample**: `skewedBernoulliMeasure` (`{-1/√3, √3}` with weights `3/4, 1/4`,
     standardized with maximal span `4/√3`, finite `D_2`, and strict `2`-sub-Gaussianity) satisfies
     `bulkExpansionCoeff skewedBernoulliMeasure 2 1 = 2 / 9 ≠ 0`, and
     `erratum_sec8_unlogged_coeff_false` in
     [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean) proves that no sequence `A_n` with
     `b₁ ≠ 0` can have both `A_n = 1 + b₁ n^{-1} + b₂ n^{-2} + o(n^{-2})` and
     `log A_n = b₁ n^{-1} + b₂ n^{-2} + o(n^{-2})`.
   - **Formalization**: `renyiLogExpansionCoeff`, `renyiLogExpansionCoeff_two`, and
     `exists_mvPolynomial_cumulantLogExpansionCoeff` in
     [RenyiExpansionCoeffs.lean](Papers/arxiv_2608_16144/RenyiExpansionCoeffs.lean), together with
     `renyiDiv_asymptotic_expansion` in [FiniteOrderSufficiency.lean](Papers/arxiv_2608_16144/FiniteOrderSufficiency.lean)
     and `thm_main_expansion` in [FiniteOrderCLT.lean](Papers/arxiv_2608_16144/FiniteOrderCLT.lean), prove the exact
     expansion with logarithmic cumulant-polynomial coefficients.

## Source & Attribution

- **Title**: *Central limit theorem in Rényi divergence for lattice random variables*
- **Author(s)**: Zhen Fu, Jiange Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: <https://arxiv.org/abs/2608.16144> (`arXiv:2608.16144v2`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Main Results & Module Map

Entry point: [Papers/arxiv_2608_16144.lean](Papers/arxiv_2608_16144/) (re-exports all 23 modules).

### Paper Modules (`Papers/arxiv_2608_16144/`)

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2608_16144/Basic.lean) | Sec 1.3 | Lattice points `latticePoint`, span `latticeSpanN`, quantized Gaussian measure `quantizedGaussianMeasure`, normalized sums `normalizedSumLaw`, `renyiSumA`, `supRatioGamma` |
| [DivergenceBridges.lean](Papers/arxiv_2608_16144/DivergenceBridges.lean) | Sec 1.3, 2.1 | Bridges to `renyiDiv` / `maxDiv`, repaired subcritical order equivalence `renyiDiv_ofReal_subcritical_equiv`, `tsallisRelEntropy` comparisons and `tendsto_tsallisRelEntropy_zero_iff` |
| [GaussianMoments.lean](Papers/arxiv_2608_16144/GaussianMoments.lean) | Sec 3 | Scaled Poisson summation `poisson_summation_lattice`, `tendsto_quantizedGaussianMassSum_one`, `norm_sum_stdGaussianPDF_mul_cexp_sub_le`, repaired `lem:gaussian-moment-a`, `lem:gaussian-moment-tail` |
| [SubGaussian.lean](Papers/arxiv_2608_16144/SubGaussian.lean) | Sec 4 | `prop_subGaussian_a`, `prop_subGaussian_b`, `prop_subGaussian_large_t`, single-variable remarks `remark_subGaussian_*_single` |
| [EnhancedSubGaussian.lean](Papers/arxiv_2608_16144/EnhancedSubGaussian.lean) | Sec 5 | Discrete Gaussian smoothing `prop_Gaussian_smooth`, critical sub-Gaussianity `prop_subGaussian_critical`, global integrability `coro_integrability` |
| [ShiftedInversion.lean](Papers/arxiv_2608_16144/ShiftedInversion.lean) | Sec 6 | Entire characteristic function extension, periodicity `shiftedInvIntegrand_periodic`, horizontal contour shift, `sumMass_eq_shifted_fourier_integral` |
| [TailEstimates.lean](Papers/arxiv_2608_16144/TailEstimates.lean) | Sec 5, 6 | $\ell^\alpha \to \ell^\gamma$ contraction remark, moderate-and-large deviation bound `prop_moderate_large_deviation`, `coro_large_deviation` |
| [BulkTaylorSetup.lean](Papers/arxiv_2608_16144/BulkTaylorSetup.lean) | Sec 7 | Bulk truncation radius `bulkRadiusM`, `latticeBulkSum`, `bulkExpansionCoeff`, partition Taylor combinatorics |
| [BulkExpansion.lean](Papers/arxiv_2608_16144/BulkExpansion.lean) | Sec 7 | Bulk asymptotic expansion `prop_bulk_expansion` using lattice Edgeworth local limit theorem |
| [RenyiExpansionCoeffs.lean](Papers/arxiv_2608_16144/RenyiExpansionCoeffs.lean) | Sec 1.2, 8.1 | Cumulant-indexed bulk and logarithmic expansion coefficients `cumulantBulkExpansionCoeff`, `renyiLogExpansionCoeff`, multivariate cumulant-polynomiality |
| [FiniteOrderSummability.lean](Papers/arxiv_2608_16144/FiniteOrderSummability.lean) | Sec 8.1 | Eventual `renyiSumA` summability and finiteness `eventually_summable_and_renyiDiv_lt_top_of_subGaussian`, tilted-MGF series bounds |
| [FiniteOrderTailBounds.lean](Papers/arxiv_2608_16144/FiniteOrderTailBounds.lean) | Sec 8.1 | Local tilted-MGF quadratic bound, moderate lattice cardinality bound, discrete Gaussian zone-$I_3$ tail bounds |
| [FiniteOrderTailDecay.lean](Papers/arxiv_2608_16144/FiniteOrderTailDecay.lean) | Sec 8.1 | Three-zone lower/upper tail Rényi decay `tendsto_lower_tail_renyi_zero`, `tendsto_upper_tail_renyi_zero`, `renyiSumA_asymptotic_expansion`, `tendsto_renyiSumA_one` |
| [FiniteOrderSufficiency.lean](Papers/arxiv_2608_16144/FiniteOrderSufficiency.lean) | Sec 1.2, 8.1 | Logarithmic expansion `renyiDiv_asymptotic_expansion` and finite-order sufficiency `tendsto_renyiDiv_normalizedSumLaw_zero_of_subGaussian` |
| [FiniteOrderCLT.lean](Papers/arxiv_2608_16144/FiniteOrderCLT.lean) | Sec 1.2, 8.2 | Necessity via Aldaz Hölder stability `strict_subGaussian_of_tendsto_renyiDiv_zero`, full finite-order CLT `thm_main`, `thm_main_expansion`, Tsallis CLT `thm_main_tsallis` |
| [LaplaceEstimates.lean](Papers/arxiv_2608_16144/LaplaceEstimates.lean) | Sec 1.2, 9 | Laplace defect `laplaceDefectA`, `(SG)`, `(C)`, `(C1)`, `(C2)`, `(US)`, `lem:entire-mgf`, `lem:A-bound`, `condC_iff_condC1_and_condC2`, `norm_tilted_charFun_sub_gaussian_le` |
| [RatioAsymptotics.lean](Papers/arxiv_2608_16144/RatioAsymptotics.lean) | Sec 1.2, 10, 11 | Sub-Gaussian $\Gamma_n$ finiteness, shifted saddle-point asymptotics `lem_pq_ratio`, `prop_uniform_integral_estimate`, lower-bound test lemma `lem_test` |
| [InfiniteOrderCLT.lean](Papers/arxiv_2608_16144/InfiniteOrderCLT.lean) | Sec 1.2, 12 | Infinite-order characterization `thm_main1`, `thm_main1_renyiDiv_top`, relative Tsallis CLT `thm_main1_tsallis_top`, universal $\log 2$ divergence gap |
| [SublatticeConcentration.lean](Papers/arxiv_2608_16144/SublatticeConcentration.lean) | Sec 10.4 | Discrete Gaussian sublattice bound `tsum_stdGaussianPDF_mul_delta_le` and concentration gap `rem_explanation_concentration` |
| [ObstructionDist.lean](Papers/arxiv_2608_16144/ObstructionDist.lean) | Sec 12.1, 12.2 | Counterexample distribution `obstructionMeasure`, zero mean, unit variance, maximal span `1`, peak decomposition |
| [ObstructionAnalytic.lean](Papers/arxiv_2608_16144/ObstructionAnalytic.lean) | Sec 12.2, 12.3 | Verification of `CondSG`, zero-locus characterization of `laplaceDefectA`, strong curvature `CondC` |
| [ObstructionTheorem.lean](Papers/arxiv_2608_16144/ObstructionTheorem.lean) | Sec 1.2, 12.4, 12.5 | Failure of uniform separation `not_condUS_obstructionMeasure`, Stirling $\log 2$ lower bound, full `thm_obstruction` |
| [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean) | Sec 1.2, 2.1, 3, 8.1 | Joint Rademacher non-vacuity witness `rademacher_joint_nonvacuity_witness` and formal counterexamples for all four formalization notes |

### Shared `PaperLib` Infrastructure Used

* `PaperLib.InformationTheory.Renyi.Divergence` (`InformationTheory.renyiDiv`, `maxDiv`)
* `PaperLib.InformationTheory.Renyi.Monotonicity` (data-processing and order monotonicity of `renyiDiv`)
* `PaperLib.Analysis.LatticeFourier.SequenceCircle` (Plancherel and Hausdorff–Young on $a + h\mathbb{Z}$)
* `PaperLib.MeasureTheory.Integral.HolderStability` (Aldaz quantitative and sequential Hölder stability `MeasureTheory.tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int`)
* `PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.{Cumulants,Edgeworth,FourierApproximation,LocalLimit,LogCharacteristic}` (`IsLatticeLaw`, `IsMaximalLatticeSpan`, `measureMomentCumulant`, `edgeworthPoly`, `edgeworthDensity`, lattice Edgeworth local limit theorem)

## Scope

* Every compiled definition, lemma, proposition, theorem, corollary, and remark from
  `Renyi_CLT.tex` (up to `\end{document}` at line 3146) is formalized
  inside `namespace Papers.arxiv_2608_16144`.
* Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  no external axioms or `megatheorem`s.
* Four minor mathematical inaccuracies found in `arXiv:2608.16144` during formalization are
  documented and explicitly refuted/repaired in `## Formalization Notes` and
  [ErrataCounterexamples.lean](Papers/arxiv_2608_16144/ErrataCounterexamples.lean).
