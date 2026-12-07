# Probabilistic GC-Constraints for Composite DNA

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh**, *"Probabilistic GC-Constraints for Composite DNA"*, `arXiv:2610.09998v1`.

## Formalization Notes

### 1. Corollary 18 (Appendix B, Eqs. (14)–(15)): Degenerate Case $0 < \alpha = \beta < 1$

#### Statement in Source (`arXiv:2610.09998v1`)

Corollary 18 (Appendix B, Eqs. (14)–(15)) assumes only $k \ge 2$ and $\alpha \le \beta$ (with $\alpha, \beta \in [0, 1]$ from Definition 3) and asserts that for $\epsilon = 0$:
$$
C_{\mathrm{global\text{-}GC}}(0) = \max_{p_0 \ge 1 - \beta,\; p_k \ge \alpha,\; p_0 + p_k \le 1} G(p_0, p_k).
$$
Its proof invokes Theorem 13, whose statement explicitly includes the proviso that the allowed type set $\mathcal{P}_\epsilon$ is nonempty and the limit as $n \to \infty$ exists.

#### Obstruction

When $\alpha = \beta \in (0, 1)$, the deterministic conditions $t_k \ge n \alpha$ and $t_0 \ge n (1 - \beta) = n (1 - \alpha)$ together with $t_0 + t_k \le n$ force $t_k = n \alpha$ and $t_0 = n (1 - \alpha)$ to be exact integers. Whenever $n \alpha \notin \mathbb{Z}$, no composition type of length $n$ satisfies both inequalities, so $\mathcal{P}_0 = \emptyset$ and $\mathcal{V}_{\mathrm{global\text{-}GC}}(n) = \emptyset$.

In particular, at $\alpha = \beta = 1/2$ (for every $k \ge 2$):
- For every odd strand length $n = 2m + 1$, the allowed type set and valid codebook are empty, whereas for every even length $n = 2m$ the allowed type set is nonempty. Hence the limit $\lim_{n \to \infty} \frac{1}{n} \log_2 |\mathcal{V}_{\mathrm{global\text{-}GC}}(n)|$ over all $n \in \mathbb{N}$ does not exist (and does not converge to $G(1/2, 1/2) = 1 + \log_2(k + 1) > 1$).

#### Formalized Counterexample and Non-Vacuity Witnesses

In `Papers/arxiv_2610_09998/DeterministicCapacity.lean` (under standard Lean axioms):
- `Papers.arxiv_2610_09998.allowedTypeSet_zero_empty_of_half_odd`: for $k > 0$ and all $m \in \mathbb{N}$, $\mathcal{P}_0 = \emptyset$ at length $n = 2m + 1$ and $\alpha = \beta = 1/2$.
- `Papers.arxiv_2610_09998.validGlobalGCSeqs_zero_empty_of_half_odd`: for $k > 0$ and all $m \in \mathbb{N}$, $\mathcal{V}_{\mathrm{global\text{-}GC}}(2m + 1) = \emptyset$ at $\alpha = \beta = 1/2$, $\epsilon = 0$.
- `Papers.arxiv_2610_09998.allowedTypeSet_zero_nonempty_of_half_even`: for $k > 0$ and all $m \in \mathbb{N}$, $\mathcal{P}_0$ is nonempty at even length $n = 2m$ (confirming parity oscillation rather than vacuity).
- `Papers.arxiv_2610_09998.not_hasConstrainedCapacity_det_half`: for every $k \ge 2$, `HasConstrainedCapacity` fails at $\alpha = \beta = 1/2$, $\epsilon = 0$ with target value $G(1/2, 1/2)$.

#### Adjusted formulation

Assuming $k \ge 2$, $0 \le \alpha \le \beta \le 1$, and the non-degeneracy condition $\alpha < \beta \lor \alpha = 0 \lor \beta = 1$ (which excludes precisely the parity-sensitive interior diagonal $0 < \alpha = \beta < 1$ while retaining both endpoints $\alpha = \beta = 0$ and $\alpha = \beta = 1$ as well as all non-degenerate intervals $\alpha < \beta$), $\mathcal{P}_0$ is eventually nonempty and the full limit holds:
- `Papers.arxiv_2610_09998.tendsto_det_global_capacity`
- `Papers.arxiv_2610_09998.tendsto_det_global_capacity_eq_boundary`
- `Papers.arxiv_2610_09998.globalGCCapacity_zero_eq_boundary`
- `Papers.arxiv_2610_09998.tendsto_det_global_capacity_four_benchmark` (instantiation at $k = 4, \alpha = 0.4, \beta = 0.6$).

(Note: the finite-dimensional optimization identity `Papers.arxiv_2610_09998.sSup_detGlobalObjective_eq_boundary` holds for all $0 \le \alpha \le \beta \le 1$ without needing the non-degeneracy side condition.)

## Source & Attribution

- **Title**: Probabilistic GC-Constraints for Composite DNA
- **Authors**: Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh (School of Computation, Information and Technology, Technical University of Munich, Germany)
- **Copyright**: Copyright © 2026 Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2610.09998 (`arXiv:2610.09998v1`, submitted October 7, 2026, updated October 8, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_09998.lean` and `Papers/arxiv_2610_09998/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2610.09998v1` by translating the paper's mathematical definitions, statements, proofs, and worked examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, proposition, theorem, corollary, remark, algorithm, and worked example in `arXiv:2610.09998v1` (Sections I–IV and Appendices A–C) is formalized inside `namespace Papers.arxiv_2610_09998` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Minor boundary-case formalization note**: Appendix B, Corollary 18 (Eqs. (14)–(15)) states the deterministic ($\epsilon = 0$) global GC capacity limit under `α ≤ β`, which fails when `0 < α = β < 1` because `n α` and `n (1 - α)` are not both integers for all `n` (e.g., at `α = β = 1/2`, every odd strand length `n = 2m + 1` has empty allowed type set $\mathcal{P}_0 = \emptyset$). We prove both the counterexample (`Papers.arxiv_2610_09998.allowedTypeSet_zero_empty_of_half_odd`, `Papers.arxiv_2610_09998.validGlobalGCSeqs_zero_empty_of_half_odd`, `Papers.arxiv_2610_09998.not_hasConstrainedCapacity_det_half`) and the adjusted formulation (`Papers.arxiv_2610_09998.tendsto_det_global_capacity`, `Papers.arxiv_2610_09998.tendsto_det_global_capacity_eq_boundary`) under `0 ≤ α ≤ β ≤ 1` with `α < β ∨ α = 0 ∨ β = 1`. See [Formalization Notes](#formalization-notes).
- **Numerical simulation plots**: Figures 2 and 3 and the floating-point decimal approximations in Remark 16 (`0.629, 0.770, 0.674, 0.678, 0.839`) and after Corollary 18 (`≈ 4.31 bits, 84%`) are empirical/numerical illustrations; the underlying exact algebraic, combinatorial, and Perron-root characterizations (including the exact `1/16` minimum violation threshold for `k = 4, w = 5, α = 0.4, β = 0.6` and the exact coincidence of `ε = 0.05` with `ε = 0`) are proved symbolically.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2610.09998v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2610_09998`) |
|:--- |:--- |:--- |
| Section II.A: Definition 1 (Composite DNA Symbol & empirical distribution) | `Papers/arxiv_2610_09998/Defs.lean` | `InformationTheory.Coding.Nucleotide` (`PaperLib.InformationTheory.Coding.DNACode.Basic`), `CompositeSymbol`, `CompositeSymbol.empiricalProb`, `CompositeSymbol.empiricalPMF`, `compositeAlphabet`, `card_compositeAlphabet`, `card_compositeSymbol` |
| Section II.A: Definition 2 (Probability-Mass Binning) & Eq. (1) | `Papers/arxiv_2610_09998/Defs.lean` | `CompositeSymbol.gcCount`, `CompositeSymbol.binIndex`, `CompositeSymbol.gcProb`, `CompositeSymbol.gcProbUnit`, `binProbUnit`, `probabilityBin`, `card_probabilityBin`, `sum_card_probabilityBin` |
| Section II.B: Eqs. (2)–(3) & Definition 3 (Deterministic GC Constraint) | `Papers/arxiv_2610_09998/Defs.lean` | `CompositeSymbol.indMin`, `CompositeSymbol.indMax`, `CompliesDetGC`, `subwindow`, `CompliesWindowDetGC`, `DetBin` |
| Section II.B: Definition 5 ($\epsilon$-Probabilistic GC Constraint) & Eq. (4) | `Papers/arxiv_2610_09998/Defs.lean` | `gcCountMeasure`, `binGCCountMeasure`, `gcViolationProb`, `binGCViolationProb`, `CompliesProbGC`, `CompliesWindowProbGC` |
| Section II.B: Remark 6 (Reduction to Deterministic Case at $\epsilon = 0$) & Example 4 | `Papers/arxiv_2610_09998/DeterministicReduction.lean` | `compliesProbGC_zero_iff_compliesDetGC`, `compliesWindowProbGC_zero_iff_compliesWindowDetGC`, `example4Seq`, `sum_indMin_example4Seq`, `sum_indMax_example4Seq`, `not_compliesDetGC_example4Seq`, `gcViolationProb_example4Seq`, `complianceProb_example4Seq`, `compliesProbGC_example4Seq` |
| Section III.A & App. A: Definition 7 (Sequence Type), Proposition 8 (Exact PMF via Convolution), Proposition 9 (Type-Dependent Compliance) | `Papers/arxiv_2610_09998/Types.lean` | `seqType`, `IsCompositionType`, `compositionTypes`, `card_compositionTypes_le`, `typeClass`, `pmfConv`, `typeBinomialMeasure`, `typeGCCountMeasure`, `typeGCPMF`, `gcCountMeasure_eq_typeGCCountMeasure`, `gcCountMeasure_real_singleton_eq_typeGCPMF`, `typeGCViolationProb`, `compliesProbGC_iff_of_mem_typeClass` |
| Section III.A: Definition 10 (Allowed Type Set) & Eq. (5) | `Papers/arxiv_2610_09998/TypeCardinality.lean` | `allowedTypeSet`, `validGlobalGCSeqs`, `validGlobalGCSeqs_eq_biUnion_typeClass`, `card_validGlobalGCSeqs`, `mem_allowedTypeSet_zero_iff` |
| Section III.A & App. A: Proposition 11 (Type-Class Cardinality) & Eq. (6), Definition 12 (Constrained Capacity) & Eq. (7) | `Papers/arxiv_2610_09998/TypeCardinality.lean` | `card_typeClass_eq_multinomial_mul_prod`, `card_typeClass`, `cast_card_typeClass`, `HasConstrainedCapacity`, `constrainedCapacity`, `globalGCCapacity` |
| Section III.B & App. A: Theorem 13 (Global Probabilistic GC Capacity) & Eq. (8), Note after Theorem 13 | `Papers/arxiv_2610_09998/GlobalCapacity.lean` | `empiricalBinDist`, `binEntropy`, `binRateObjective`, `typeRateObjective`, `binUniformAlphabetDist`, `binRateObjective_eq_alphabetEntropy`, `typeRateObjective_eq_alphabetEntropy`, `uniformAlphabetBinDist`, `typeRateObjective_le_logb_card`, `typeRateObjective_eq_logb_card_iff`, `card_typeClass_le_two_rpow`, `two_rpow_div_le_card_typeClass`, `maxAllowedTypeRate`, `abs_logb_card_validGlobalGCSeqs_div_sub_maxAllowedTypeRate_le`, `tendsto_global_capacity_iff_tendsto_maxAllowedTypeRate`, `globalGCCapacity_eq_lim_maxAllowedTypeRate` |
| Section III.B & App. A: Remark 14 (Asymptotic Independence of $\epsilon$) | `Papers/arxiv_2610_09998/AsymptoticCapacity.lean` | `expectedGCFraction`, `mean_typeGCCountMeasure`, `variance_typeGCCountMeasure_le`, `mem_allowedTypeSet_of_chebyshev_margin`, `not_mem_allowedTypeSet_of_expectedGCFraction_lt`, `not_mem_allowedTypeSet_of_expectedGCFraction_gt`, `asymptoticGlobalGCCapacity`, `tendsto_global_capacity_of_eps_pos`, `globalGCCapacity_eq_asymptoticGlobalGCCapacity`, `tendsto_global_capacity_unconstrained_of_half_mem`, `globalGCCapacity_eq_logb_card_of_half_mem` |
| App. B: Corollary 18 (Deterministic Global GC Capacity) & Eqs. (14)–(15), plus formalization note counterexample | `Papers/arxiv_2610_09998/DeterministicCapacity.lean` | `mixedSymbolCount`, `threeTermEntropy`, `detGlobalObjective`, `binRateObjective_le_detGlobalObjective`, `detGlobalObjective_le_boundary`, `sSup_detGlobalObjective_eq_boundary`, `tendsto_det_global_capacity`, `tendsto_det_global_capacity_eq_boundary`, `globalGCCapacity_zero_eq_boundary`, `sSup_detGlobalObjective_four_benchmark`, `tendsto_det_global_capacity_four_benchmark`, `allowedTypeSet_zero_empty_of_half_odd`, `validGlobalGCSeqs_zero_empty_of_half_odd`, `allowedTypeSet_zero_nonempty_of_half_even`, `not_hasConstrainedCapacity_det_half` |
| Section III.C, App. A & App. B: Theorem 15 (Probabilistic Sliding-Window GC Capacity) & Eqs. (9)–(10), Remark 16 (Role of $\epsilon$ for Sliding Windows) & exact `1/16` threshold | `Papers/arxiv_2610_09998/SlidingWindow.lean` | `WindowState`, `IsWindowOverlap`, `extendWindowState`, `IsValidWindowEdge`, `windowTransitionMatrix`, `windowInitWeights`, `windowValidVec`, `validWindowGCSeqs`, `card_validWindowGCSeqs_eq_vecMul`, `tendsto_window_prob_capacity`, `windowGCCapacity`, `hasConstrainedCapacity_validWindowGCSeqs`, `windowGCCapacity_eq_logb_perronRoot`, `windowTransitionMatrix_eq_zero_of_lt_min_pos`, `remark16Window`, `binGCViolationProb_remark16Window`, `one_div_sixteen_le_binGCViolationProb_of_pos`, `windowTransitionMatrix_remark16_eq_zero`, `validWindowGCSeqs_remark16_eq_zero` |
| App. B & App. C: Corollary 19 (Deterministic 3-Bin Baseline), Benchmark Non-Vacuity & Example 20 (Figure 4) | `Papers/arxiv_2610_09998/DeterministicWindow.lean` | `DetWindowState`, `card_detWindowState`, `toDetBin`, `detBinCard`, `CompliesDetBinWindow`, `detWindowTransitionMatrix`, `detWindowValidVec`, `card_validWindowGCSeqs_zero_eq_detVecMul`, `perronRoot_windowTransitionMatrix_zero_eq_detWindowTransitionMatrix`, `tendsto_det_window_capacity`, `hasConstrainedCapacity_validWindowGCSeqs_zero`, `windowGCCapacity_zero_eq_logb_perronRoot`, `perronRoot_detWindowTransitionMatrix_four_five_pos`, `perronRoot_windowTransitionMatrix_four_five_pos`, `windowGCCapacity_remark16_eq_zero`, `example20CurrState`, `example20NextState`, `isValidDetWindowEdge_example20_iff`, `example20ProbCurrState`, `example20ProbNextState`, `windowTransitionMatrix_example20Prob` |
| Section IV & App. A: Proposition 17 (Unified Prefix-Completion Count) & Eqs. (11)–(12) | `Papers/arxiv_2610_09998/PrefixCounting.lean` | `prefixBinCount`, `remainingBinReq`, `typePrefixExtensions`, `typePrefixCount`, `multinomialPrefixCount`, `typePrefixCount_eq_ite`, `validPrefixExtensions`, `unifiedPrefixCount`, `unifiedPrefixCount_eq_sum_typePrefixCount`, `branchingProb`, `sum_branchingProb_eq_one` |
| Section IV & App. C: Algorithm A (MTAI Encoder & Decoder), Eq. (13) ($\eta_{\mathrm{enc}}$) & Example 21 (Figure 6, Steps 1–3) | `Papers/arxiv_2610_09998/ArithmeticIndexing.lean` | `prefixInterval`, `codewordInterval`, `codewordInterval_width`, `disjoint_codewordInterval`, `nbcValue`, `nbcDecode`, `nbcEquiv`, `nbcTargetFraction`, `mtaiMessageLength`, `mtaiEncode`, `mtaiDecode`, `mtaiEncode_mem_validGlobalGCSeqs`, `nbcTargetFraction_mem_codewordInterval_mtaiEncode`, `mtaiDecode_mtaiEncode`, `mtaiEncode_injective`, `ceil_prefixIntervalLower_mul_two_pow_eq_nbcValue`, `nbcDecode_ceil_prefixIntervalLower_mul_two_pow`, `mtaiEncoderRate`, `mtaiCodingEfficiency`, `example21_card_type1`, `example21_card_type2`, `example21_total_codewords`, `example21_step1_total`, `example21_target_in_first_interval`, `example21_step2_c3_interval`, `example21_step3_b1_interval` |
