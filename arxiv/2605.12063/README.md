# Memory Constrained Adversarial Hypothesis Testing (`arXiv:2605.12063v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Malhar A. Managoli and Vinod M. Prabhakaran, *"Memory Constrained Adversarial Hypothesis Testing"* (`arXiv:2605.12063v2`, 2026), covering all compiled definitions, theorems (Theorems 1–8), lemmas (Lemmas 1–4), corollaries (Corollary 1), remarks, transition diagrams, and finite-alphabet examples from `journal_version.tex` and `AIStatement.tex`.

## Source & Attribution

- **Title**: *Memory Constrained Adversarial Hypothesis Testing*
- **Author(s)**: Malhar A. Managoli, Vinod M. Prabhakaran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.12063 (`arXiv:2605.12063v2`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Compiled TeX scope**: Follows `journal_version.tex` (lines 1–1092, excluding commented-out draft lines) and `AIStatement.tex` (lines 1–12).
- **Canonical carriers & library reuse**: Reuses `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex` (`PaperLib.Probability.ProbabilityMassFunction.Basic`), `Sion.minimax'` (`Mathlib.Topology.Sion`), `MeasureTheory.Submartingale` / `MeasureTheory.Supermartingale`, and `ENNReal.log` (`EReal`).
- **`arXiv:2605.12063v2` synchronization**:
  - Matches `v2` Definitions 1–2 ($q^*(x)/p^*(x) = 1$ when $p^*(x) = q^*(x) = 0$), Remark 1, and Theorem 2 ($C = \gamma = \gamma_{\mathrm{HC}}(p^*, q^*)$).
  - Matches Theorem 8 in Appendix A-B ($P_e^*(2) = (1 + \sqrt{C})^{-1}$), Lemma 3 in Appendix B-A ($\alpha \in (0, 4/3]$, $\beta \in (0, 1]$), and Lemma 4 in Appendix B-B ($C = 3 < 4 = \gamma$).
  - Matches Section VII deterministic FSM results (Theorems 4–7, monotone coupling Eqs. (52)–(53), and the Berg–Ordentlich–Shayevitz and Shubert–Anderson automata in Figures 2–3).
  - Section IV's `v2` occupation-measure bounds are proved via finite-horizon submartingale/supermartingale potentials and Cesàro state-occupancy bounds.

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2605_12063.lean](Papers/arxiv_2605_12063/) | Top-level entry module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2605_12063/Defs.lean) | Probability simplex (`IsProbDist`), closed convex hypothesis sets (`IsHypothesisSet`), FSM `Detector`, `AdvStrategy`, Cesàro error, `minimaxRisk`, `errorExponent`, `realErrorExponent` |
| [LikelihoodRatios.lean](Papers/arxiv_2605_12063/LikelihoodRatios.lean) | Extended ratios `extLikelihoodRatio` (`0 / 0 = 0`), `lfdLikelihoodRatio` (`0 / 0 = 1`), `gammaHC`, `IsLFDPair`, `IsWeakLFDPair`, `IsLFDPair.isWeakLFDPair`, `advGamma`, `advC`, `gammaBar`, Appendix A-A `cObj = 0 → γObj = 0`, Remark 2 |
| [HellmanCoverConverse.lean](Papers/arxiv_2605_12063/HellmanCoverConverse.lean) | Simple-vs-simple Hellman–Cover converse via Abel-perturbed Markov chains and Lemma 1 (`hellmanCover_converse_minimaxRisk`, `hellmanCover_converse_minimaxRisk_real`) |
| [MinimaxConverse.lean](Papers/arxiv_2605_12063/MinimaxConverse.lean) | Four-stage `Sion.minimax'` argument on `ℝ≥0∞` (Theorem 3), Lemma 2 (`minimax_gammaRatio`, `gammaBar_eq_advGamma`), Theorem 1 lower bound (`minimaxRisk_lower_bound`, `minimaxRisk_lower_bound_real`) |
| [AchievabilitySubmartingale.lean](Papers/arxiv_2605_12063/AchievabilitySubmartingale.lean) | Figure 1 saturable-counter FSM, canonical finite-horizon filtration, finite-horizon submartingale bound (`submartingale_processM`), and boundary Cesàro ratio (`cesaroStateProb_zero_ge_ratio`) |
| [AchievabilitySupermartingale.lean](Papers/arxiv_2605_12063/AchievabilitySupermartingale.lean) | Interior potential `V(s)` and supermartingale drift bound (`supermartingale_processMs`) for interior states |
| [AchievabilityOccupancy.lean](Papers/arxiv_2605_12063/AchievabilityOccupancy.lean) | State-reversal duality, `H ∈ {0, 1}` balance (`cesaroStateProb_ratio_eventually_le_zero`, `cesaroStateProb_ratio_eventually_le_one`), and Cesàro occupancy `P(R_i ∈ {1, S}) → 1` as `δ → 0⁺` |
| [AchievabilityBound.lean](Papers/arxiv_2605_12063/AchievabilityBound.lean) | $\eta$-regularization (`tendsto_advGammaEta`), fixed-weight achievability (`minimaxRisk_le_fixedWeights`), `S = 2` upper bound (`minimaxRisk_two_le_advC`), Theorem 1 upper bound (`minimaxRisk_upper_bound`) |
| [TwoStateTight.lean](Papers/arxiv_2605_12063/TwoStateTight.lean) | Appendix A-B Theorem 8 two-state adversary construction (`markovTwoStrategy`), $S = 2$ tight lower bound (`minimaxRisk_two_ge_advC`), and exact equality `minimaxRisk_two_eq_advC` ($P_e^*(2) = (1 + \sqrt{C})^{-1}$) |
| [ExamplesNonIndicator.lean](Papers/arxiv_2605_12063/ExamplesNonIndicator.lean) | Section VI-A / App. B-A/B-B 3-letter non-indicator model setup, $\gamma = 4$ (`advGamma_nonIndicator_eq_four`), and Lemma 4 $C = 3 < 4$ (`advC_nonIndicator_eq_three`, `advC_nonIndicator_lt_advGamma`) |
| [Examples.lean](Papers/arxiv_2605_12063/Examples.lean) | Section VI-A / App. B-A 3-letter exact optimizer region (Lemma 3, `nonIndicator_maximizers_eq`) and indicator suboptimality; Section VI-B / App. B-C 5-letter weak-vs-strong LFD separation |
| [WeakLFDRatios.lean](Papers/arxiv_2605_12063/WeakLFDRatios.lean) | App. A-A weak-LFD collapse (`advC = advGamma = gammaBar = gammaHC`, `advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair`), `minimaxRisk_one_eq_one`, and singleton LFD / weak-LFD instances |
| [DeterministicFSM.lean](Papers/arxiv_2605_12063/DeterministicFSM.lean) | Section VII deterministic FSM (`DFSM`, `detAsymptoticErrorProb`, `detDetectorRisk`, `detMinimaxRisk`, `detErrorExponent`, `realDetErrorExponent`), binary Bernoulli intervals (`berDist`, `berIntervalP0`, `berIntervalP1`), positivity via Hellman–Cover (`detMinimaxRisk_pos_ber`), monotone regularity (`IsMonotoneDFSM`) |
| [DeterministicCoupling.lean](Papers/arxiv_2605_12063/DeterministicCoupling.lean) | Backward DP value coupling (`dpValue`), Section VII monotone coupling reduction (`asymptoticErrorProb_le_ber_of_isMonotoneDFSM`, `detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM`), and monotone padding (`padMonotoneDFSM`, `detectorRisk_padMonotoneDFSM_singleton`) |
| [DeterministicConverse.lean](Papers/arxiv_2605_12063/DeterministicConverse.lean) | Direct formalization of Theorem 6 (Berg–Ordentlich–Shayevitz 2020 Theorem 1 converse) and its adversarial Bernoulli interval corollary (`nonAdv_bin_det_converse`, `adv_bin_det_converse`) via Cesàro matrix limits and tie-aware ordered harmonic minimum principle |
| [DeterministicBergAchievability.lean](Papers/arxiv_2605_12063/DeterministicBergAchievability.lean) | Berg–Ordentlich–Shayevitz automaton (`bergDFSM`, Figure 2), harmonic absorption bound, and Theorem 4 (`bergExponent`, `realDetErrorExponent_ber_ge`, `nonAdv_bin_det_achievability`) |
| [DeterministicShubertAchievability.lean](Papers/arxiv_2605_12063/DeterministicShubertAchievability.lean) | Shubert–Anderson automaton (`shubertDFSM`, Figure 3), reversal symmetry, harmonic absorption, Theorem 5 (`shubertExponent`, `nonAdv_sym_bin_det_achievability`), and Theorem 7 (`adv_bin_det_achievability`, `adv_bin_det_sym_achievability`) |
| [MainResults.lean](Papers/arxiv_2605_12063/MainResults.lean) | Theorems 1–2, 4–7 & Corollary 1 summary (Theorem 3 in `MinimaxConverse`; Theorem 8 in `TwoStateTight`), weak-LFD exact risk (`minimaxRisk_eq_of_isWeakLFDPair`), Hellman–Cover (`minimaxRisk_singleton`), concrete evaluations and non-vacuity witnesses (`nonIndicator_minimaxRisk_bounds`, `weakLFDExample_minimaxRisk_and_exponent`, `deterministic_ber_nonvacuity`) |

## Source Correspondence

| Source Reference (`journal_version.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section II (Eqs. (3)–(4), L113–139) | `probSimplex`, `IsHypothesisSet`, `Detector`, `AdvStrategy`, `asymptoticErrorProb`, `minimaxRisk`, `errorExponent`, `realErrorExponent`, `minimaxRisk_one_eq_one` |
| Section II-A, Eqs. (5)–(6) (L140–163) | `gammaHC`, `minimaxRisk_singleton`, `minimaxRisk_singleton_real` |
| Section II-B, Definitions 1–2 (Eqs. (8)–(11), L164–190) | `lfdLikelihoodRatio`, `IsLFDPair`, `IsWeakLFDPair`, `maxLRSet`, `minLRSet` |
| Section II-B, Remark 1 (L191–195) | `IsLFDPair.isWeakLFDPair`, `exists_weakLFDPair_without_isLFDPair` |
| Section III, Definition 3 (Eqs. (12)–(13), L206–213) | `advGamma`, `advC` |
| Section III, Remark 2 (Eqs. (14)–(15), L214–236) | `advGamma_singleton_eq_gammaHC`, `advC_singleton_eq_gammaHC`, `advGamma_le_gammaBar` |
| Section III, Theorem 1 (Eqs. (16)–(17), L240–248) | `minimaxRisk_characterisation`, `minimaxRisk_characterisation_real`, `minimaxRisk_lower_bound`, `minimaxRisk_upper_bound`, `minimaxRisk_two_le_advC` |
| Section III, Remark 3 (L249–262) | `one_le_advC`, `one_le_advGamma`, `advC_le_advGamma` |
| Section III, Corollary 1 (Eq. (18), L264–269) | `tendsto_errorExponent`, `errorExponent_eq`, `tendsto_realErrorExponent`, `realErrorExponent_eq` |
| Section III, Theorem 2 (Eq. (19), L272–280) & App. A-A (L867–884) | `weakLFD_characterisation`, `advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair`, `minimaxRisk_eq_of_isWeakLFDPair`, `minimaxRisk_eq_of_isWeakLFDPair_real`, `minimaxRisk_eq_of_isLFDPair` |
| Section IV, Figure 1 (Eqs. (20)–(35), L282–467) | `achievabilityDetector`, `submartingale_processM`, `supermartingale_processMs`, `cesaroStateProb_zero_ge_ratio`, `cesaroStateProb_ratio_eventually_le_zero`, `cesaroStateProb_ratio_eventually_le_one`, `one_sub_eps_le_liminf_boundary_zero`, `one_sub_eps_le_liminf_boundary_one`, `branchAsymptoticError_zero_le`, `branchAsymptoticError_one_le`, `minimaxRisk_le_of_pos_params`, `tendsto_advGammaEta`, `minimaxRisk_le_fixedWeights` |
| Section V, Lemmas 1–2 & Theorem 3 (Eqs. (36)–(43), L469–598) | `hellmanCover_converse_minimaxRisk`, `hellmanCover_converse_minimaxRisk_real`, `minimaxRisk_lower_bound_real`, `sion_step1_posSimplex`, `sion_step2_posSimplex`, `sion_step3_posSimplex`, `Sion.minimax'` (`Mathlib.Topology.Sion`), `minimax_gammaRatio`, `gammaBar_eq_advGamma` |
| Section VI-A (L601–611), App. B-A Lemma 3 (L950–1012), & App. B-B Lemma 4 (L1014–1054) | `advGamma_nonIndicator_eq_four`, `advC_nonIndicator_eq_three`, `advC_nonIndicator_lt_advGamma`, `nonIndicator_maximizers_eq`, `gammaObj_nonIndicator_lt_advGamma_of_disjoint_sets`, `nonIndicator_minimaxRisk_bounds`, `nonIndicator_errorExponent_eq` |
| Section VI-B (L613–617) & App. B-C (L1057–1091) | `isWeakLFDPair_weakLFDExample`, `not_isLFDPair_weakLFDExample`, `weakLFDExample_minimaxRisk_and_exponent` |
| Section VII (Eqs. (44)–(46), L619–648) | `DFSM`, `detAsymptoticErrorProb`, `detDetectorRisk`, `detMinimaxRisk`, `detErrorExponent`, `realDetErrorExponent`, `berDist`, `berIntervalP0`, `berIntervalP1` |
| Section VII, Theorem 4 (Eq. (47), L650–658) & Figure 2 (L731–778) | `bergDFSM`, `isMonotoneDFSM_bergDFSM`, `bergExponent`, `realDetErrorExponent_ber_ge`, `nonAdv_bin_det_achievability` |
| Section VII, Theorem 5 (Eq. (48), L659–666) & Figure 3 (L780–847) | `shubertDFSM`, `isMonotoneDFSM_shubertDFSM`, `shubertExponent`, `realDetErrorExponent_sym_ber_ge`, `nonAdv_sym_bin_det_achievability` |
| Section VII, Theorem 6 (Eq. (49), L667–678) | `nonAdv_bin_det_converse_real`, `nonAdv_bin_det_converse`, `detErrorExponent_nonAdv_bin_converse`, `adv_bin_det_converse_real`, `adv_bin_det_converse`, `detErrorExponent_adv_bin_converse` |
| Section VII, Theorem 7 (Eqs. (50)–(53), L680–848) | `IsMonotoneDFSM`, `dpValue`, `asymptoticErrorProb_le_ber_of_isMonotoneDFSM`, `detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM`, `adv_bin_det_achievability_real`, `adv_bin_det_achievability`, `adv_bin_det_sym_achievability_real`, `adv_bin_det_sym_achievability` |
| App. A-B, Theorem 8 (L886–948) | `markovTwoStrategy`, `detectorRisk_two_ge_advC`, `minimaxRisk_two_ge_advC`, `minimaxRisk_two_eq_advC`, `minimaxRisk_two_eq_advC_real` |

## Formalization Notes

None.
