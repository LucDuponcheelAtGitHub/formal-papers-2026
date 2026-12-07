# arXiv:2608.20234v2 — Lean 4 Formalization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Claude Gravel, *"Algorithms, Complexity, and Entropy of the Bernard-Letac Fair-Sampling Construction"*, `arXiv:2608.20234v2` (`cs.IT`/`math.IT`/`math.PR`).

All Lean 4 declarations are placed in `namespace Papers.arxiv_2608_20234`, build with zero `sorry`s, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). A verified counterexample to the premature early-exit condition in Algorithm 5 (Proposition 2.9), together with a sharp repair, is documented in [Formalization Notes](#formalization-notes) and [`PadicLimits.lean`](Papers/arxiv_2608_20234/PadicLimits.lean).

## Source & Attribution

- **Title**: *Algorithms, Complexity, and Entropy of the Bernard-Letac Fair-Sampling Construction*
- **Author(s)**: Claude Gravel
- **Copyright**: Copyright © 2026 Claude Gravel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20234 (`arXiv:2608.20234v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Reused upstream carriers**:
  - `PaperLib.InformationTheory.Entropy.Shannon` (`PMF.uniformFintype`, `PMF.mix`, `InformationTheory.shannonEntropy`, `pmfShannonEntropyReal`)
  - `PaperLib.InformationTheory.Renyi.Entropy` (`pmfRenyiEntropy`, `pmfRenyiEntropy_one`, `pmfRenyiEntropy_of_apply_eq_inv_card`)
  - `PaperLib.Statistics.Sequential.WaldIdentity` (`partialSumProcess`, `prefixFiltration`, `integral_stoppedValue_partialSumProcess_of_indep`, `IsStoppingTime.ae_ne_top_of_lintegral_toENNReal_ne_top`)
  - `PaperLib.Probability.CoveringHittingTimes.MeanHitting` (`MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt`)
  - `PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.MajorizedBy`, `TauCeti.IsSchurConvexOn`, `ConvexOn.isSchurConvexOn_sum`)
- **Key formalization highlights (`arXiv:2608.20234v2`)**:
  - Proposition 2.1 & Algorithm 1: uses the convention $\log_p 0 = 0$ so $x = 0$ is valid, matching Lean's `Nat.log p 0 = 0` in `algKummer` and `prop_alg1_complexity`.
  - Lemma 3.9 & Equation (3): elementary kernel bounds formalized in [`ShannonLimit.lean`](Papers/arxiv_2608_20234/ShannonLimit.lean) (`gBoundsF`, `gBoundsG`, `eq_g_sandwich`, `lem_g_bounds`).
  - Section 4, Proposition 3.5, and Theorem D: transfer-automaton theory for arbitrary prime modulus `p` and arbitrary finite alphabet `I` (`2 ≤ |I|`), with `(p + |I| + 3)` minimal states, `(|I| + 2)`-dim `ZMod p`-span (Theorem 4.5), and `O(|I| T log_p T)` fair assignment. Formalized in [`PrimeTransfer.lean`](Papers/arxiv_2608_20234/PrimeTransfer.lean), [`PrimeTransferTables.lean`](Papers/arxiv_2608_20234/PrimeTransferTables.lean), [`PrimeTransferAutomaton.lean`](Papers/arxiv_2608_20234/PrimeTransferAutomaton.lean), [`BinaryTransfer.lean`](Papers/arxiv_2608_20234/BinaryTransfer.lean), and [`MainResults.lean`](Papers/arxiv_2608_20234/MainResults.lean).
- **Algorithm 5 / Proposition 2.9 (Premature Early Exit and Repair)**: Exiting Algorithm 5 upon a single consecutive match `c(p^k x) ≡ c(p^(k-1) x) (mod p^N)` is unsound (`prop_alg5_counterexample`: at `p = 5`, `N = 10`, `x = (1, 2, 4, 14890)`, early exit returns `223870` while `L(x) mod 5^10 = 4130120`). Removing the early exit restores exactness in `N` iterations (`algPadicRepaired`, `prop_alg5_repaired`). See [Formalization Notes](#formalization-notes).
- **Empirical / Numerical Sections & Open Problems**: Section 5 (efficiency unimodality, Figure 1, and benchmark comparing `m ∈ {4, 6, 10}` via 2,000,000 Monte Carlo samples against Von Neumann + Rejection / Lumbroso) and Section 6 (Open Problems P1–P7) report numerical evidence, historical remarks (noting Bernard–Letac 1973 Remarque 3's hand estimate `≈ 6.2` vs exact `5.86210` for `H_4`), and open conjectures rather than formal theorem claims. Note also the short-table illustration following Proposition 2.7 (`prop_alg4_short_table_counterexample`).

## Module Map

Root aggregator: [`Papers/arxiv_2608_20234.lean`](Papers/arxiv_2608_20234/) exports all 17 leaf modules:

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2608_20234/Defs.lean) | Free abelian monoid `I →₀ ℕ`, `monWeight`, `multinomialCoeff`, `baseDigit`, `kummerCarry`, `Hm`, `ContSet`, `IsNonDegenerate`, `sourceMeasure`, `drawFiltration`, `hittingTime`, `IsFairStoppingTime`, `IsAvoidingPath`, `renyiOrderSum`, `shannonEntropy`, `renyiEntropy`. |
| [`PadicLimits.lean`](Papers/arxiv_2608_20234/PadicLimits.lean) | `p`-adic convergence `thm_padic`, `p ≥ 5` cubic congruence, `padicLimit ∈ ℤ_[p]`, `algPadic` counterexample `prop_alg5_counterexample`, and sharp repair `algPadicRepaired` (`prop_alg5_repaired`). |
| [`KummerAndFairness.lean`](Papers/arxiv_2608_20234/KummerAndFairness.lean) | Kummer valuation identity `thm_kummer`, multinomial Lucas congruence, avoiding-path counting congruence, and equivalence of fairness criteria `thm_BL_fundamental`. |
| [`FairnessStopping.lean`](Papers/arxiv_2608_20234/FairnessStopping.lean) | Exponential tail bound `hittingTime_Hm_tail_bound`, finite expectation `hittingTime_Hm_lintegral_ne_top`, a.s. finiteness, `T * log T` integrability, and `thm_BL_Hm`. |
| [`Algorithms.lean`](Papers/arxiv_2608_20234/Algorithms.lean) | Algorithm 1 (`algKummer`, `prop_alg1_complexity`), backward DP `dpAvoidingCount`, box cardinality `card_box_eq`, DP bounds, lexicographic ranking `avoidingOrderIso`, and Algorithm 2 (`algFairsampleOutcome`, `thm_alg2_correct`). |
| [`AvoidingPitfall.lean`](Papers/arxiv_2608_20234/AvoidingPitfall.lean) | Formal counterexample `rem_avoiding_pitfall` (`m = 2`, `(3, 1)` and `(1, 3)`) and explicit worked Examples 1–2 (`sec_examples_ex1`, `sec_examples_ex2` for `m = 2, 6`). |
| [`TrianglePeriodicity.lean`](Papers/arxiv_2608_20234/TrianglePeriodicity.lean) | Triangle Theorem `thm_triangle`, Algorithm 3 (`algMembership`, `prop_alg3`), Periodicity Theorem `thm_periodicity`, and Algorithm 4 (`algLookupTable`, `prop_alg4`, `prop_alg4_short_table_counterexample`). |
| [`StoppingTimeProduct.lean`](Papers/arxiv_2608_20234/StoppingTimeProduct.lean) | Product formula `thm_ET`, uniform specialization `prop_ET_uniform`, binary bounds `[3.39, 3.41]`, and composite obstructions `prop_composite`. |
| [`RenyiAndMonotonicity.lean`](Papers/arxiv_2608_20234/RenyiAndMonotonicity.lean) | Rényi product identity and strict overestimation `thm_ET_renyi`, Schur-convexity on the non-degenerate simplex, and `prop_ET_monotone`. |
| [`PrimeTransfer.lean`](Papers/arxiv_2608_20234/PrimeTransfer.lean) | General prime residue rule `lem_residue`, first-passage kernel `primePathCount`/`primeKernel`, `eq_rank_kernel_prime`, section operator `primeSectionOp`, kernel identities `lem_kernel_identities`, digit/crossing/rotation lemmas (`lem_digit`, `lem_crossing`, `rotationAddAction`, `lem_rotation`), and localization lemmas (`lem_upper`, `lem_lower`, `lem_head`, `lem_contraction`). |
| [`PrimeTransferTables.lean`](Papers/arxiv_2608_20234/PrimeTransferTables.lean) | Pure-digit column detection, 6-case section table (`prop_table_i`–`prop_table_vi`, `prop_table`), closure lemma (`lem_closure`), `(p + |I| + 3)`-state space `PrimeTransferState`, transition function `primeTransferDelta`, and section-transition exactness (`primeSectionOp_evalPrimeState`). |
| [`PrimeTransferAutomaton.lean`](Papers/arxiv_2608_20234/PrimeTransferAutomaton.lean) | General prime transfer automaton execution, state distinctness (`evalPrimeState_injective`), reachability (`thm_transfer_prime_reach`), minimal transfer theorem (`thm_transfer_prime`), `(|I| + 2)`-dimensional basis (`transferBasis`, `thm_dimension`), `cor_kernel_eval_prime`, `rem_truncation_prime`, and `O(|I| T log_p T)` fair assignment (`algPrimeAutomatonOutcome`, `cor_P1_prime`). |
| [`BinaryTransfer.lean`](Papers/arxiv_2608_20234/BinaryTransfer.lean) | Binary specialization (`p = 2`, `Fin 2`): `binaryKernel`, 7-state automaton `{K_0,...,K_6}`, binary section lemmas (`lem_parity_bits`–`lem_oddodd`), `thm_transfer`, `cor_binary_table` (with Table 1 verification and equivalence `transferStateEquivPrime` to `PrimeTransferState 2 (Fin 2)`), `rem_involution`, `cor_kernel_eval`, `algAutomatonOutcome`, `rem_truncation`, and `cor_P1_binary`. |
| [`ShannonLimit.lean`](Papers/arxiv_2608_20234/ShannonLimit.lean) | Elementary kernel bounds (`lem_g_bounds`, `eq_g_sandwich`), small-`p` limiting integral `shannonLimit`, `1 < C(π)`, non-entropic dependence on `Fin 5`, binary bounds `C ∈ (2.83, 2.86)`, and `thm_shannon_limit`. |
| [`LowerBound.lean`](Papers/arxiv_2608_20234/LowerBound.lean) | Stopping-word Shannon identity, Wald entropy bound `thm_lower_bound`, and non-attainability `prop_lower_bound_strict` with binary witness. |
| [`EfficiencyAndRegimes.lean`](Papers/arxiv_2608_20234/EfficiencyAndRegimes.lean) | Continuity of `productET`, algorithmic efficiency `efficiency`, interior maximizer + asymptotics `cor_efficiency`, and unified 6-regime proposition `prop_unified`. |
| [`MainResults.lean`](Papers/arxiv_2608_20234/MainResults.lean) | Computational cost `prop_per_step` (with `O(|I| T log_p T)` general prime reduction), Main Theorems `mainthm_A`–`mainthm_D`, and joint non-vacuity witness `arxiv_2608_20234_joint_nonvacuous`. |

## Source Correspondence

All line numbers refer to `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):

| Paper Reference | Lines | Lean 4 Declaration(s) |
| :--- | :--- | :--- |
| Theorem A | L144–154 | `mainthm_A` |
| Theorem B | L161–168 | `mainthm_B` |
| Theorem C | L175–181 | `mainthm_C` |
| Theorem D | L188–190 | `mainthm_D` |
| Theorem 1.1 | L235–243 | `thm_BL_fundamental` |
| Theorem 1.2 | L247–250 | `thm_BL_Hm` |
| Theorem 1.3 | L254–257 | `thm_kummer` |
| Proposition 2.1, Algorithm 1 | L269–299 | `algKummer`, `prop_alg1_complexity` |
| Theorem 2.2, Algorithm 2 | L306–341 | `algFairsampleOutcome`, `thm_alg2_correct` |
| Remark 2.3 | L343–346 | `rem_avoiding_pitfall` |
| Theorem 2.4 | L350–353 | `thm_triangle` |
| Proposition 2.5, Algorithm 3 | L357–377 | `algMembership`, `prop_alg3` |
| Theorem 2.6 | L381–388 | `thm_periodicity` |
| Proposition 2.7, Algorithm 4 | L392–412 | `algLookupTable`, `prop_alg4`, `prop_alg4_short_table_counterexample` |
| Theorem 2.8 | L416–423 | `thm_padic`, `padicLimit`, `tendsto_multinomialCoeff_padicLimit` |
| Proposition 2.9, Algorithm 5 | L427–456 | `algPadic`, `prop_alg5_counterexample`, `algPadicRepaired`, `prop_alg5_repaired` |
| Section 2.1 (Examples 1–2) | L460–586 | `sec_examples_ex1`, `sec_examples_ex2` |
| Theorem 3.1 | L594–603 | `thm_ET` |
| Remark 3.2, Equation (1) | L605–615 | `simpleApprox_eq_productET_mul_corrections`, `productET_lt_simpleApprox` |
| Proposition 3.3 | L619–627 | `prop_ET_uniform` |
| Proposition 3.4, Equation (2) | L631–646 | `prop_ET_monotone` |
| Proposition 3.5 | L657–663 | `prop_per_step` |
| Remark 3.6 | L668–671 | `Hm_eq_biInter_primeFactors`, `prop_composite` |
| Theorem 3.8 | L690–702 | `thm_ET_renyi` |
| Lemma 3.9, Equation (3) | L725–754 | `gBoundsF`, `gBoundsG`, `eq_g_sandwich`, `lem_g_bounds` |
| Theorem 3.10, Equation (4) | L757–813 | `shannonLimit`, `thm_shannon_limit` |
| Theorem 3.11 | L818–823 | `thm_lower_bound`, `thm_lower_bound_real` |
| Proposition 3.12 | L836–838 | `prop_lower_bound_strict`, `prop_lower_bound_strict_real` |
| Corollary 3.13 | L854–863 | `efficiency`, `cor_efficiency` |
| Proposition 3.14 | L868–885 | `prop_unified` |
| Definition 4.1 | L905–912 | `primePathCount`, `primeKernel`, `binaryPathCount`, `binaryKernel` |
| Lemma 4.2 | L924–927 | `residueOutcome`, `lem_residue`, `measurable_residueOutcome` |
| Rank–kernel identity (Section 4) | L935–938 | `eq_rank_kernel_prime`, `eq_rank_kernel` |
| Lemma 4.3 | L954–961 | `primeSectionOp`, `carryKernel`, `certH`, `certC`, `certUniv`, `lem_kernel_identities` |
| Theorem 4.4 | L965–971 | `PrimeTransferState`, `primeTransferDelta`, `thm_transfer_prime`, `TransferState`, `thm_transfer` |
| Theorem 4.5 | L976–979 | `transferSubmodule`, `TransferBasisIdx`, `transferBasis`, `thm_dimension` |
| Lemma 4.6 | L987–994 | `lem_digit` |
| Lemma 4.7 | L998–1005 | `lem_crossing` |
| Lemma 4.8 | L1009–1016 | `rotationAddAction`, `lem_rotation` |
| Lemma 4.9 | L1022–1028 | `lem_upper` |
| Lemma 4.10 | L1031–1039 | `lem_lower` |
| Lemma 4.11 | L1042–1050 | `lem_head` |
| Lemma 4.12 | L1053–1058 | `lem_contraction` |
| Proposition 4.13 | L1066–1119 | `IsPureDigitCol`, `findPureDigitCol`, `propTableRHS`, `prop_table_i`–`prop_table_vi`, `prop_table` |
| Lemma 4.14 | L1125–1155 | `lem_closure` |
| Corollary 4.15, Table 1 | L1179–1214 | `binaryColVec`, `transferStateEquivPrime`, `cor_binary_table` (plus binary section lemmas `lem_parity_bits`–`lem_oddodd`) |
| Remark 4.16 | L1225–1227 | `rem_involution` |
| Corollary 4.17 | L1234–1237 | `primeAutomatonEval`, `cor_kernel_eval_prime`, `automatonEval`, `cor_kernel_eval` |
| Corollary 4.18 | L1241–1244 | `algPrimeAutomatonOutcome`, `cor_P1_prime`, `algAutomatonOutcome`, `cor_P1_binary` |
| Algorithm 6, truncation remark (Section 4) | L1253–1290 | `primeAutomatonCompute`, `rem_truncation_prime`, `automatonCompute`, `rem_truncation` |
| Closing remark on composite moduli (Section 4) | L1293–1295 | Composite obstructions in `prop_composite` (prose remark referencing Open Problem P1) |

## Formalization Notes

This section records mathematical notes on `arXiv:2608.20234v2` (Claude Gravel, *"Algorithms, Complexity, and Entropy of the Bernard-Letac Fair-Sampling Construction"*) discovered during formal verification in Lean 4.

### 1. Premature Early Exit in Algorithm 5 (Proposition 2.9) and Sharp Repair

- **Source location**: Proposition 2.9 (`manuscript_arxiv_v2.tex:427–430`) and Algorithm 5 (`manuscript_arxiv_v2.tex:440–456`, lines 4–8 of the algorithm) in `arXiv:2608.20234v2`.
- **Issue**: Line 5 of Algorithm 5 halts as soon as two consecutive residues match modulo $p^N$:
  `if curr ≡ prev (mod p^N) then return curr`.
  However, Theorem 2.8 only guarantees $v_p(c(p^k x) - c(p^{k-1} x)) \geq k + v_p(x) + v_p(c(x))$, so an accidental congruence $c(p^k x) \equiv c(p^{k-1} x) \pmod{p^N}$ for small $k$ does not guarantee convergence modulo $p^N$.
- **Verified counterexample (`Papers.arxiv_2608_20234.prop_alg5_counterexample`)**:
  In [`PadicLimits.lean`](Papers/arxiv_2608_20234/PadicLimits.lean), under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), for $p = 5$, precision $N = 10$, and `counterexampleVec` $= (1, 2, 4, 14890)$:
  - $c(x) \equiv 223870 \pmod{5^{10}}$,
  - $c(5x) \equiv 223870 \pmod{5^{10}}$, so `algPadic 5 counterexampleVec 10` exits at $k = 1$ and returns `223870`,
  - whereas $c(25x) \equiv 4130120 \pmod{5^{10}}$ and `(padicLimit 5 counterexampleVec).appr 10 = 4130120`, with `223870 ≠ 4130120`.
- **Sharp repair (`Papers.arxiv_2608_20234.algPadicRepaired`, `Papers.arxiv_2608_20234.prop_alg5_repaired`)**:
  Removing the premature early-exit test and executing all $N$ iterations $k = 1, \dots, N$ (or equivalently checking $k + v_p(x) + v_p(c(x)) \geq N$) yields `algPadicRepaired p x N = (padicLimit p x).appr N` and `(algPadicRepaired p x N : ZMod (p ^ N)) = PadicInt.toZModPow N (padicLimit p x)` in exactly $N$ iterations, preserving the $O(N)$ iteration complexity of Proposition 2.9.
