# Pairwise Negative Correlation in Uniform Forests of Complete Graphs (`arXiv:2609.26134v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Edges of the uniform random forest of $K_n$ are pairwise negatively correlated for every $n$*
- **Author(s)**: Anish Gupta
- **Copyright**: Copyright © 2026 Anish Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26134 (`arXiv:2609.26134v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes every compiled theorem, proposition, lemma, corollary, observation, remark, and exact finite-seam computation of `arXiv:2609.26134v1` (`main.tex`, including Theorem 1.2 (`thm:main`) and Corollary 7.3 (`cor:strict`)) **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms or megatheorems.
- Main results are bridged directly to the canonical shared simple-graph forest probability predicates in `PaperLib.Combinatorics.SimpleGraph.UniformForest` (`SimpleGraph.forestFinset`, `SimpleGraph.uniformForestPMF`, `SimpleGraph.forestProb`, `SimpleGraph.forestJointProb`, `SimpleGraph.ForestPairwiseNegCorrAt`, `SimpleGraph.ForestStrictPairwiseNegCorrAt`, and `SimpleGraph.KahnWinklerConjecture` for Conjecture 1.1 (`conj:gw`)).
- Finite-range verifications matching `anc/tests/check.py` (OEIS A001858 prefix $A(0..10)$, anchors at $n = 4, 7$, exact integer DP seam on $0 \le n \le 80$, and Kronecker-packed carry-free CDQ interval solver on $81 \le n \le 1200$ at scaling radius $r_0 = 135 / 367$) are proved directly inside Lean without `native_decide` or external floating-point arithmetic.
- Formalizes the latest non-withdrawn arXiv version (`arXiv:2609.26134v1`).

## Module Inventory (`Papers.arxiv_2609_26134`)

- `Papers/arxiv_2609_26134.lean`: Root export umbrella importing all paper modules.
- `Papers/arxiv_2609_26134/Defs.lean`: Complete-graph forest and spanning-tree finsets (`completeForestFinset`, `completeTreeFinset`), uniform probability mass function (`uniformCompleteForestPMF`), expectations/variances (`forestExpect`, `forestVar`), component/edge/degree-square statistics, automorphism-orbit transitivity (`Equiv.Perm (Fin n)`), orbit inequalities (`AdjOrbitIneq`, `StrictAdjOrbitIneq`, `DisOrbitIneq`, `StrictDisOrbitIneq`), tree formulas, peeling/limiting kernels, and $\Delta(n)$ / $\varphi_k(n)$ definitions.
- `Papers/arxiv_2609_26134/PrescribedForests.lean`: Prüfer bijection on `Fin k` (`completeTreePruferEquiv`), Cayley's formula, multinomial degree-sequence counts, generalized Cayley formula (`card_trees_superset_forest`), uniform spanning tree independence of matchings (`ustProb_matching_eq_prod`, Observation 1.3), and exact degree-square sum formula `treeDegSqSum_eq_formula`.
- `Papers/arxiv_2609_26134/MomentsAndDelta.lean`: Ordered pair double counting on forests, exact moment identities (Proposition 2.4), and reversible disjoint-orbit reduction (`disjoint_orbit_reduction`, Proposition 3.1).
- `Papers/arxiv_2609_26134/RationalEnclosures.lean`: Logarithm series inequalities (`eq:logs`), Robbins's Stirling bounds and binomial bound (Lemmas 4.1–4.2), $m^{-5/2}$ and $\zeta(3/2)$ integral/midpoint bounds, verified one-sided rational enclosures for $e$, $e^{\pm x}$, $\pi$, $\sqrt{2\pi}$, and $\zeta(3/2)$ (Appendix A.1), and grid tightness (Remark A.1).
- `Papers/arxiv_2609_26134/PeelingAndMarking.lean`: Component-peeling recurrences (Propositions 2.3 and 2.5), normalised recursion $a_n = 1 + \sum q_m(n) a_m$, component-marking identities (Lemma 5.1), and termwise adjacent-orbit inequality (Lemma 7.1).
- `Papers/arxiv_2609_26134/KernelBounds.lean`: Verified tables for $A(0..60)$ and $S_c(0..40)$, kernel ratio bounds (Lemmas 4.3–4.5), analytic lower bound (Theorem 4.6, $n \ge 481$), and inductive upper bound (Theorem 4.7, $n \ge 81$ from finite base ranges).
- `Papers/arxiv_2609_26134/DegreeSquareAnalytic.lean`: Analytic half ($n \ge 500$) of the degree-square lower bound (Lemmas 6.2–6.4, `meanDegSq_ge_of_ge_500`).
- `Papers/arxiv_2609_26134/ForestEgf.lean`: Formal power series EGF identities ($T = X \exp(T)$, $U = T - T^2/2$, $F = \exp(U)$, bivariate `bivariateForestEgf`), linear identity $\mathbf{E}[D_n] = 8n - (2n+6)\mathbf{E}[c_n]$, weighted Wiener algebra on $|z| \le e^{-1}$, and exact sums at $z = e^{-1}$.
- `Papers/arxiv_2609_26134/AsymptoticRates.lean`: Full asymptotic expansions (Remark 5.5, Observation 1.4) for $a_n$, $\mathbf{E}[c_n]$, $\mathbf{E}[c_n^2]$, $\mathrm{Var}(c_n)$, limiting PGF $u \exp((u-1)/2)$, $\mathbf{E}[D_n]$, $\Delta(n)$, marginal/joint edge probabilities, and adjacent/disjoint correlation ratios ($3/4$ and $1 - n^{-2} + O(n^{-3})$).
- `Papers/arxiv_2609_26134/ExactSeamSmall.lean`: Exact integer DP certificate for $0 \le n \le 80$ (OEIS A001858 prefix, $n=4,7$ anchors, thresholds, and degree-square sharpness for $7 \le n \le 23$).
- `Papers/arxiv_2609_26134/ExactSeamCore.lean`, `ExactSeamPack.lean`, `ExactSeamSound.lean`, `ExactSeamBridges.lean`, `ExactSeamRatioBridges.lean`, `ExactSeam.lean`: Kronecker-packed carry-free CDQ interval solver and certificate (`runSeamCheck`) verifying $81 \le n \le 1200$ (Computations A.2–A.3, Appendix A).
- `Papers/arxiv_2609_26134/ComponentMoments.lean`: Unconditional Section 4–5 bounds (Theorems 4.6–4.7, Corollary 4.8, Theorem 5.2, Corollary 5.3, Theorem 5.4, Remark 5.5).
- `Papers/arxiv_2609_26134/MainTheorem.lean`: Section 6–7 completion (Theorem 6.1, Proposition 7.2, unconditional `ADJ_n` and `DIS_n`, Theorem 1.2, Corollary 7.3), `n = 4` exact counts, and canonical `SimpleGraph` / `UniformForest` bridges.

## Source Correspondence

| Source Label (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_26134`) |
| :--- | :--- |
| Conjecture 1.1 (`conj:gw`, line 102) | `SimpleGraph.KahnWinklerConjecture`, `kahnWinklerConjecture_iff_noncomplete` (open general-graph conjecture predicate in `PaperLib.Combinatorics.SimpleGraph.UniformForest`) |
| Theorem 1.2 (`thm:main`, line 151) | `completeGraph_forestPairwiseNegCorrAt`, `completeGraph_forestPairwiseNegCorrAt_fintype`, `forestProb_pairwiseNegCorr_complete`, `uniformForestPMF_pairwiseNegCorr_complete` |
| Section 1.1 (`n = 4` example, line 182) | `four_exact_orbit_counts` |
| Observation 1.3 (`obs:ust`, line 192) | `ustProb_mem_edgeSet`, `ustProb_adj_pair`, `ustProb_dis_pair`, `ustProb_matching_eq_prod` |
| Observation 1.4 (`obs:rate`, line 211) | `edgeProb_mul_asymptotic`, `disjointProb_asymptotic`, `disjointRatio_asymptotic`, `adjacentProb_asymptotic`, `tendsto_disjointRatio`, `tendsto_adjacentRatio` |
| Lemma 2.1 (`lem:prufer`, line 294) | `completeTreePruferEquiv`, `natCard_neighborSet_eq_one_add_prufer_count`, `card_completeTreeFinset`, `card_trees_with_degree_seq` |
| Lemma 2.2 (`lem:gencayley`, line 307) & `eq:t234` | `card_trees_superset_forest`, `card_trees_with_edge`, `card_trees_with_adj_pair`, `card_trees_with_dis_pair` |
| Proposition 2.3 (`prop:recur`, line 355) | `forestCount_recurrence`, `edgeForestCount_recurrence`, `adjForestCount_recurrence`, `disForestCount_recurrence`, `peeling_recurrences` |
| Proposition 2.4 (`prop:moments`, line 391) & `eq:NeA` | `moment_edge`, `edgeForestCount_div_forestCount_eq`, `moment_adj`, `moment_dis`, `moments_identities` |
| Proposition 2.5 (`prop:degsum`, line 438) | `treeDegSqSum_eq_formula`, `sumDegSq_recurrence`, `sumDegSq_recurrence_formula` |
| Proposition 3.1 (`prop:delta`, line 473) | `disOrbitIneq_iff_disjointDelta_nonneg`, `disjointDelta_eq_comp_moments`, `deltaRem_pos_and_le`, `disjoint_orbit_reduction` |
| Section 4 `eq:logs` (line 541) | `log_one_sub_le_neg_sub_sq_div_two`, `log_one_sub_le_neg`, `neg_sub_sq_div_two_one_sub_le_log_one_sub` |
| Lemma 4.1 (`lem:robbins`, line 551) | `robbins_factorial_lower`, `robbins_factorial_upper`, `robbins_factorial_bounds` |
| Lemma 4.2 (`lem:binom`, line 560) | `choose_le_stirling` |
| Lemma 4.3 (`lem:qbound`, line 594) | `peelKernel_le_stirling` |
| Lemma 4.4 (`lem:Rup`, line 625) | `kernelRatio_le_exp`, `shiftedKernelRatio_le_exp` |
| Lemma 4.5 (`lem:Rlow`, line 652) & `eq:Lthresh` | `exp_le_kernelRatio`, `one_le_kernelRatio_of_thresh`, `thmL_thresh_holds`, `thmL_thresh_sharp` |
| Theorem 4.6 (`thm:L`, line 689) | `normForestCount_ge` |
| Theorem 4.7 (`thm:U`, line 717) | `normForestCount_le_seventeen_tenths`, `normForestCount_eighty_gt` |
| Corollary 4.8 (`cor:52`, line 772) | `normForestCount_lt_five_halves`, `normForestCount_le_five_halves`, `normForestCount_max_four`, `normForestCount_lt_nineteen_eighths_1200` |
| Lemma 5.1 (`lem:mark`, line 789) | `markTau_sum_Icc_eq_meanComp`, `forestExpect_compFalling_eq_sum_markTau`, `meanComp_eq_one_add_sum_markSigma`, `markSigma_eq_peelKernel_mul`, `markSigma_eq_limitKernel_mul`, `markTau_eq_shiftedKernelRatio_mul` |
| Theorem 5.2 (`thm:mean`, line 867) | `meanComp_ge_and_le` |
| Corollary 5.3 (`cor:M`, line 917) | `meanComp_le_tail`, `meanComp_forty_gt` |
| Theorem 5.4 (`thm:secondmoment`, line 933) | `secondMomentComp_le` |
| Remark 5.5 (`rem:tight`, line 979) | `remark_tight_summary`, `remark_tight_finite_n651`, `remark_tight_tail_elimination`, `tendsto_meanComp`, `tendsto_secondMomentComp`, `tendsto_evalY_bivariateForestEgf_div` |
| Theorem 6.1 (`thm:D`, line 1005) | `meanDegSq_ge`, `meanDegSq_sharpness` |
| Lemma 6.2 (`lem:C1`, line 1019) | `degSqPhi_eq_zpow_mul_parabola`, `meanDegSq_ge_iff_sum_degSqPhi_nonneg`, `degSqParabola_one_lt_zero`, `degSqParabola_nonneg_of_ge`, `degSqPhi_nonneg_of_ge` |
| Lemma 6.3 (`lem:C3`, line 1052) | `lemC3BetaLoRat_pos`, `sum_kept_block_ge_pos`, `twentyTwo_mul_div_twentyNine_lt_sub_sixteen` |
| Lemma 6.4 (`lem:C4`, line 1099) | `sum_discarded_neg_le_neg`, `lemC4NegRat_le` |
| Lemma 7.1 (`lem:adjterm`, line 1195) | `two_mul_sub_two_mul_adjForestCount_lt` |
| Proposition 7.2 (`prop:adj`, line 1214) | `strictAdjOrbitIneq_of_meanComp_le_two`, `n2_sub_13n_add_16_threshold`, `strictAdjOrbitIneq`, `adjOrbitIneq` |
| Section 7.2 (`DIS_n`, line 1236) | `disjointDelta_ge_of_ge_651`, `disjointDelta_ge_sharper_of_ge_651`, `disjointDelta_pos_of_ge_651`, `strictDisOrbitIneq`, `disOrbitIneq` |
| Corollary 7.3 (`cor:strict`, line 1264) | `completeGraph_forestStrictPairwiseNegCorrAt`, `completeGraph_forestStrictPairwiseNegCorrAt_fintype`, `forestProb_strictPairwiseNegCorr_complete` |
| Appendix A.1 & Remark A.1 (`app:rational`, `rem:tightness`, line 1331) | `eloRat_le_exp_one`, `exp_one_le_ehiRat`, `expPosLb_le_exp`, `exp_le_expPosUb`, `expNegLb_le_exp_neg`, `exp_neg_le_expNegUb`, `sqrtLo_le_sqrt`, `sqrt_le_sqrtHi`, `piLo_lt_pi`, `pi_lt_piHi`, `tsum_rpow_neg_three_halves_le_zeta32Ub`, `exp_enclosure_grid_tight` |
| Appendix A.2 (`app:cert`, line 1380) | `forestCount_oeis_head`, `forest_anchors_four_seven`, `runSeamCheck_sound`, `computation_seam_summary` |
| Computation A.2 (`comp:seam`, line 1442) | `strictAdjOrbitIneq_1200`, `strictDisOrbitIneq_1200`, `adjRatio_strict_anti_1200`, `disRatio_strict_mono_1200`, `computation_seam_summary` |
| Computation A.3 (`comp:vals`, line 1452) | `computation_vals_enclosures` |

## Formalization Notes

All definitions, identities, asymptotic expansions, rational enclosures, finite-seam integer certificates, and main pairwise negative correlation theorems (Theorem 1.2 and Corollary 7.3) in the compiled LaTeX source (`main.tex`, `arXiv:2609.26134v1`) formalized verbatim without statement changes under standard Lean axioms.

- **Canonical open conjecture (`conj:gw`)**: Conjecture 1.1 (`conj:gw`) is stated as the open general-graph predicate `SimpleGraph.KahnWinklerConjecture` in `PaperLib.Combinatorics.SimpleGraph.UniformForest` (not asserted as an axiom), and `kahnWinklerConjecture_iff_noncomplete` records that Theorem 1.2 (`completeGraph_forestPairwiseNegCorrAt_fintype`) resolves the complete-graph case unconditionally.
- **Vacuous boundary cases ($n = 0, 1, 2, 3$)**: In Lean, `Fin n` is handled across all `n : ℕ` so `completeGraph_forestPairwiseNegCorrAt n` holds uniformly (vacuously when `n < 2`, where `⊤ : SimpleGraph (Fin n)` lacks distinct edges, and with `(DIS_n)` vacuous when `n < 4`, matching the paper's convention in Section 1.1).
- **Rational enclosure parameters**: In `RationalEnclosures.lean` (`eloRat` / `ehiRat`, `expFracLb` / `expFracUb`, `sqrtLo` / `sqrtHi`, and `zeta32Ub`), exact one-sided rational enclosures satisfy the same verified target bounds as Appendix A.1 (`app:rational`, Remark A.1 `rem:tightness`) with precision chosen for Lean kernel efficiency (`eloRat` sums 20 terms, `sqrtLo` / `sqrtHi` use 16 decimal digits, and `zeta32Ub` evaluates to `≤ 261237542 / 10^8` via an exact `240`-term partial sum `Finset.Icc 1 240` at scale `10^{14}` plus midpoint tail `2 / sqrtLo (481 / 2)`, whereas `main.tex:1360` used `J = 20000`; `tsum_rpow_neg_three_halves_le_sum_add_tail (J : ℕ)` proves the midpoint-tail upper bound for arbitrary `J`).
- **Finite verification**: Every finite-range assertion checked externally by `anc/tests/check.py` (OEIS A001858 prefix, small-`n` enumerations, exact seam through `n = 1200`, and nine-decimal displays) is formally verified inside Lean from `forestCount_recurrence` and the EGF CDQ solver under standard Lean axioms.
