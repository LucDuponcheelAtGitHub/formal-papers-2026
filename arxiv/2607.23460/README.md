# A Linear-Time Residue Bound for a One-Dimensional `(L, V, W)` Block-Cover Problem, and a Sharp Heavy-Base Threshold for its Exactness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `arXiv:2607.23460`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Linear-Time Residue Bound for a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its Exactness*
- **Author(s)**: Fuwei Xie
- **Copyright**: Copyright © 2026 Fuwei Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23460 (`arXiv:2607.23460v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the LaTeX manuscript `main.tex` lists coauthors FuWei Xie, WenTao Luo, and GuanYuhan Yang.)*

## Scope & Overview

This package formalizes all mathematical definitions, algorithmic constructions, lemmas, propositions, remarks, and theorems in `main.tex` under standard Lean axioms. For Theorem 1 (`thm:exact`), the literal statement in `main.tex` omits the side condition `W ≤ V` (as well as the length condition `L ≤ n` implicit in Algorithm 1); we formalize both compiling counterexamples for the unrestricted statement and the sharp repaired exactness theorem covering all `W ≤ V` (including every parameter triple in Table 1), the complementary `L ∤ lcm(V, W) / W` regime for arbitrary `W ≥ 1`, and an adjusted threshold `B'(L, V, W)` valid for all `L ≥ 2`, `V, W ≥ 1`, `n ≥ L`. The randomized C benchmark runs in Section 6 (`test_general.c`) are empirical software experiments outside formalization scope, while all six heavy-base threshold values reported in Table 1 are formally verified.

### Module Structure

- `Papers/arxiv_2607_23460/Defs.lean` — Exact-cover model (`horizCover`, `BlockCover`, `optCost`, `colCost`, `wPeriod`), Algorithm 1 (`foldStep`, `foldArraySub`, `foldArray`, `residueShift`, `tailReachSub`, `residueBoundSub`, `residueBound`), mod-`L` class sums (`classSum`, `minClassWCost`, `classResidueBound`), heavy-base thresholds (`heavyBaseB1`, `heavyBaseB2`, `heavyBaseThreshold`, `generalHeavyBaseThreshold`, `HasHeavyBase`), and semantic API lemmas including the exact `ℕ` simplification of `B₂` (`heavyBaseB2_eq`) and the per-column cost identity (`optCost_eq_iInf_colCost`).
- `Papers/arxiv_2607_23460/LowerBound.lean` — Lemma 1 (`class_horizCover_sum`, `classSum_eq`), Corollary 1 (`classSum_sub_zmod`, `classSum_sub_modEq`), Lemma 2 and Remark 1 (`foldArraySub_eq_classSum_sub`, `foldArray_eq_classSum`, `foldArraySub_modEq_classSum`), Proposition 1 (`residueBoundSub_eq_classResidueBound`, `residueBoundSub_eq_residueBound`, `residueBound_eq_classResidueBound`, `classResidueBound_le_optCost`, `residueBound_le_optCost`), and the Section 2 cost table for `(3, 6, 4)` (`colCost_364_mod0`, `colCost_364_mod4`, `colCost_364_mod2`, `colCost_364_two`, `colCost_364_odd`, `colCost_364_even_infeasible_iff`).
- `Papers/arxiv_2607_23460/DynamicProgram.lean` — Lemma 3 (`BlockCover.horizExchange`, `exists_reduced_blockCover`), Lemma 4 (`colCost_attained_lt_wPeriod`, `colCost_eq_iInf_lt_wPeriod`, `exists_reduced_blockCover_wCount`, `lemma4_vertical_bound_counterexample`), exactness of the Section 5.1 branch-cut column DP (`dpCost`, `dpCost_eq_optCost`), and Lemma 5 (`horizCover_prev_le_B1`, `horizCover_le_of_modEq`, `lemma_B1_guard`).
- `Papers/arxiv_2607_23460/Exactness.lean` — Triangular mod-`V` lift (`exists_horiz_modEq_of_wAssign`, `exists_blockCover_of_wAssign`), cyclic-shift optimality bounds and Lemma 6 (`optimal_classWCost_bound`, `optimal_classWCost_unique_max`, `optimal_classWCost_shift_zero`, `exists_blockCover_of_heavyBase`), repaired Theorem 1 (`exactness_of_W_le_V`, `exactness_of_not_dvd`, `exactness_of_generalHeavyBase`), and counterexamples (`exactness_counterexample_W_gt_V`, `exactness_counterexample_n_lt_L`).
- `Papers/arxiv_2607_23460/Sharpness.lean` — Threshold evaluations for `(3, 6, 4)` and Table 1 (`heavyBaseThreshold_364`, `heavyBaseThreshold_table1`), Proposition 2 (`sharpnessProfile`, `sharpnessProfile_min_eq`, `sharpnessProfile_residueBound`, `sharpnessProfile_optCost_ge_two`, `sharpnessProfile_optCost_eq_four`, `prop_sharpness_364`), Remark 2 (`classResidueBound_add_const_mul_V`, `residueBound_add_const_mul_V`, `sharpnessProfile_shift_exact`), and joint-hypothesis non-vacuity witnesses (`exactness_W_le_V_nonvacuous`, `exactness_not_dvd_nonvacuous`, `exactness_generalHeavyBase_nonvacuous`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2607_23460` |
| :--- | :--- |
| Problem 1, Eqs. (1)–(2) (`prob:main`, `main.tex:136–165`) | `BlockCover`, `optCost`, `colCost`, `optCost_eq_iInf_colCost`, `colCost_364_*` |
| Algorithm 1 & Remark 1 (`alg:main`, `main.tex:168–204`) | `foldArray`, `foldArraySub`, `residueBound`, `residueBoundSub`, `residueBoundSub_eq_residueBound` |
| Lemma 1 (`lem:invariant`, `main.tex:211–226`) | `class_horizCover_sum`, `classSum_eq` |
| Corollary 1 (`cor:modV`, `main.tex:228–231`) | `classSum_sub_zmod`, `classSum_sub_modEq` |
| Lemma 2 (`lem:elim`, `main.tex:233–247`) | `foldArray_eq_classSum`, `foldArraySub_modEq_classSum` |
| Proposition 1 (`prop:lb`, `main.tex:249–263`) | `residueBound_eq_classResidueBound`, `classResidueBound_le_optCost`, `residueBound_le_optCost` |
| Definition 1 (`eq:threshold`, Eq. (3), `main.tex:272–280`) | `heavyBaseB1`, `heavyBaseB2`, `heavyBaseThreshold`, `HasHeavyBase`, `heavyBaseB2_eq` |
| Exact DP & Eq. (4) (`eq:branchcount`, `main.tex:282–303`) | `dpAux`, `dpCost`, `dpCost_eq_optCost`, `colCost_eq_iInf_lt_wPeriod` |
| Lemma 3 (`lem:exchange`, `main.tex:304–315`) | `BlockCover.horizExchange`, `BlockCover.horizExchange_wCost`, `exists_reduced_blockCover` |
| Lemma 4 (`lem:vred`, `main.tex:320–330`) | `colCost_attained_lt_wPeriod`, `colCost_eq_iInf_lt_wPeriod`, `exists_reduced_blockCover_wCount`, `lemma4_vertical_bound_counterexample` |
| Lemma 5 (`lem:B1`, `main.tex:339–353`) | `horizCover_prev_le_B1`, `horizCover_le_of_modEq`, `lemma_B1_guard` |
| Lemma 6 (`lem:B2`, `main.tex:355–372`) | `optimal_classWCost_bound`, `exists_blockCover_of_heavyBase` |
| Theorem 1 (`thm:exact`, `main.tex:374–387`) | `exactness_of_W_le_V`, `exactness_of_not_dvd`, `exactness_of_generalHeavyBase`, `exactness_counterexample_W_gt_V`, `exactness_counterexample_n_lt_L` |
| Proposition 2 (`prop:cx`, `main.tex:391–406`) | `sharpnessProfile`, `sharpnessProfile_residueBound`, `sharpnessProfile_optCost_ge_two`, `sharpnessProfile_optCost_eq_four`, `prop_sharpness_364` |
| Remark 2 (`main.tex:408–414`) | `classResidueBound_add_const_mul_V`, `residueBound_add_const_mul_V`, `sharpnessProfile_shift_exact` |
| Table 1 thresholds (`tab:exp`, `main.tex:443–448`) | `heavyBaseThreshold_table1` |

## Formalization Notes

1. **Clarified side condition for Theorem 1 (`thm:exact`, `main.tex:374–387`, `arXiv:2607.23460`)**: The introduction (`main.tex:82`) states the standing parameter conditions `L ≥ 2` and `V, W ≥ 1` without constraining `W ≤ V` or `n ≥ L`.
   - When `W > V` and `L ∣ lcm(V, W) / W`, the stated threshold `B(L, V, W)` does not suffice for exactness, even for profiles of length `n ≥ L`. As formally verified in `Papers.arxiv_2607_23460.exactness_counterexample_W_gt_V`, for `(L, V, W) = (2, 2, 3)` and `a = (2, 1)` (`n = 2 = L`), we have `B(2, 2, 3) = 1`, `min_c a_c = 1 ≥ B`, and Algorithm 1 returns `K̂ = 1`, whereas no feasible exact block cover exists (`K⋆ = ∞`).
   - Similarly, if `n < L` (outside the indexing domain `n - c ≥ 0` of Algorithm 1's tail loop `main.tex:177–180`), no horizontal blocks fit and the class-sum lower bound `classResidueBound` can strictly undercount `optCost` even when `W < V` and `min_c a_c ≥ B` (verified in `Papers.arxiv_2607_23460.exactness_counterexample_n_lt_L` for `(3, 5, 3)` on `a = (17)`, where `B = 17`, `K̂ = 2`, and `K⋆ = 4`).
   - Under `n ≥ L`, our formalization establishes the sharp repaired Theorem 1 in three complementary forms: (i) `exactness_of_W_le_V` proves `K̂ = K⋆` for the paper's exact threshold `B(L, V, W)` across the entire `W ≤ V` regime (which includes all six parameter triples tested in Table 1); (ii) `exactness_of_not_dvd` proves `K̂ = K⋆` at `B(L, V, W)` for arbitrary `W ≥ 1` whenever `L ∤ lcm(V, W) / W`; and (iii) `exactness_of_generalHeavyBase` proves `K̂ = K⋆` for all `L ≥ 2`, `V, W ≥ 1`, `n ≥ L` under the adjusted threshold `B'(L, V, W) = ⌊(L - 1) * lcm(V, W) / (L * W)⌋ * W + (L - 1)(V - 1)` (which equals `B(L, V, W)` when `L ∤ lcm(V, W) / W` and `B(L, V, W) + W` otherwise).

2. **Proof architecture for Lemmas 5–6 and Theorem 1 (`main.tex:339–387`, `arXiv:2607.23460`)**: As noted by the authors in Section 6 (`main.tex:490–495`), Lemma 6 (`lem:B2`) was presented as a proof sketch appealing to the Frobenius number of `⟨V, W⟩`. In fact, `B(L, V, W)` can be strictly smaller than the Frobenius number even when `W < V` (for instance, at `(L, V, W) = (2, 6, 5)` we have `B = 15 < 19 = 6·5 - 6 - 5`), and applying Lemma 3 increases rather than decreases residuals `R_c`. Our formal proof avoids the Frobenius-number argument entirely: we combine a cyclic-shift optimality bound (`optimal_classWCost_bound`, `optimal_classWCost_unique_max`, `optimal_classWCost_shift_zero`) with class-wise `W`-block splitting and a triangular mod-`V` lift (`exists_horiz_modEq_of_wAssign`), using the congruence-to-inequality reserve (`horizCover_le_of_modEq`) to show directly that every column satisfies `T_c + W f_c ≤ a_c` and `V ∣ (a_c - T_c - W f_c)`.

3. **Wording of Lemma 4 and Eq. (4) (`main.tex:299`, `main.tex:320–324`, `arXiv:2607.23460`)**: The proof of Lemma 4 establishes that the minimizing `W`-block count `f_c` in Eq. (2) lies in `{0, ..., lcm(V, W) / W - 1}`, while the display Eq. (4) and the second clause of Lemma 4 momentarily write `s_c` (the vertical count) in place of `f_c`. Because `s_c = (R_c - W f_c) / V` grows linearly with `R_c`, the literal bound `s_c < lcm(V, W) / W` fails even at `(L, V, W) = (3, 6, 4)` (formally verified in `Papers.arxiv_2607_23460.lemma4_vertical_bound_counterexample`, at `R = 18`, `R = 30`, and on `a = (30, 30, 30)`). The formalization captures the exact mathematical statement proved in `main.tex:325–330` via `colCost_attained_lt_wPeriod`, `colCost_eq_iInf_lt_wPeriod`, and `exists_reduced_blockCover_wCount`, and formalizes the exact branch-cut DP (`dpCost_eq_optCost`) with `t_c ∈ {0, ..., V - 1}` and per-column cost `g(R_c)` (which ranges over `f_c ∈ {0, ..., lcm(V, W) / W - 1}`, giving `V · lcm(V, W) / W` branches per column).
