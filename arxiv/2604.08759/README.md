# Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm Constraints (`arXiv:2604.08759v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document places where statements or displayed formulas in the compiled source `opt_multibit_WM.tex` (`arXiv:2604.08759v1`) require minor adjustments for full mathematical precision, together with Lean 4 counterexamples and amended theorems under the paper's standing assumptions.

### 1. Universal Key-Space Cardinality in Section 4 (lines 441 and 481)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Section 4, line 441 ("the secret key set $\mathcal{Z}$ contains at most $N^{T+1}$ distinct $\zeta$") and line 481 ("The size of the key set is then reduced from $N^{T+1}$ to...").
- **Note**: Each key vector $\zeta \in [0:T]^N$ assigns one of $T+1$ message values in $[0:T]$ to each of the $N = |\mathcal{X}|$ tokens, so the cardinality of the universal key set is $(T+1)^N$ rather than $N^{T+1}$. Whenever $N > T + 1$ (satisfying the paper's standing assumption $T \le N$), $(T+1)^N > N^{T+1}$—for instance, at $N = 5$ and $T = 2$, $(2+1)^5 = 243 > 125 = 5^{2+1}$.
- **Lean verification and repair**:
  - [`card_universalKey`](Papers/arxiv_2604_08759/Defs.lean) proves `Fintype.card (UniversalKey 𝒳 T) = (T + 1) ^ Fintype.card 𝒳`.
  - [`not_card_universalKey_le_pow`](Papers/arxiv_2604_08759/Defs.lean) proves `¬ Fintype.card (UniversalKey (Fin 5) 2) ≤ 5 ^ (2 + 1)`.

### 2. Strict vs. Non-Strict Inequality in Proposition 7 (`prop:R_larger_than_U`, line 893)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Section 5.4.1, Proposition 7 (`prop:R_larger_than_U`), lines 892–894 ("Then the sum of $P_X^{(3)}$, denoted by $R$, is always greater than the total row-sum imbalance $U$ induced by Algorithm 3").
- **Note**: The prose statement asserts strict inequality $R > U$ unconditionally, whereas the proof in Appendix D (`sec:proof_R_larger_than_U`, line 1440) explicitly notes that $R - U = R \ge 0$ when $U = 0$. Whenever $P_X(x) \le \alpha / T$ for all $x$ and $\min(\alpha/T, P_X)$ is $T$-hot representable—such as $N = 3$, $T = 2$, $\alpha = 4/5 \in [0, 1)$, and uniform nondecreasing $P_X = (1/3, 1/3, 1/3)$—both $R = 0$ and $U_m = 0$.
- **Counterexample and formalization**:
  - [`residualSum_eq_totalImbalance_zero_fin3`](Papers/arxiv_2604_08759/ConstructionA.lean) verifies `IsProbDist P_X`, `Monotone P_X`, `0 ≤ 4/5 < 1`, `residualSum 2 (4/5) P_X = 0`, and `totalImbalance 3 2 (4/5) P_X m = 0` for every `m : Fin 2`.
  - [`totalImbalance_le_residualSum`](Papers/arxiv_2604_08759/ConstructionA.lean) proves the general sharp inequality $U_m \le R$.
  - [`totalImbalance_lt_residualSum_of_not_tHot`](Papers/arxiv_2604_08759/ConstructionA.lean) proves strict inequality $U_m < R$ whenever $\alpha < 1$ and $\min(\alpha / T, P_X)$ is not $T$-hot representable (Case 2), via the exact identity `residualSum T α P_X - totalImbalance N T α P_X m = 1 - α` ([`residualSum_sub_totalImbalance_of_not_tHot`](Papers/arxiv_2604_08759/ConstructionA.lean)).

### 3. Anchored Preimage Slice Cardinality on Non-Tail Tokens in Appendix E (lines 1558–1559)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Appendix E (`sec:proof_pm3_prop`), lines 1558–1559, which replace $\sum_{\zeta \in \mathcal{Z}_T^N} \mathds{1}\{\zeta \in S(K) \cap \gamma_x^{-1}(m)\}$ with $C_{N,T,K}$ for an arbitrary $x \in [1:N]$.
- **Note**: The equality $|S(K) \cap \gamma_x^{-1}(m)| = C_{N,T,K}$ holds for all tail tokens $x \in [N-K+1:N]$ (Appendix C.2, lines 1323–1334), since every $\zeta \in S(K)$ has $\zeta_x \in [1:T]$. For non-tail tokens $x \in [1:N-K]$ when $T < N$, however, $K$ nonzero entries of $\zeta \in S(K)$ already occupy $[N-K+1:N]$, so only $T - K$ nonzero symbols appear among the first $N - K$ positions and $|S(K) \cap \gamma_x^{-1}(m)| = \frac{T - K}{N - K} C_{N,T,K} < C_{N,T,K}$. In particular, for $N = 4, T = 3, K = 2, x = 0$ (zero-indexed) and $m = 1$, $S(2)$ contains $T \cdot C_{4,3,2} = 3 \cdot 4 = 12$ keys, of which only $2$ satisfy $\zeta_0 = 1$ (namely $(1,0,2,3)$ and $(1,0,3,2)$), rather than $C_{4,3,2} = 4$. The step needed in Proposition 8 is the sum bound $\sum_{m=1}^T |S(K) \cap \gamma_x^{-1}(m)| \le |S(K)| = T \cdot C_{N,T,K}$, which holds for every $x \in [1:N]$.
- **Counterexample and formalization**:
  - [`anchored_count_counterexample_4_3_2`](Papers/arxiv_2604_08759/Comparison.lean) proves on `ReducedKey 4 3` that `|S(2) ∩ γ_0⁻¹(1)| = 2 ≠ 4 = Nat.choose 2 1 * (4 - 2)! / (4 - 3)! * 1!`.
  - [`card_anchoredKeys_inter_preimageX_tail`](Papers/arxiv_2604_08759/AnchoredAllocation.lean) proves the exact equality $|S(K) \cap \gamma_x^{-1}(m)| = C_{N,T,K}$ for tail indices $N - K \le x$.
  - [`sum_card_anchoredKeys_inter_preimageX_le`](Papers/arxiv_2604_08759/AnchoredAllocation.lean) proves the sum bound $\sum_{m \in \mathrm{Fin}\,T} |S(K) \cap \gamma_x^{-1}(m)| \le |S(K)|$ for all $x$, which [`alphaBoundedTotalSum_schemeA`](Papers/arxiv_2604_08759/ConstructionA.lean) uses to complete Proposition 8.

### 4. False-Alarm Parameter $\alpha$ and Dual Vector Dimension in Section 7.1 and Appendix G (lines 1082 and 1691–1697)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Section 7.1, line 1082 ($N = 3, T = 2, \alpha = 0.9, P_X = (0.01, 0.04, 0.95)$) and Appendix G (`sec:he_construction_proof`), lines 1687 and 1691–1697 ($\mathbf{z}$ and optimal value $0.455$).
- **Note**:
  1. The dual certificate in Appendix G proves a lower bound of $0.47$ on the worst-case miss-detection probability for any valid scheme using He et al.'s bijective key set $\mathcal{Z}_{bi}$ on $P_X = (0.01, 0.04, 0.95)$ for any $\alpha \ge 0$. However, at $\alpha = 0.9$ (line 1082), the minimax optimal miss-detection probability is $1 - (0.01 + 0.04 + 0.9/2) = 0.50 > 0.47$, and $\mathcal{Z}_{bi}$ itself achieves $0.50$ via an explicit valid scheme. The benchmark target $0.455 = 1 - (0.01 + 0.04 + 0.99/2)$ stated on line 1697 corresponds to $\alpha = 0.99$; more generally, $1 - \sum_x \min(\alpha/2, P_X(x)) = 0.95 - \alpha/2 < 0.47$ for all $\alpha \in (0.96, 1)$.
  2. In eq. (`eq:feasible_sol_dual`, lines 1693–1694), $\mathbf{z}$ is written with $13$ coordinates $(0, -0.5, 0.5, \mathbf{0}_4^\intercal, 0.5, \mathbf{0}_3^\intercal, -0.5, 0)^\intercal$ instead of the $14$ equality constraints in $\mathbf{E} \in \mathbb{R}^{29 \times 14}$ (one leading $0$ is omitted among the $\mathcal{X}$-marginal constraints, and line 1687 writes $-\mathbf{A}^\intercal \mathbf{y} - \mathbf{E}^\intercal \le \mathbf{d}$ missing $\mathbf{z}$).
- **Counterexample and formalization**:
  - [`heWitnessPZ`](Papers/arxiv_2604_08759/Comparison.lean), [`heWitnessPm`](Papers/arxiv_2604_08759/Comparison.lean), [`exists_optimal_heDecoder_alpha_0_9`](Papers/arxiv_2604_08759/Comparison.lean), and [`optimalMissDetection_heTargetPX_0_9`](Papers/arxiv_2604_08759/Comparison.lean) give an explicit valid scheme on $\mathcal{Z}_{bi}$ at $\alpha = 0.9$ attaining `worstCaseFalseAlarm ≤ 9/10` and `worstCaseMissDetection = 1/2 = optimalMissDetection (Fin 3) 2 (9/10) heTargetPX`.
  - [`heDualVec`](Papers/arxiv_2604_08759/Comparison.lean) provides the full $14$-row equality dual certificate, [`heDecoder_missDetection_ge`](Papers/arxiv_2604_08759/Comparison.lean) proves the weak-duality bound `47/100 ≤ worstCaseMissDetection P_m heDecoder`, and [`heDecoder_not_optimal_of_gt`](Papers/arxiv_2604_08759/Comparison.lean) and [`heDecoder_not_optimal_99_div_100`](Papers/arxiv_2604_08759/Comparison.lean) prove the strict suboptimality of $\mathcal{Z}_{bi}$ for every $\alpha \in (0.96, 1)$ (and specifically at $\alpha = 0.99$, where the optimal value is $0.455 < 0.47$).

### 5. Pseudo-Token Branch Choice in Section 6.2 Worked Example (line 1018)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Section 6.2, line 1018 ($N = 3, T = 2, \alpha = 0.8, P_X = (0.1, 0.3, 0.6)$).
- **Note**: For these parameters, the capped vector $\boldsymbol{a} = \min(0.4, P_X) = (0.1, 0.3, 0.4)$ satisfies $T \cdot \max_i \boldsymbol{a}(i) = 2 \cdot 0.4 = 0.8 \le 0.8 = \sum_i \boldsymbol{a}(i)$ and is therefore already $2$-hot representable, so the first branch in the proof of Lemma 2 (`lemma:extend_PX`, line 965) selects $n = 0$ rather than $n = 1 = \lceil R / \boldsymbol{a}(N) \rceil$. Taking $n = 1$ anyway produces the valid $2$-hot representable extension $P'_X = (0.1, 0.3, 0.4, 0.2)$ and an optimal scheme on $\mathcal{Z}_2^4$.
- **Lean verification**:
  - [`constructionB_example_3_2`](Papers/arxiv_2604_08759/ConstructionB.lean) verifies both `IsTHotRepresentable 3 2 (capVec 2 (4/5) ![1/10, 3/10, 6/10])` (hence `pseudoTokenCount = 0`) and the validity and optimality of the $n = 1$ Construction B scheme (`schemeBPZOfCount`, `schemeBPmOfCount`).
  - [`constructionB_example_3_2_pos`](Papers/arxiv_2604_08759/ConstructionB.lean) verifies Construction B in a genuine Case-2 instance (`N = 3, T = 2, α = 4/5, P_X = (0.1, 0.2, 0.7)`) where $\boldsymbol{a}$ is not $2$-hot representable and `pseudoTokenCount = 1`.

### 6. Message-Index Range Notation in Sections 2.2 and 3 (lines 326 and 335)

- **Source location**: `opt_multibit_WM.tex` (`arXiv:2604.08759v1`), Section 2.2 (line 326, "$m \in [1:M]$") and Section 3 (line 335, "$\max_{m \in [1:M]} \beta_m(f, \gamma)$").
- **Note**: Both expressions write $[1:M]$ where $M$ denotes the message random variable and $T$ denotes the number of watermark messages (compare Section 1, "$m \in [0:T]$", and Theorems 2–3). The intended index range is $[1:T]$.
- **Lean correspondence**: [`missDetectionError`](Papers/arxiv_2604_08759/Defs.lean) and [`worstCaseMissDetection`](Papers/arxiv_2604_08759/Defs.lean) index watermarked messages by `m : Fin T` (corresponding to `m.succ ∈ [1:T]`).

## Source & Attribution

- **Title**: *Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm Constraints*
- **Author(s)**: Yu-Shin Huang, Chao Tian, Krishna Narayanan
- **Copyright**: Copyright © 2026 Yu-Shin Huang, Chao Tian, Krishna Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08759 (`arXiv:2604.08759v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, worked examples, and appendices (Sections 2–7 and Appendices A–G of `opt_multibit_WM.tex`, version `arXiv:2604.08759v1`) are formalized inside `namespace Papers.arxiv_2604_08759` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Mathematical scope notes:
- Theorem 1 (`optimalMissDetection_eq_main_thm`) and Theorem 3 (`achievability_constructionA`) are proved via Construction A for `T ≤ Fintype.card 𝒳` and `α ∈ [0, 1]`, generalizing the paper's `α ∈ [0, 1)`.
- Construction B (`achievability_constructionB` and `optimalMissDetection_eq_of_constructionB`) establishes the same minimax characterization for every nonempty finite vocabulary `𝒳` and `1 ≤ T` (including `Fintype.card 𝒳 < T` and `α ∈ [0, 1]`).
- Where statements in `arXiv:2604.08759v1` contain minor discrepancies (documented with Lean counterexamples and amended theorems in `## Formalization Notes`), the Lean formalization establishes both the exact sharp statements (`card_universalKey`, `totalImbalance_le_residualSum`, `sum_card_anchoredKeys_inter_preimageX_le`, `heDecoder_not_optimal_of_gt`) and explicit counterexamples (`not_card_universalKey_le_pow`, `residualSum_eq_totalImbalance_zero_fin3`, `anchored_count_counterexample_4_3_2`, `exists_optimal_heDecoder_alpha_0_9`).

## Module Structure and Section Correspondence

| Module | Source sections | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2604.08759.lean`](Papers/arxiv_2604_08759/) | Full paper entry point | Imports and re-exports all formalization modules |
| [`Defs.lean`](Papers/arxiv_2604_08759/Defs.lean) | Sections 2–4 (Defs 1–7, Props 1–2, Thm 2) | `WatermarkingEncoder`, `WatermarkingDecoder`, `IsValidEncoder`, `IsDistortionlessEncoder`, `IsValidScheme`, `worstCaseMissDetection`, `worstCaseFalseAlarm`, `optimalMissDetection`, `AlphaBoundedTotalSum`, `CappedColSum`, `converse_bound_optimalMissDetection`, `UniversalKey`, `scheme_pushforward_universalKey`, `ReducedKey`, `card_reducedKey` |
| [`Decomposition.lean`](Papers/arxiv_2604_08759/Decomposition.lean) | Sections 5.1–5.2, Appendices A–C.1 (Def 8, Lem 1, Props 3–4, Algs 1–2bis) | `transportScheme`, `transportDecoder`, `sortedFinEquiv`, `THotVec`, `IsTHotRepresentable`, `tHotRepresentable_iff_mul_le_sum`, `capVec`, `decompK`, `decompPX1`, `decompPX2`, `decompPX3`, `isTHotRepresentable_decompPX1`, `decomp_case_eq`, `pm1`, `xMarginal_pm1`, `zMarginal_pm1_eq` |
| [`AnchoredAllocation.lean`](Papers/arxiv_2604_08759/AnchoredAllocation.lean) | Section 5.3.1, Appendices C.2, D–E (Def 9, Alg 3, Prop 5) | `anchoredKeys`, `anchoredSliceCard`, `card_anchoredKeys`, `card_anchoredKeys_inter_preimageX_tail`, `card_anchoredKeys_diff_biUnion_preimageX`, `sum_card_anchoredKeys_inter_preimageX_le`, `stepCoeff`, `sum_stepCoeff_eq_decompPX2`, `pm2`, `xMarginal_pm2`, `cappedColSum_pm1_add_pm2` |
| [`ConstructionA.lean`](Papers/arxiv_2604_08759/ConstructionA.lean) | Sections 3, 5.3.2–5.4, Appendices D–E (Def 10, Props 6–8, Alg 4, Thms 1 & 3) | `rowImbalance`, `totalImbalance`, `totalImbalance_eq`, `residualSum`, `totalImbalance_le_residualSum`, `totalImbalance_lt_residualSum_of_not_tHot`, `pm3`, `schemeAPm`, `schemeAPZ`, `isValidScheme_schemeA`, `cappedColSum_schemeA`, `alphaBoundedTotalSum_schemeA`, `achievability_constructionA`, `optimalMissDetection_eq_main_thm`, `constructionA_example_4_3` |
| [`ConstructionB.lean`](Papers/arxiv_2604_08759/ConstructionB.lean) | Sections 6, 7.2, Appendix F (Lem 2, Alg 5, Prop 9, Thms 1 & 3) | `pseudoTokenCount`, `extendedPX`, `isTHotRepresentable_extendedPX`, `schemeBDecoder`, `schemeBPm`, `schemeBPZ`, `isValidScheme_schemeB`, `achievability_constructionB`, `optimalMissDetection_eq_of_constructionB`, `card_reducedKey_ratio_constructionB`, `constructionB_example_3_2`, `constructionB_example_3_2_pos` |
| [`Comparison.lean`](Papers/arxiv_2604_08759/Comparison.lean) | Section 7.1, Appendices E & G | `heKeyVec`, `heDecoder`, `heTargetPX`, `heLPMatrix`, `heDualVec`, `isPrimalFeasible_heLP`, `isDualFeasible_heLP`, `heDecoder_missDetection_ge`, `heDecoder_not_optimal_of_gt`, `heDecoder_not_optimal_99_div_100`, `exists_optimal_heDecoder_alpha_0_9`, `anchored_count_counterexample_4_3_2` |

## Upstream Carrier Reuse

The formalization directly uses canonical shared carriers and theorems from Mathlib, TauCeti, and PaperLib:
- Probability distributions and marginals: `ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`, `TauCeti.Probability.ProbabilityMassFunction.Marginal`).
- Hypersimplex / uniform degree cone H-representation: `TauCeti.UniformHypergraph.uniformDegreeCone`, `TauCeti.UniformHypergraph.edgeIndicator`, and `TauCeti.UniformHypergraph.mem_uniformDegreeCone_iff_nonneg_and_mul_le_sum` (`PaperLib.Combinatorics.Hypergraph.DegreeSequence`).
- Standard-form linear programming weak duality: `LinearProgramming.IsPrimalFeasible`, `LinearProgramming.IsDualFeasible`, and `LinearProgramming.weak_duality` (`PaperLib.Optimization.LinearProgramming.StandardForm`).
