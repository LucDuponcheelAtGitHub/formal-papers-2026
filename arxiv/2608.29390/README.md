# The Test and Find Model (`arXiv:2608.29390v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four local formula/inequality discrepancies and one implicit non-degeneracy
condition found in the compiled LaTeX source `GraLiSon.tex` (`arXiv:2608.29390v1`, Michael
Grabchak, Xingjie Li, and Isaac M. Sonin, *"The Test and Find Model"*), together with their
formal Lean 4 witnesses/counterexamples and sharp amended theorems under standard Lean axioms.

---

### 1. Swapped Root Inequalities in the Non-Overlapping Regime (Section 4, `GraLiSon.tex` line 335)

- **Source location**: `GraLiSon.tex`, Section 4, lines
  333–341 (`arXiv:2608.29390v1`).
- **Note**: In the two-box, one-object example ($n = 2$, $k = 1$, $1/2 \le a, b < 1$,
  $c_i, d_i > 0$), when the roots $x_1(j)$ of $R_1(s(j), x) = 0$ and $x_2(j)$ of
  $R_2(s(j), x) = 0$ satisfy $x_2(j) < x_1(j)$ (the non-overlapping regime), $R_1(s(j), x) > 0$
  holds on $(x_1(j), 1]$ and $R_2(s(j), x) > 0$ holds on $[0, x_2(j))$. Line 335 states that
  $R_1(s(j), x) > 0$ for $1 \ge x > x_2(j)$, $R_2(s(j), x) > 0$ for $0 \le x \le x_1(j)$, and
  describes the middle interval where both site rewards are non-positive using the swapped
  inequality $x_2(j) > x > x_1(j)$ (which is empty whenever $x_2(j) < x_1(j)$).
- **Lean counterexample**: `Papers.arxiv_2608_29390.tfTwoBox_nonoverlap_line335_counterexample`
  (`Papers/arxiv_2608_29390/TwoBoxExample.lean`) instantiates the paper's Figure 2 parameters
  $a = 2/3$, $b = 3/4$, $c = (2, 3)$, $d = (2, 5)$, signal $s(1) = (1, 1)$, and $x = 7/16$,
  showing $x_2(1) = 3/8 < 1/2 = x_1(1)$, $\{y \in \mathbb{R} \mid x_2(1) > y > x_1(1)\} = \emptyset$,
  $x = 7/16$ satisfies both $1 \ge x > x_2(1)$ and $0 \le x \le x_1(1)$, and yet
  $R_1(s(1), 7/16) = -1/4 < 0$ and $R_2(s(1), 7/16) = -1/2 < 0$, so the optimal subset for every
  $m \in \{1, 2\}$ is $\emptyset$.
- **Amended formalization**: `Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_of_root2_lt_root1`
  proves that for $x_2(j) < x_1(j)$ and any $m \ge 1$, the optimal subset is $\{0\}$ on
  $(x_1(j), 1]$, $\emptyset$ on $[x_2(j), x_1(j)]$, and $\{1\}$ on $[0, x_2(j))$.

---

### 2. Missing Posterior Normalization in Extension I Unconditional Optimal Reward (Section 6.1, `GraLiSon.tex` line 465)

- **Source location**: `GraLiSon.tex`, Section 6.1, line 465 (`arXiv:2608.29390v1`).
- **Note**: For Extension I (Identify All Boxes), line 465 equates the optimal
  unconditional expected reward to
  $$C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma) = C \sum_{s \in \Sigma} \max_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma).$$
  Because the conditional expected reward given $S = s$ is
  $C \max_{\gamma \in \Gamma} \theta(\gamma \mid s, \pi) = C \max_{\gamma \in \Gamma} \frac{\pi(\gamma) p(s \mid \gamma)}{p(s \mid \pi)}$,
  averaging over $p(s \mid \pi)$ cancels the denominator $p(s \mid \pi)$ and yields the right-hand
  side $C \sum_{s \in \Sigma} \max_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma)$; the left-hand
  side in line 465 omits the division by $p(s \mid \pi)$ (equivalently, uses the joint probability
  $\pi(\gamma) p(s \mid \gamma)$ instead of the posterior probability $\theta(\gamma \mid s, \pi)$).
- **Lean counterexample**: `Papers.arxiv_2608_29390.tfAllBoxesOptimalReward_line465_counterexample`
  (`Papers/arxiv_2608_29390/IdentifyBoxes.lean`) proves that for $n = 1$, $k = 1$, $a = b = 3/4$,
  $C = 1$, and uniform prior $\pi$, the true optimal expected reward is $1$, whereas the literal
  left-hand side of line 465 evaluates to $5/8$.
- **Amended formalization**: `Papers.arxiv_2608_29390.tfAllBoxesOptimalReward_eq_sum_max`
  proves the exact identity
  $C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma_{n,k}} \theta(\gamma \mid s, \pi) = C \sum_{s \in \Sigma} \max_{\gamma \in \Gamma_{n,k}} \pi(\gamma) p(s \mid \gamma)$.

---

### 3. Prior vs. Posterior Expectation of $K$ in Extension III (Section 6.3, `GraLiSon.tex` line 514)

- **Source location**: `GraLiSon.tex`, Section 6.3, line 514
  (`arXiv:2608.29390v1`).
- **Note**: When the total number of objects $K \in \{0, 1, \dots, n\}$ is random with
  two-step prior $\pi'$, line 514 writes
  $$\sum_{i=1}^n \alpha_i(s) = n - \mathrm{E}[K \mid \pi'].$$
  Since $\alpha_i(s) = P(T_i = 0 \mid S = s, \pi') = 1 - P(T_i = 1 \mid S = s, \pi')$ and
  $K = \sum_{i=1}^n T_i$, linearity of conditional expectation given $S = s$ yields
  $\sum_{i=1}^n \alpha_i(s) = n - \mathrm{E}[K \mid S = s, \pi']$, which depends on the observed
  signal $s$ through the posterior distribution of $K$ rather than the unconditional prior
  expectation $\mathrm{E}[K \mid \pi']$.
- **Lean counterexample**: `Papers.arxiv_2608_29390.sum_tfRandEmptyBoxProb_line514_counterexample`
  (`Papers/arxiv_2608_29390/RandomObjectsUniform.lean`) proves that for $n = 2$, $a = b = 3/4$,
  product-uniform prior $\pi' = \pi'_*$, and signal $s = (0, 0)$, the sum of posterior empty-box
  probabilities is $\sum_{i=1}^2 \alpha_i(s) = 3/2$, whereas $n - \mathrm{E}[K \mid \pi'_*] = 1$.
- **Amended formalization**: `Papers.arxiv_2608_29390.sum_tfRandEmptyBoxProb_eq_sub`
  (`Papers/arxiv_2608_29390/RandomObjects.lean`) proves the exact identity
  $\sum_{i=1}^n \alpha_i(s) = n - \mathrm{E}[K \mid S = s, \pi']$ whenever
  $p(s \mid \pi') \ne 0$.

---

### 4. Product-Index Typo in Extension III Optimal Reward Display (Section 6.3, `GraLiSon.tex` line 571)

- **Source location**: `GraLiSon.tex`, Section 6.3, line 571 (`arXiv:2608.29390v1`).
- **Note**: Under the product-uniform prior $\pi'_*$, the right-hand side of the optimal expected
  reward display in line 571 writes $\prod_{j=1}^n P(S_i = s_i)$ (with dummy index $j$ and free
  index $i$) instead of $\prod_{j=1}^n P(S_j = s_j)$.
- **Amended formalization**: `Papers.arxiv_2608_29390.tfRandOptimalReward_eq_sum_tfRandUniformPrior`
  (`Papers/arxiv_2608_29390/RandomObjectsUniform.lean`) proves the exact identity with the
  product $\prod_{j=1}^n P(S_j = s_j)$.

---

### 5. Non-Degeneracy Condition $k < n$ for the Sharp Equivalence in Extension II (Section 6.2, `GraLiSon.tex` lines 505–506)

- **Source location**: `GraLiSon.tex`, Section 6.2, lines 505–506 (`arXiv:2608.29390v1`).
- **Note**: In the symmetric case of Extension II ($m \le k \le n$, $1/2 \le a, b < 1$,
  $(a, b) \ne (1/2, 1/2)$), the paper gives the greedy rule that takes $m$ coordinates with
  $s_i = 1$ when $n - M(s) \ge m$, and takes all coordinates with $s_i = 1$ plus $m - (n - M(s))$
  coordinates with $s_i = 0$ otherwise. When $k = n$, $\Gamma_{n,n}$ is a singleton containing
  only $(1, \dots, 1)$, so every $m$-subset $\eta \in \mathcal{H}_m$ is trivially optimal even if
  it includes coordinates with $s_i = 0$ when $m \le n - M(s)$. Thus $k < n$ is required for the
  rule to be both necessary and sufficient.
- **Lean witness**: `Papers.arxiv_2608_29390.isExactMBoxesOptimalSubset_uniform_eq_counterexample`
  (`Papers/arxiv_2608_29390/IdentifyBoxes.lean`) shows at $n = 2$, $k = 2$, $m = 1$,
  $s = (1, 0)$ that $\{1\}$ is optimal even though $s_1 = 0$.
- **Formalization**: `Papers.arxiv_2608_29390.isExactMBoxesOptimalSubset_uniform_iff` establishes
  the sharp `↔` characterization under the explicit non-degeneracy hypothesis $k < n$;
  `Papers.arxiv_2608_29390.isExactMBoxesOptimalSubset_uniform_of_eq` records that all $m$-subsets
  are optimal when $k = n$, and `Papers.arxiv_2608_29390.isExactMBoxesOptimalSubset_uniform_of_rule`
  shows that the paper's selection rule remains sufficient for all $m \le k \le n$.

## Source & Attribution

- **Title**: *The Test and Find Model*
- **Authors**: Michael Grabchak, Xingjie Li, and Isaac M. Sonin
- **Primary source**: `GraLiSon.tex` (`arXiv:2608.29390v1`,
  <https://arxiv.org/abs/2608.29390>)
- **Original copyright & license**: Original paper copyright (c) 2026 the author(s), distributed
  under the Creative Commons Attribution 4.0 International License (CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/>; full legal text at
  <https://creativecommons.org/licenses/by/4.0/legalcode>). As stated in Section 5 of the CC BY 4.0
  legal code, the material is provided without warranties of any kind.
- **Adaptation notice**: This Lean 4 formalization is an AI-generated derivative adaptation
  translating the definitions, lemmas, propositions, theorems, algorithms, and proofs of
  `arXiv:2608.29390v1` into Lean 4. No endorsement by the original authors is implied.

## Scope

All definitions, lemmas, propositions, theorems, algorithms, and counterexamples in Sections 1–6
of `arXiv:2608.29390v1` are formalized inside `namespace Papers.arxiv_2608_29390` and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero custom axioms.

Four local formula/inequality typos and one implicit non-degeneracy condition identified in the
compiled LaTeX source (`GraLiSon.tex`, `arXiv:2608.29390v1`) are documented in
`## Formalization Notes` together with compiling Lean witnesses and sharp amended theorems:

1. **Section 4 (`GraLiSon.tex`, line 335)**: swapped interval inequalities in the non-overlapping
   root regime $x_2(j) < x_1(j)$ for the two-box one-object model.
2. **Section 6.1 (`GraLiSon.tex`, line 465)**: missing posterior normalization in the unconditional
   optimal expected reward display for Extension I (Identify All Boxes).
3. **Section 6.3 (`GraLiSon.tex`, line 514)**: unconditional prior expectation
   $\mathrm{E}[K \mid \pi']$ written in place of the posterior expectation
   $\mathrm{E}[K \mid S = s, \pi']$ in the sum identity $\sum_{i=1}^n \alpha_i(s)$.
4. **Section 6.3 (`GraLiSon.tex`, line 571)**: product index written as $\prod_{j=1}^n P(S_i = s_i)$
   instead of $\prod_{j=1}^n P(S_j = s_j)$.
5. **Section 6.2 (`GraLiSon.tex`, lines 505–506)**: implicit non-degeneracy hypothesis $k < n$
   for the sharp `↔` characterization of optimal $m$-subsets in the symmetric case.

## Module Map

| Paper Section | Source Lines | Lean Module | Key Formalized Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2: General Test and Find Model | 98–215 | `Papers.arxiv_2608_29390.Defs` | `TFSignal`, `TFAllocation`, `tfUniformPrior`, `tfMeasure`, `tfMeasure_cond_signal_eq_prod` (Lemma 1), `tfEmptyBoxProb`, `sum_tfEmptyBoxProb_eq_sub` (Proposition 1), `tfSiteReward`, `IsAlgorithmOneStrategy`, `algorithmOneStrategy`, `tfOptimalReward`, `tfStrategyExpectedReward_le_of_isAlgorithmOneStrategy`, `tfRandStrategyExpectedReward_le_tfOptimalReward` (Theorem 1) |
| Section 2: Matrix Formulation & Algorithm 2 | 216–230 | `Papers.arxiv_2608_29390.MatrixForm` | `tfPriorVec`, `tfSignalVec`, `tfAllocMatrix`, `tfChannelMatrix`, `tfPosteriorMatrix`, `tfEmptyBoxMatrix`, `tfRewardMatrix`, `tfPosteriorMatrix_eq_diagonal_mul_transpose_mul_diagonal`, `IsAlgorithmTwoChoice`, `algorithmTwoStrategy`, `isAlgorithmOneStrategy_iff_algorithmTwo`, `tfStrategyExpectedReward_le_of_algorithmTwo` |
| Section 3: Identical Testing | 231–292 | `Papers.arxiv_2608_29390.IdenticalTesting` | `tfZeroCount`, `tfFalseZeroCount`, `tfTrueZeroCount`, `tfFalseZeroCount_bounds`, `tfFalseZeroPMF`, `tfTrueZeroPMF`, `tfZeroConvPMF`, `tfJointZeroPMF`, `hasLaw_tfRVFalseZero`, `hasLaw_tfRVTrueZero`, `indepFun_tfRVFalseZero_tfRVTrueZero`, `indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst` (Lemma 2), `tfIdentCondProb`, `strictAntiOn_tfIdentCondProb`, `tfIdentCondProb_eq_tfJointZeroPMF_div` (Proposition 2) |
| Section 4: Two-Box, One-Object Example | 293–349 | `Papers.arxiv_2608_29390.TwoBoxExample` | `tfTwoBoxPrior`, `tfTwoBoxSig`, `tfTwoBoxE1`–`tfTwoBoxE4`, `tfTwoBoxQ2`, `tfTwoBoxQ3`, `tfTwoBoxAlpha1`, `tfTwoBoxAlpha2`, `tfTwoBoxR1`, `tfTwoBoxR2`, `tfTwoBoxRoot1`, `tfTwoBoxRoot2`, `tfTwoBoxEqualRoot`, `isTopPositiveSubset_tfTwoBox_two_of_root1_lt_root2`, `isTopPositiveSubset_tfTwoBox_one_of_root1_lt_root2`, `tfTwoBox_nonoverlap_line335_counterexample`, `isTopPositiveSubset_tfTwoBox_of_root2_lt_root1`, `tfTwoBox_figure1_roots_overlap`, `tfTwoBox_figure2_roots_disjoint` |
| Section 5: Symmetric Model & Algorithm 3 | 350–452 | `Papers.arxiv_2608_29390.SymmetricModel` | `tfSymmMarginalProb_eq_div_choose`, `tfSymmCellPosterior`, `tfSymmPosteriorProb_eq_tfSymmCellPosterior` (Proposition 3), `strictAntiOn_tfSymmCellPosterior`, `tfAlphaMinus`, `tfAlphaPlus`, `tfSymmEmptyBoxProb_eq_tfAlphaMinus`, `tfSymmEmptyBoxProb_eq_tfAlphaPlus` (Proposition 4), `mul_tfAlphaMinus_add_mul_tfAlphaPlus`, `IsAlgorithmThreeStrategy`, `algorithmThreeStrategy`, `isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy`, `tfOptimalReward_eq_sum_of_algorithmThree` (Theorem 2) |
| Section 6.1: Extension I (Identify All Boxes) | 457–477 | `Papers.arxiv_2608_29390.IdentifyBoxes` | `tfAllBoxesPayoff`, `IsAllBoxesOptimalAlloc`, `allBoxesOptimalAlloc`, `tfAllBoxesStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc`, `tfAllBoxesRandStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc`, `tfAllBoxesOptimalReward`, `tfAllBoxesOptimalReward_eq_sum_max`, `tfAllBoxesOptimalReward_line465_counterexample`, `isAllBoxesOptimalAlloc_uniform_iff` |
| Section 6.2: Extension II (Identify Exactly $m$ Boxes) | 478–507 | `Papers.arxiv_2608_29390.IdentifyBoxes` | `TFSubsetCard`, `tfSubsetHitProb`, `tfExactMBoxesPayoff`, `IsExactMBoxesOptimalSubset`, `exactMBoxesOptimalSubset`, `tfExactMBoxesStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset`, `tfExactMBoxesRandStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset`, `tfExactMBoxesOptimalReward_eq_sum_max`, `tfExactMBoxes_greedy_alpha_counterexample`, `isExactMBoxesOptimalSubset_uniform_iff`, `isExactMBoxesOptimalSubset_uniform_of_eq`, `isExactMBoxesOptimalSubset_uniform_of_rule`, `isExactMBoxesOptimalSubset_uniform_eq_counterexample` |
| Section 6.3: Extension III (Random Number of Objects) | 508–573 | `Papers.arxiv_2608_29390.RandomObjects`, `Papers.arxiv_2608_29390.RandomObjectsUniform` | `TFRandAllocation`, `tfObjectCount`, `tfTwoStepPrior`, `tfRandJointProb`, `tfRandMarginalProb`, `tfRandPosteriorProb`, `tfRandEmptyBoxProb`, `tfExpectedObjectCount`, `tfPostExpectedObjectCount`, `sum_tfRandEmptyBoxProb_eq_sub`, `IsRandAlgorithmOneStrategy`, `randAlgorithmOneStrategy`, `tfRandObjStrategyExpectedReward_le_of_isRandAlgorithmOneStrategy`, `tfCondUniformPrior`, `tfPostObjectCountProb`, `tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_zero`, `tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_one` (Proposition 5), `tfRandUniformPrior`, `iIndepFun_fst_coord_tfRandUniformMeasure`, `iIndepFun_snd_coord_tfRandUniformMeasure`, `tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_zero`, `tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_one`, `tfRandOptimalReward_eq_sum_tfRandUniformPrior`, `sum_tfRandEmptyBoxProb_line514_counterexample` |
