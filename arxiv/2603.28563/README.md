# Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection (`arXiv:2603.28563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, algorithms, false-alarm guarantees, expected detection delay bounds, first-order asymptotic optimality theorems, and information-theoretic converse lower bound from *Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection* (`arXiv:2603.28563v1`). All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source `arxiv.tex` (`arXiv:2603.28563v1`, *Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection* by Yu-Han Huang, Argyrios Gerogiannis, Subhonmesh Bose, and Venugopal V. Veeravalli), together with compiling counterexamples on concrete unit-variance Gaussian `BanditQCDModel` instances and the amended statements proved in the formalization.

---

### 1. Unaffected-Arm Sub-Optimality Gap Definition in Lemma 2 and Lemma 4

* **Source location**: `arxiv.tex` (`arXiv:2603.28563v1`), Proof of Lemma 2 (, Eq. `(25)`, line 626) and Proof of Lemma 4 (, Eq. `(34)`, line 802).
* **Note**: In both proofs, the sub-optimality gap of arm $a \in [K]$ is written uniformly as $\Delta_a = I_{\mathcal{A}} - D(f_{a,1} \,\|\, f_{a,0})$ for all $a \in [K]$. After the change point $\nu$, an unaffected arm $a \notin \mathcal{A}$ continues to generate observations from $f_{a,0}$, so its log-likelihood ratio $\mathrm{LLR}(a, X_{a,n})$ has mean $-D(f_{a,0} \,\|\, f_{a,1}) < 0$ rather than $+D(f_{a,1} \,\|\, f_{a,0}) > 0$. Consequently, whenever an unaffected arm $a \notin \mathcal{A}$ satisfies $D(f_{a,1} \,\|\, f_{a,0}) \ge I_{\mathcal{A}}$, the expression $I_{\mathcal{A}} - D(f_{a,1} \,\|\, f_{a,0})$ is non-positive ($\Delta_a \le 0$), leading to division by zero when $D(f_{a,1} \,\|\, f_{a,0}) = I_{\mathcal{A}}$ and preventing direct application of the UCB regret bound $3 + 16 \log W / \Delta_a^2$ when $D(f_{a,1} \,\|\, f_{a,0}) > I_{\mathcal{A}}$.
* **Counterexample**: In `Papers.arxiv_2603_28563.erratum1_unaffected_arm_gap_counterexample` (`Papers/arxiv_2603_28563/WitnessesAndErrata.lean`), on the two-arm unit-variance Gaussian model `gaussianModel2` with pre-change law $\mathcal{N}(0, 1)$, post-change means $\mu = (1, 2)$, and affected subset $\mathcal{A} = \{0\}$, we have $I_{\mathcal{A}} = D(f_{0,1} \,\|\, f_{0,0}) = 1/2$ and $D(f_{1,1} \,\|\, f_{1,0}) = D(f_{1,0} \,\|\, f_{1,1}) = 2$, so $I_{\mathcal{A}} - D(f_{1,1} \,\|\, f_{1,0}) = -3/2 < 0$, whereas the true post-change mean gap is $I_{\mathcal{A}} - (-D(f_{1,0} \,\|\, f_{1,1})) = 5/2 > 0$.
* **Formalized statement**: Define the post-change expected LLR of arm $a$ as $\mu_{a,\mathcal{A}} = D(f_{a,1} \,\|\, f_{a,0})$ for $a \in \mathcal{A}$ and $\mu_{a,\mathcal{A}} = -D(f_{a,0} \,\|\, f_{a,1})$ for $a \notin \mathcal{A}$ (`BanditQCDModel.armMean`), and define $\Delta_a = I_{\mathcal{A}} - \mu_{a,\mathcal{A}}$ (`BanditQCDModel.armGap`). Under `HasSubgaussianLLR`, $-D(f_{a,0} \,\|\, f_{a,1}) < 0 < I_{\mathcal{A}}$, so $\Delta_a > I_{\mathcal{A}} > 0$ for every unaffected arm $a \notin \mathcal{A}$.

---

### 2. Multiplicity of Optimal Affected Arms in Per-Arm `PA-UCB-CuSum` (Theorem 2 and Lemma 4)

* **Source location**: `arxiv.tex` (`arXiv:2603.28563v1`), Theorem 2 (, Eq. `(19)`, lines 341–346) and Proof of Lemma 4 (, Eq. `(34)`–`(38)`, lines 795–839).
* **Note**: Theorem 2 and Lemma 4 fix $a^* \in \arg\max_{a \in [K]} D(f_{a,1} \,\|\, f_{a,0})$ (which should maximize over $a \in \mathcal{A}$) and lower-bound the expected single-arm block LLR $\mathbb{E}[Y_{a^*, i} \mid \mathcal{G}_{i-1}]$ by $W I_{\mathcal{A}} - I_{\mathcal{A}} \sum_{a : \Delta_a > 0} (3 + 16 \log W / \Delta_a^2)$, omitting other arms in $\mathcal{A}^* = \{a \in \mathcal{A} : D(f_{a,1} \,\|\, f_{a,0}) = I_{\mathcal{A}}\}$. Every arm $a \in \mathcal{A}^*$ has $\Delta_a = 0$, so its pulls are not penalized by the UCB regret sum, yet pulls of another optimal affected arm $a' \in \mathcal{A}^* \setminus \{a^*\}$ contribute $0$ to the single-arm CuSum statistic $C_{a^*}(n)$. When $m_{\mathrm{opt}} = |\mathcal{A}^*| \ge 2$, the $W$ pulls in a block split across $\mathcal{A}^*$, reducing the single-arm drift bound to $W (I_{\mathcal{A}} / m_{\mathrm{opt}})$ and scaling the asymptotic $\mathrm{WADD}$ upper bound by $m_{\mathrm{opt}}$.
* **Counterexample**: In `Papers.arxiv_2603_28563.erratum2_tied_optimal_arms_counterexample` (`Papers/arxiv_2603_28563/WitnessesAndErrata.lean`), on the three-arm unit-variance Gaussian model `gaussianModel3` with $\mu = (1, 2, 2)$ and $\mathcal{A} = \{1, 2\}$, both arms `1` and `2` belong to $\mathcal{A}^*$ ($m_{\mathrm{opt}} = 2$, $I_{\mathcal{A}} = 2$) with $\Delta_1 = \Delta_2 = 0$; under a causal policy alternating evenly between arms `1` and `2` across a block of length $W = 2m$, the single-arm block LLR on arm `1` equals $2m = (W/2) I_{\mathcal{A}} < W I_{\mathcal{A}}$.
* **Formalized statement**: Parameterize the general upper bound by $m_{\mathrm{opt}} = |\mathcal{A}^*|$ (`optimalAffectedArms`), yielding $\limsup \mathrm{WADD} / (m_{\mathrm{opt}} \log \gamma / I_{\mathcal{A}}) \le 1$ (`paUcbCuSum_asymptotic_bound_general`), and recover the sharp constant $1$ when $\mathcal{A}^* = \{a^*\}$ is a singleton (`paUcbCuSum_asymptotic_optimality_of_unique`).

---

### 3. Off-Diagonal Indicator Dropping and Variance Scaling in Second-Moment Bounds (Lemma 2 and Lemma 4)

* **Source location**: `arxiv.tex` (`arXiv:2603.28563v1`), Proof of Lemma 2 (, Eq. `(26)`, line 667) and Proof of Lemma 4 (, Eq. `(39)`, line 847).
* **Note**: In expanding $\mathbb{E}[Y_{a^*, i}^2 \mid \mathcal{G}_{i-1}] = \sum_{j, k} \mathbb{E}[\mathbb{I}\{A_j = a^*\} \mathbb{I}\{A_k = a^*\} \mathrm{LLR}(a^*, X_{a^*,j}) \mathrm{LLR}(a^*, X_{a^*,k}) \mid \mathcal{G}_{i-1}]$, both proofs drop the indicators $\mathbb{I}\{A_j = a^*\} \mathbb{I}\{A_k = a^*\} \le 1$ term-by-term. Because $\mathrm{LLR}(a^*, X_{a^*,j})$ takes both positive and negative values, a cross-term product $\mathrm{LLR}(a^*, X_{a^*,j}) \mathrm{LLR}(a^*, X_{a^*,k})$ can be strictly negative, in which case dropping a zero indicator reverses the inequality. In addition, unaffected arms $a \notin \mathcal{A}$ follow $f_{a,0}$ with two-sided sub-Gaussian proxy $v' \ge v$, and the block second moment scales as $O(W^2)$.
* **Counterexample**: In `Papers.arxiv_2603_28563.erratum3_off_diagonal_indicator_counterexample` (`Papers/arxiv_2603_28563/WitnessesAndErrata.lean`), on `gaussianModel2` at arm $a^* = 1$ ($\mu_1 = 2$) with observations $x_0 = 2$ and $x_1 = 0$, we have $\mathrm{LLR}(1, 2) = 2$ and $\mathrm{LLR}(1, 0) = -2$; when $A_0 = 0 \ne 1$ and $A_1 = 1$, the indicator-weighted product is $0 \cdot 2 \cdot 1 \cdot (-2) = 0$, whereas dropping the indicators gives $2 \cdot (-2) = -4 < 0$.
* **Formalized statement**: Bound the block second moment directly via Cauchy–Schwarz $(\sum_{t=1}^W Z_t)^2 \le W \sum_{t=1}^W Z_t^2$ using the two-sided sub-Gaussian second-moment bound $\mathbb{E}[Z_t^2 \mid \mathcal{G}_{i-1}] \le \max(v, v') + I_{\mathcal{A}}^2$ (`HasSubgaussianLLR.exists_twoSidedSubgaussianLLR`), yielding $\mathbb{E}[Y_i^2 \mid \mathcal{G}_{i-1}] \le W^2 (\max(v, v') + I_{\mathcal{A}}^2)$ in `repaired_lemma2_delay_zero_le_explicit` and `lemma4_delay_zero_le_of_twoSided`.

## Source & Attribution

* **Title**: *Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change Detection*
* **Authors**: Yu-Han Huang, Argyrios Gerogiannis, Subhonmesh Bose, Venugopal V. Veeravalli
* **Identifier**: `arXiv:2603.28563` (`v1`, submitted 2026-03-30, updated 2026-03-31; <https://arxiv.org/abs/2603.28563>)
* **Original Copyright**: Copyright © 2026 the author(s)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
* **Adaptation Notice**: AI-generated Lean 4 translation and formalization of the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2603.28563v1`; no endorsement by the original authors is implied.

## Formalization Scope

* **Included (Sections 1–5 and Appendices A–B)**:
  * Multi-channel bandit quickest change detection model (`BanditQCDModel`), per-channel log-likelihood ratios, forward and reverse Kullback–Leibler divergences, and one-sided / two-sided $v$-sub-Gaussian LLR regularity (`HasSubgaussianLLR`, `HasTwoSidedSubgaussianLLR`, including the change-of-measure construction of a two-sided sub-Gaussian proxy under the pre-change law).
  * Infinite-horizon product probability spaces (`SampleSpace`, `preLaw`, `postLaw`), causal observation filtrations (`ControlPolicy.filtration`), mean time to false alarm (`mtfa`), and Lorden worst-case expected detection delay (`wadd`).
  * Windowed UCB index and restarted UCB action schedules (`ucbArgmax`, `restartedUCB`) together with non-asymptotic two-variance finite-horizon sub-optimal arm pull and pseudo-regret bounds (`ucb_pullCount_subopt_le_two_var`, `ucb_regret_le_two_var`).
  * Second-moment level-crossing expected hitting-time bound for adapted processes (`expected_levelCrossingTime_le`) and asymptotic window-scaling limits (`asymptotic_window_delay_bound`).
  * `UCB-CuSum` algorithm (`cuSumStat`, `cuSumStoppingTime`, `ucbCuSumPolicy`), Lorden false-alarm lower bound $\mathrm{MTFA} \ge \exp(b)$ (`ofReal_exp_le_mtfa_cuSumStoppingTime`), Lemma 1 post-change conditioning reduction (`lemma1_condExp_delay_le`, `wadd_cuSum_le_add_delay_zero`), amended Lemma 2 immediate-change delay bound (`repaired_lemma2_delay_zero_le`), and Theorem 1 first-order asymptotic optimality (`ucbCuSum_asymptotic_optimality`, `ucbCuSum_wadd_ratio_eventually`).
  * Information-theoretic converse lower bound (`wadd_converse_lower_bound`) showing $\mathrm{WADD} \ge (1 - \varepsilon)\log \gamma / I_{\mathcal{A}}$ for all causal policies and stopping times with $\mathrm{MTFA} \ge \gamma$, and exact asymptotic ratio convergence to $1$ (`ucbCuSum_delay_ratio_tendsto`).
  * Per-Arm `PA-UCB-CuSum` algorithm (`paCuSumStat`, `paCuSumStoppingTime`, `paUcbCuSumPolicy`), Shiryaev–Roberts supermartingale false-alarm bound $\mathrm{MTFA} \ge \exp(b)/K$ (`ofReal_exp_le_mtfa_paCuSumStoppingTime`), Lemma 3 post-change reduction (`lemma3_condExp_delay_le`, `wadd_paCuSum_le_add_delay_zero`), amended Lemma 4 (`lemma4_delay_zero_le`), and amended Theorem 2 (`paUcbCuSum_asymptotic_bound_general`, `paUcbCuSum_asymptotic_optimality_of_unique`).
  * Unknown-distribution `PA-UCB-GLR` definitions (`bernoulliGLR`, `paUcbGlrIndex`, `paUcbGlrPolicy`, `paUcbGlrStat`, `paUcbGlrStoppingTime`) and stopping-time measurability (`isStoppingTime_paUcbGlrStoppingTime`).
  * Concrete unit-variance Gaussian intended-domain witnesses (`gaussianBanditModel`, `gaussianModel2`, `gaussianModel3`) and compiling counterexamples for the three source discrepancies documented in `## Formalization Notes`.
* **Not Formalized**:
  * Section 5 in `arXiv:2603.28563v1` presents the unknown-distribution `PA-UCB-GLR` algorithm heuristically and states no formal theorems; accordingly, Section 5 is formalized at the level of definitions and stopping-time measurability.
  * Section 6 consists of numerical simulation experiments and plots, which are omitted.

## Module Structure

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_28563/ProblemFormulation.lean` | Section 2 | `BanditQCDModel`, `preMeasure`, `postMeasure`, `llr`, `klDiv`, `revKlDiv`, `HasSubgaussianLLR`, `HasTwoSidedSubgaussianLLR` |
| `Papers/arxiv_2603_28563/SampleSpace.lean` | Section 2 | `SampleSpace`, `preLaw`, `postLaw`, `ControlPolicy`, `maxKL`, `armMean`, `armGap`, `mtfa`, `delayRV`, `wadd` |
| `Papers/arxiv_2603_28563/UCBPolicy.lean` | Sections 3.1–3.2 | `pullCount`, `empMean`, `ucbIndex`, `ucbArgmax`, `restartedUCB`, causality & measurability |
| `Papers/arxiv_2603_28563/BanditRegret.lean` | Appendices A–B | Two-variance finite-horizon windowed UCB sub-optimal pull and regret bounds |
| `Papers/arxiv_2603_28563/LevelCrossing.lean` | Appendices A–B | Second-moment level-crossing expectation bound and window-scaling asymptotic limits |
| `Papers/arxiv_2603_28563/UCBCuSum.lean` | Section 3.1, App. A | `cuSumStat`, `cuSumStoppingTime`, `ucbCuSumPolicy`, $\mathrm{MTFA} \ge \exp(b)$, Lemma 1 |
| `Papers/arxiv_2603_28563/UCBCuSumOptimality.lean` | Section 3.1, App. A | Amended Lemma 2 (`repaired_lemma2_delay_zero_le`) and Theorem 1 (`ucbCuSum_asymptotic_optimality`) |
| `Papers/arxiv_2603_28563/ConverseLowerBound.lean` | Section 3.1 | Converse lower bound (`wadd_converse_lower_bound`) and exact ratio limit (`ucbCuSum_delay_ratio_tendsto`) |
| `Papers/arxiv_2603_28563/PAUCBCuSum.lean` | Section 3.2, App. B | `paCuSumStat`, `paCuSumStoppingTime`, `paUcbCuSumPolicy`, $\mathrm{MTFA} \ge \exp(b)/K$, Lemma 3 |
| `Papers/arxiv_2603_28563/PAUCBCuSumOptimality.lean` | Section 3.2, App. B | `optimalAffectedArms`, amended Lemma 4 (`lemma4_delay_zero_le`), amended Theorem 2 |
| `Papers/arxiv_2603_28563/UnknownDistributions.lean` | Section 5 | `bernoulliGLR`, `paUcbGlrIndex`, `paUcbGlrPolicy`, `paUcbGlrStat`, `paUcbGlrStoppingTime` |
| `Papers/arxiv_2603_28563/WitnessesAndErrata.lean` | Sections 2–5, App. A–B | Gaussian models `gaussianModel2`/`gaussianModel3`, non-vacuity instantiations, formalization notes counterexamples |
| `Papers/arxiv_2603_28563.lean` | All | Root export module re-exporting all 12 submodules |
