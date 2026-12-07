# Three-Layer Intersecting Temperate Families (`arXiv:2609.24747`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kada Williams, *"Three-Layer Intersecting Temperate Families"* (`arXiv:2609.24747`). All definitions, intermediate lemmas, and main theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms.

## Formalization Notes

Source inspected: `main_3_.tex` (`arXiv:2609.24747`, Kada Williams, *"Three-Layer Intersecting Temperate Families"*).

---

### 1. Non-Lightning Maximizers at the Boundary Case $k = 2$ ($n = 4$)

- **Source location**: `main_3_.tex`, Abstract (lines 35–37), Section 1 (line 48, which states the conjecture for $n = 2k$ with $k \ge 2$), Section 2 (line 72), Section 3 (line 76), and Section 5 (lines 160–163) in `arXiv:2609.24747`.
- **Note**: While the cardinality upper bound
  $$|\mathcal{A}| \le \frac{1}{2}\binom{2k}{k} + \binom{2k}{k + 1} + \binom{2k - 1}{k + 2}$$
  holds for every $k \ge 1$, the uniqueness statement that every largest intersecting temperate subfamily $\mathcal{A} \subseteq [2k]^{(k)} \cup [2k]^{(k + 1)} \cup [2k]^{(k + 2)}$ is a lightning requires $k \ge 3$ (or $k \neq 2$) rather than $k \ge 2$. At $k = 2$ ($n = 4$), $\binom{2k - 1}{k + 2} = \binom{3}{4} = 0$ (so the denominator $k(k + 1)(k - 2)$ in Section 5, line 157 vanishes, and the $(k + 2)$-layer of any maximizer is empty, imposing no Kruskal–Katona shadow avoidance constraint on the $k$-layer). On $[4] = \{1, 2, 3, 4\}$, the family
  $$\mathcal{A} = \{\{2, 3\}, \{2, 4\}, \{3, 4\}\} \cup [4]^{(3)}$$
  is an intersecting temperate subfamily of $[4]^{(2)} \cup [4]^{(3)} \cup [4]^{(4)}$ of maximum cardinality $3 + 4 = 7 = \frac{1}{2}\binom{4}{2} + \binom{4}{3} + \binom{3}{4}$, yet is not a lightning centered at any element of $[4]$.
- **Lean counterexample**: `Papers.arxiv_2609_24747.exists_nonLightning_maximizer_fin_four` (and `Papers.arxiv_2609_24747.triangleThreeLayer_ne_lightning`) in `Papers/arxiv_2609_24747/ShadowRigidity.lean`.
- **Amended statements**:
  - Unconditional upper bound for all $k \ge 1$: `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard` and `Papers.arxiv_2609_24747.card_le_half_choose_add` (`Papers/arxiv_2609_24747/MainTheorem.lean`).
  - Exact lightning uniqueness for all $k \ge 3$ (and all $k \ge 1$ with $k \neq 2$): `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_iff_exists_lightning`, `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two`, and `Papers.arxiv_2609_24747.isLargestThreeLayer_iff_exists_lightning` (`Papers/arxiv_2609_24747/MainTheorem.lean`).
  - Complete two-family classification of maximizers at $k = 2$: `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_two_iff` and `Papers.arxiv_2609_24747.isLargestThreeLayer_two_iff` (`Papers/arxiv_2609_24747/ShadowRigidity.lean`, `Papers/arxiv_2609_24747/MainTheorem.lean`).

---

### 2. Omitted Middle-Layer Slack Term in the Intermediate Reduction for $\alpha < 1 / 2$

- **Source location**: `main_3_.tex`, Section 3 (lines 82–86) and Section 5 (lines 156–158) in `arXiv:2609.24747`.
- **Note**: In Section 3 (line 82), rewriting $|\mathcal{A}| \le \frac{1}{2}\binom{2k}{k} + \binom{2k}{k + 1} + \binom{2k - 1}{k + 2}$ drops the nonnegative middle-layer slack $(\frac{1}{2} - \alpha)\binom{2k}{k} = \frac{1}{2}\binom{2k}{k} - |\mathcal{A} \cap [2k]^{(k)}|$, stating the stronger intermediate inequalities $|[2k]^{(k + 1)} \setminus \mathcal{A}| \ge |\mathcal{A} \cap [2k]^{(k + 2)}| - \binom{2k - 1}{k + 2}$ and $\sum_{|A| = k + 2} (1 - m_A / \binom{k + 1}{2})^2 \le \binom{2k - 1}{k + 2}$, and concluding in Section 5 (lines 157–158) that for $\alpha \in [0, 1 / 2]$ the rational quadratic
  $$q_k(\alpha) = \frac{8(k + 2)(2k - 1)\alpha^2 - 2(k + 2)(k^2 + 5k - 2)\alpha + 2k^2(k + 1)}{k(k + 1)(k - 2)}$$
  is bounded above by $1$ and attains its maximum $1$ at $\alpha = 1 / 2$. For $k \ge 3$ and $\alpha \in [0, 1 / 2)$, however, $q_k(\alpha) > 1$ (for instance $q_k(0) = \frac{2k}{k - 2} = 6$ when $k = 3$, so $1$ at $\alpha = 1 / 2$ is its minimum on $[0, 1 / 2]$), and the unadjusted combinatorial inequalities fail on the intersecting temperate three-layer family $\mathcal{A} = [6]^{(4)} \cup [6]^{(5)}$ ($k = 3$, $\alpha = 0$), where $|[6]^{(4)} \setminus \mathcal{A}| = 0 < 5 = |\mathcal{A} \cap [6]^{(5)}| - \binom{5}{5}$ and $\sum_{|A| = 5} (1 - m_A / 6)^2 = 6 > 1 = \binom{5}{5}$. Retaining the slack term $(\frac{1}{2} - \alpha)\binom{2k}{k}$ repairs the reduction cleanly without altering any of the spectral estimates: the total excess is bounded by
  $$-\left(\frac{1}{2} - \alpha\right)\left(\frac{2}{k + 1} + \frac{4(k - 1)(2k - 1)}{k(k + 1)^2}\alpha\right)\binom{2k}{k} \le 0,$$
  which establishes the main cardinality bound and forces $\alpha = 1 / 2$ whenever equality holds.
- **Lean counterexample**: `Papers.arxiv_2609_24747.exists_threeLayer_intermediate_bound_counterexample_fin_six` in `Papers/arxiv_2609_24747/ThreeLayerBound.lean`.
- **Amended statements**: `Papers.arxiv_2609_24747.sum_one_sub_subCountK_sq_div_le_quadratic`, `Papers.arxiv_2609_24747.middle_slack_add_sum_sq_sub_choose_le`, `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard_of_three_le`, and `Papers.arxiv_2609_24747.eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le` (`Papers/arxiv_2609_24747/ThreeLayerBound.lean`).

---

### 3. Summand Shorthand in Lemma 5

- **Source location**: `main_3_.tex`, Section 4, Lemma 5 (line 135) in `arXiv:2609.24747`.
- **Note**: After stating that the spectral decomposition of $u^2 d^2$ on $V_k$ is $\bigoplus_{j = 0}^k u^{k - j} W_j$, the second sentence writes *"On $W_{k - j}$, the map $u^2 d^2$ scales by $(j + 2)(j + 1)j(j - 1) = 24\binom{j + 2}{4}$."* As confirmed by the accompanying proof (lines 139–143, which evaluates $u^2 d^2 (u^{k - j} \mathbf{x})$ for $\mathbf{x} \in W_j$), $W_{k - j}$ here is shorthand for the lifted summand $u^j W_{k - j} \le V_k$: on $W_{k - j} \le V_{k - j}$ itself, $d$ vanishes by definition so $u^2 d^2 = 0$ (which differs from $24\binom{j + 2}{4}$ whenever $j \ge 2$).
- **Lean counterexample**: `Papers.arxiv_2609_24747.exists_kerSubspace_upOp_sq_downOp_sq_ne_fin_four` in `Papers/arxiv_2609_24747/HypercubeSpectrum.lean`.
- **Amended statements**: `Papers.arxiv_2609_24747.upOp_sq_downOp_sq_of_mem_harmonicPiece` and `Papers.arxiv_2609_24747.upOp_sq_downOp_sq_of_mem_harmonicPiece_sub` (`Papers/arxiv_2609_24747/HypercubeSpectrum.lean`).

## Source & Attribution

- **Title**: *Three-Layer Intersecting Temperate Families*
- **Author(s)**: Kada Williams
- **Copyright**: Copyright © 2026 Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24747 (`arXiv:2609.24747v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $\alpha$ be a finite ground set of cardinality $n$. A set family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is *temperate* (`IsTemperate`) if every $A \in \mathcal{A}$ contains at most $|A|$ proper subsets belonging to $\mathcal{A}$, and *intersecting* (`Set.Intersecting`) if $A \cap B \neq \emptyset$ for all $A, B \in \mathcal{A}$. For $n = 2k$ and $a \in \alpha$, the *lightning* centered at $a$ (`lightning k a`) consists of all $k$-subsets containing $a$, all $(k + 1)$-subsets, and all $(k + 2)$-subsets avoiding $a$, and has cardinality

$$\mathrm{maxThreeLayerCard}(k) = \frac{1}{2}\binom{2k}{k} + \binom{2k}{k + 1} + \binom{2k - 1}{k + 2}.$$

This formalization covers all five sections of `arXiv:2609.24747` on arbitrary finite ground types $\alpha$ of the stated cardinality:

1. **Unconditional Three-Layer Upper Bound ($k \ge 1$)**: Every intersecting temperate subfamily $\mathcal{A} \subseteq \alpha^{(k)} \cup \alpha^{(k + 1)} \cup \alpha^{(k + 2)}$ on $|\alpha| = 2k$ satisfies $|\mathcal{A}| \le \frac{1}{2}\binom{2k}{k} + \binom{2k}{k + 1} + \binom{2k - 1}{k + 2}$ (`card_le_maxThreeLayerCard`, `card_le_half_choose_add`).
2. **Uniqueness of Lightnings ($k \ge 3$ and $k = 1$) and $k = 2$ Classification**: For every $k \ge 3$ (and for $k = 1$), equality holds if and only if $\mathcal{A} = \mathrm{lightning}\ k\ a$ for some $a \in \alpha$ (`card_eq_maxThreeLayerCard_iff_exists_lightning`, `card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two`, `isLargestThreeLayer_iff_exists_lightning`). At the boundary parameter $k = 2$ ($|\alpha| = 4$, where $\binom{2k - 1}{k + 2} = \binom{3}{4} = 0$), the maximum cardinality $7$ is attained precisely by the four lightnings and the four families $T^{(2)} \cup \alpha^{(3)}$ with $|T| = 3$ (`card_eq_maxThreeLayerCard_two_iff`, `isLargestThreeLayer_two_iff`; see `## Formalization Notes`).
3. **Odd-Sunflowers, Lubell Chain Bound, and Odd-$n$ Maximum**: Odd-sunflower-free families are $3$-sunflower-free and temperate (`isRSunflowerFree_three_of_isOddSunflowerFree`, `isTemperate_of_isOddSunflowerFree`); every nonempty-member temperate family satisfies $\sum_{A \in \mathcal{A}} \binom{n}{|A|}^{-1} \le 2$ (`sum_one_div_choose_le_two`); and for $n = 2k - 1$ ($k \ge 1$), every intersecting temperate family has cardinality at most $\binom{2k - 1}{k} + \binom{2k - 1}{k + 1}$, attained by $\alpha^{(k)} \cup \alpha^{(k + 1)}$ (`card_le_choose_add_choose_of_odd`, `oddTwoLayer_props`).
4. **Hypercube Spectral Decomposition over $\mathbb{Q}$**: Full formalization of the upward/downward operators $u, d$ on $\mathbb{Q}^{2^\alpha}$, the commutator $(d \circ u - u \circ d)|_{V_k} = (n - 2k)\,\mathrm{id}_{V_k}$, the orthogonal decomposition $V_k = \bigoplus_{j = 0}^k u^{k - j} W_j$ for $k \le n / 2$, and the eigenvalue $24\binom{j + 2}{4}$ of $u^2 d^2$ (and $d^2 u^2$) on $u^j W_{k - j}$ when $n = 2k$.

## Module Organization

All paper-specific declarations reside inside `namespace Papers.arxiv_2609_24747` and are re-exported by `Papers/arxiv_2609_24747.lean`:

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_24747/TemperateChains.lean` | Sections 1–2, 3 (defs) | `IsTemperate`, `IsRSunflower`, `IsOddSunflower`, $\mathbb{F}_2$ odd-sunflower-free lemma, Lemma 1 (`sum_one_div_choose_le_two`), complementary pairs, odd-$n$ maximum theorem, `threeLayer`, `lightning`, `maxThreeLayerCard` |
| `Papers/arxiv_2609_24747/HypercubeSpectrum.lean` | Section 4 | `cubeInner`, `layerSubspace`, `upOp`, `downOp`, `upLayerOp`, `downLayerOp`, Lemma 2 (`downOp_upOp_sub_upOp_downOp`), `kerSubspace`, Lemma 3 (`downOp_upOp_pow_of_mem_kerSubspace`), Lemma 4 (`iSup_harmonicPiece_eq_layerSubspace`), `harmonicComp`, Lemma 5 (`upOp_sq_downOp_sq_of_mem_harmonicPiece`), level-$0$/$1$ harmonic structure |
| `Papers/arxiv_2609_24747/ThreeLayerBound.lean` | Sections 3, 4–5 (bound) | `subCountK`, double-counting reduction, `layerIndicator`, `middleDensity`, `balancedVec`, `antisymProj`, spectral upper bound, repaired quadratic excess bound, `card_le_maxThreeLayerCard_of_three_le`, `eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le` |
| `Papers/arxiv_2609_24747/ShadowRigidity.lean` | Section 5 (rigidity & $k \le 2$) | Two-step Kruskal–Katona shadow avoidance rigidity (`exists_avoiding_element_of_shadow_two_avoidance`), complete $k = 1$ bound and uniqueness, `triangleThreeLayer`, $k = 2$ bound, `Fin 4` non-lightning maximizer witness, and sharp $k = 2$ classification |
| `Papers/arxiv_2609_24747/MainTheorem.lean` | Abstract & Section 5 | Headline theorems `card_le_maxThreeLayerCard`, `card_le_half_choose_add`, `card_eq_maxThreeLayerCard_iff_exists_lightning`, `IsLargestThreeLayer`, `isLargestThreeLayer_iff_exists_lightning`, `isLargestThreeLayer_two_iff`, `lightning_injective`, and `Fin 6` witness |
