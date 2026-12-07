# Formalization of *Extremal $t$-intersecting Families of Permutations for Large $t$* (`arXiv:2605.26051v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Target source: Pitchayut Saengrungkongka, *Extremal $t$-intersecting Families of Permutations for Large $t$*, `arXiv:2605.26051v1` (`permutations_paper_57.tex`, submitted 2026-05-25).

Six statement discrepancies in the compiled source text were identified during formalization, each witnessed by a compiling Lean counterexample satisfying all standing assumptions of the corresponding statement and accompanied by the sharp amended bound used downstream.

### 1. Index Orientation in `\label{lem:binom_bound_2}` (`permutations_paper_57.tex`, lines 552–569)

- **Compiled source statement**: Writes the hypothesis $a > b$ together with $x \ge 2b$ and the double inequality
  $$\left(\frac{x}{b} - 1\right)^{b - a} \binom{x}{a} < \binom{x}{b} < \left(\frac{x}{a}\right)^{b - a} \binom{x}{a}.$$
- **Note**: The proof expands $\binom{x}{b} / \binom{x}{a}$ as a rising product from $a + 1$ to $b$, which assumes $a < b$. When $a > b$, the exponent $b - a < 0$ is negative and reverses the inequality direction.
- **Lean witness**: [`Estimates.choose_lt_and_gt_counterexample`](Papers/arxiv_2605_26051/Estimates.lean) at `a = 2`, `b = 1`, `x = 10` (`1 ≤ a`, `1 ≤ b`, `b < a`, `2 * b ≤ x`), where $\binom{10}{1} = 10 > 9 = (10 / 2)^{1 - 2} \binom{10}{2}$.
- **Amended formalization**: [`Estimates.choose_gt_and_lt_of_lt`](Papers/arxiv_2605_26051/Estimates.lean) proves the original inequality for $1 \le a < b \le x$ with $x \ge 2b$, and [`Estimates.choose_lt_and_gt_of_lt`](Papers/arxiv_2605_26051/Estimates.lean) proves the reversed downward inequality
  $$\left(\frac{x}{b}\right)^{-(a - b)} \binom{x}{a} < \binom{x}{b} < \left(\frac{x}{a} - 1\right)^{-(a - b)} \binom{x}{a}$$
  for $1 \le b < a < x$ (with $b = 0$ covered by [`Estimates.choose_le_inv_div_sub_one_pow_mul_choose`](Papers/arxiv_2605_26051/Estimates.lean)), matching the paper's downstream uses at lines 1972 and 2169.

### 2. Missing $r \delta > 1$ and Nonemptiness Hypotheses in `\label{lem:spread}` (`permutations_paper_57.tex`, lines 789–801)

- **Compiled source statement**: States that for any $r$-spread family $\mathcal{F} \subseteq \binom{[N]}{\le n}$ with $r > 0$ and $0 < \delta < 1/m$, the $m \delta$-biased random subset $W$ satisfies
  $$\mathbb{P}(\exists F \in \mathcal{F},\, F \subseteq W) \ge 1 - n \left(\frac{5}{\log_2(r\delta)}\right)^m.$$
- **Note**: When $r \delta \le 1$, $\log_2(r \delta) \le 0$ so $(5 / \log_2(r\delta))^m$ can still be positive (for even $m$) while the right-hand side approaches $1$ for tiny $r$, exceeding $\mathbb{P}(\exists F \in \mathcal{F},\, F \subseteq W)$. In addition, $\mathcal{F} = \emptyset$ makes the $r$-spreadness bound hold vacuously while the left-hand side is $0$.
- **Lean witness**: [`SpreadLemma.spread_lemma_counterexample_small_r_delta`](Papers/arxiv_2605_26051/SpreadLemma.lean) exhibits `N = n = m = 2`, `δ = 1 / 4`, `r = 2 ^ (-10 : ℤ)`, and `ℱ = {{0, 1}}`, where `ℱ` is `r`-spread of uniform size `2`, `0 < m * δ < 1`, and `pBiasedMeasure (1/2) {W | ∃ F ∈ ℱ, F ⊆ W} = 1 / 4 < 94 / 144 = 1 - 2 * (5 / Real.logb 2 (r * δ)) ^ 2`.
- **Amended formalization**: [`SpreadLemma.spread_lemma_pBiasedMeasure`](Papers/arxiv_2605_26051/SpreadLemma.lean) assumes nonemptiness (via `Finset.IsRSpread`) and `1 < r * δ` (satisfied in all downstream applications, where $r \ge 2^{12} \log_2(2n)$).

### 3. Superset vs. Subset Removal in `\label{subsec:peeling}` (`permutations_paper_57.tex`, lines 1376–1378)

- **Compiled source statement**: Defines simplification Operation 1 as: "If there exist $T_1, T_2 \in \mathcal{S}$ such that $T_1 \subset T_2$, then remove $T_1$ from $\mathcal{S}$."
- **Note**: Removing the smaller set $T_1 \subset T_2$ narrows the upward closure $\mathcal{U}[\mathcal{S}]$ (permutations containing $T_1$ need not contain $T_2$), violating $\mathcal{F}[\mathcal{S}] \subseteq \mathcal{F}[\mathcal{S}']$ and failing to eliminate $T_2$ when checking antichain maximality. The standard and intended operation removes the proper superset $T_2 \supset T_1$.
- **Lean witness**: [`Peeling.simplify_remove_subset_counterexample`](Papers/arxiv_2605_26051/Peeling.lean) constructs `𝒮 = {{(0, 0)}, {(0, 0), (1, 1)}}` inside `Fin 3 × Fin 3`, where `Equiv.Perm.swap 1 2` belongs to `(BooleanFunction.perfectMatchingGraphs 3).starUnion 𝒮` but not `(BooleanFunction.perfectMatchingGraphs 3).starUnion (𝒮.erase {(0, 0)})`.
- **Amended formalization**: [`Peeling.simplifyFamily`](Papers/arxiv_2605_26051/Peeling.lean) erases proper supersets $T_2 \supset T_1$, preserving $\mathcal{F}[\mathcal{S}] \subseteq \mathcal{F}[\mathcal{S}']$ and the antichain property.

### 4. Containment vs. Equality in `\label{prop:peeling_properties}` (b) (`permutations_paper_57.tex`, lines 1416–1417)

- **Compiled source statement**: Asserts $\mathcal{F}[\mathcal{T}_k] = \mathcal{F}[\mathcal{T}_{k-1}] \cup \mathcal{F}[\mathcal{W}_k]$.
- **Note**: During the transition $\mathcal{T}_k \setminus \mathcal{W}_k \leadsto \mathcal{T}_{k-1}$, simplification can shrink a set $A \in \mathcal{T}_k \setminus \mathcal{W}_k$ to a proper subset $A' \subset A$ in $\mathcal{T}_{k-1}$, strictly enlarging $\mathcal{F}[\mathcal{T}_{k-1}]$ beyond $\mathcal{F}[\mathcal{T}_k]$. Only the inclusion $\mathcal{F}[\mathcal{T}_k] \subseteq \mathcal{F}[\mathcal{T}_{k-1}] \cup \mathcal{F}[\mathcal{W}_k]$ holds in general.
- **Lean witness**: [`Peeling.peeling_starUnion_eq_counterexample`](Papers/arxiv_2605_26051/Peeling.lean) exhibits a `4`-element `1`-intersecting partial-permutation family `𝒮` on `Fin 4 × Fin 4` (`t = 1, m = 2, k = 2`) for which `starUnion (peelT 1 2 𝒮 2) ≠ starUnion (peelT 1 2 𝒮 1) ∪ starUnion (peelW 1 2 𝒮 2)`.
- **Amended formalization**: [`Peeling.starUnion_peelT_subset_union`](Papers/arxiv_2605_26051/Peeling.lean) establishes the inclusion $\mathcal{F}[\mathcal{T}_k] \subseteq \mathcal{F}[\mathcal{T}_{k-1}] \cup \mathcal{F}[\mathcal{W}_k]$ (and [`Peeling.starUnion_subset_biUnion_peelW`](Papers/arxiv_2605_26051/Peeling.lean) gives the iterated covering $\mathcal{F}[\mathcal{T}_m] \subseteq \bigcup_{j = 0}^m \mathcal{F}[\mathcal{W}_j]$ needed downstream in Section 6).

### 5. Base $k + 1$ vs. Base $k$ in `\label{prop:peeling_properties}` (c)–(d) and `\label{prop:bound_W_k}` (`permutations_paper_57.tex`, lines 1418–1424, 1483–1490)

- **Compiled source statement**: States in `\label{prop:peeling_properties}` (c)–(d) that $\mathcal{T}_k(X)$ contains no $r$-spread subfamily of size $> 1$ for $r > k$ (with $|\mathcal{W}_k(X)| \le k^{t + k - |X|}$), and in `\label{prop:bound_W_k}` that $|\mathcal{W}_k| \le \sum_{j = 0}^k \binom{t}{j} \binom{k}{j}^2 k^{k - j}$.
- **Note**: Maximality of $T \in \mathcal{T}_k$ yields $|T \setminus X| \le t + k - z$ where $z = |X \cap T|$ satisfies $z + 1 \le |T \setminus X|$ only when $k$ is replaced by $k + 1$: because $|T \setminus X|$ can reach $t + k - |X|$ (up to $t + k$ elements, requiring at least $t + k - |X| + 1 \le k + 1$ when $|X| = t$, and in general $|S \setminus X| \le k$ leaves at most $k + 1$ possibilities per extension), the true spread threshold and link degree base is $k + 1$, not $k$.
- **Lean witnesses**: For every $t \ge 1$ and $n \ge t + 2$, letting $\mathcal{S} = \binom{D}{t + 1}$ where $D$ is a $(t + 2)$-element diagonal partial permutation:
  - [`Peeling.peeling_spread_base_k_counterexample`](Papers/arxiv_2605_26051/Peeling.lean) exhibits a $2$-element $2$-spread subfamily in `(peelT t 1 𝒮 1).linkAt X` at `k = 1` (contradicting $r > 1$);
  - [`Peeling.prop_bound_W_k_base_k_counterexample`](Papers/arxiv_2605_26051/Peeling.lean) shows `#(peelW t 1 𝒮 1) = t + 2 > t + 1 = ∑ j < 2, choose t j * choose 1 j ^ 2 * 1 ^ (1 - j)` and `#((peelW t 1 𝒮 1).linkAt ∅) = t + 2 > 1 ^ (t + 1)`.
- **Amended formalization**: [`Peeling.not_isRSpread_linkAt_peelT`](Papers/arxiv_2605_26051/Peeling.lean), [`Peeling.card_linkAt_peelW_le`](Papers/arxiv_2605_26051/Peeling.lean), and [`Peeling.card_peelW_le_sum`](Papers/arxiv_2605_26051/Peeling.lean) prove the sharp base-$(k + 1)$ bounds, from which `\label{prop:max_j}` (`Peeling.peelTerm_argmax_*`), `\label{cor:bound_W_k}` (`Peeling.card_peelW_le_two_hundred_pow`, retaining the exact constant `200`), and `\label{lem:good_A}` (`GoodSets.exists_good_tuple`) follow unchanged.

### 6. Upper Bound vs. Equality in `\label{lem:bound_G_j}` (b) (`permutations_paper_57.tex`, line 2054)

- **Compiled source statement**: Writes $|\mathcal{W}_k| = (1 + o(1)) \binom{t}{k}$ under the assumptions $k \le t^{2/7 - \varepsilon / 2}$, $|\mathcal{W}_k| > t^{-1/7} \binom{t}{k}$, and existence of a good $r$-tuple $A_1, \dots, A_r \in \mathcal{W}_k$.
- **Note**: The proof establishes the upper bound $|\mathcal{W}_k| \le (1 + o(1)) \binom{t}{k}$ (from which all downstream bounds in Section 6 follow), whereas the reverse lower bound $|\mathcal{W}_k| \ge (1 - o(1)) \binom{t}{k}$ does not follow from $|\mathcal{W}_k| > t^{-1/7} \binom{t}{k}$ and can fail cleanly.
- **Lean witness**: [`LayerBounds.lem_bound_G_j_eq_counterexample`](Papers/arxiv_2605_26051/LayerBounds.lean) shows that for every $\varepsilon \in (0, 1/2)$, $r \ge 100$, and fixed $k \ge 1$, for all sufficiently large $t$ and $n \ge t + 2k$, choosing $\mathcal{S} = \{D \setminus B \mid B \in \binom{Y}{k}\}$ inside a $(t + 2k)$-element partial permutation $D$ with $|Y| = \lfloor t^{1 - 1/(8k)} \rfloor$ satisfies all standing assumptions (`k ≤ t^(2/7 - ε/2)`, `t^(-1/7) * choose t k < |peelW t k 𝒮 k|`, and existence of a good $r$-tuple $A_i \in \mathcal{W}_k$ with $|\bigcap_i A_i| = t - (r - 2)k$) while $|peelW t k 𝒮 k| = \binom{|Y|}{k} \le \frac{1}{2} \binom{t}{k}$.
- **Amended formalization**: [`LayerBounds.exists_bound_peelLayer`](Papers/arxiv_2605_26051/LayerBounds.lean) proves the valid upper bound `|peelW t k 𝒮 k| ≤ (1 + t ^ (-1 / 7)) * choose t k`, which suffices unchanged for [`LayerBounds.card_starUnion_peelT_sdiff_le`](Papers/arxiv_2605_26051/LayerBounds.lean) and [`LargeTRegime.large_t_not_too_close`](Papers/arxiv_2605_26051/LargeTRegime.lean).

## Source & Attribution

- **Title**: *Extremal $t$-intersecting Families of Permutations for Large $t$*
- **Author(s)**: Pitchayut Saengrungkongka
- **Copyright**: Copyright © 2026 Pitchayut Saengrungkongka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26051 (`arXiv:2605.26051v1`, submitted 2026-05-25); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled theorem, lemma, proposition, corollary, observation, definition, and proof argument in `permutations_paper_57.tex` (`arXiv:2605.26051v1`) is formalized in `namespace Papers.arxiv_2605_26051` on canonical shared carriers (`Equiv.Perm.IsPermTIntersecting`, `Equiv.Perm.translateFamily`, `Equiv.Perm.akPermFamily`, `Equiv.Perm.maxAkCard`, `Equiv.Perm.PermTIntersectingConjecture`, `Finset.IsPartialPerm` from [`PermIntersecting`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/PermIntersecting.lean); `BooleanFunction.permGraph` and `BooleanFunction.perfectMatchingGraphs` from [`SpreadThreshold`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/SpreadThreshold.lean); `Finset.IsRSpread`, `Finset.starAt`, `Finset.linkAt`, `Finset.starUnion`, `Finset.kupavskii_spread_approximation`, and `Finset.kupavskii_nontrivial_cores` from [`SpreadApproximation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/SpreadApproximation.lean); `Set.IsTIntersecting` from [`Shifting`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/Shifting.lean); and `numDerangements` analytic bounds from [`Analytic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Derangements/Analytic.lean)).

Scope boundaries and formalization notes:
- Six minor statement discrepancies in `arXiv:2605.26051v1` are repaired and explicitly witnessed by compiling counterexamples documented in `## Formalization Notes`.
- Four non-theorem expository/historical remarks (`rem:loglog`, `rem:34`, `rem:optimizing`, `rem:why_57`) and the inline Asymptote Venn diagram (`fig:venn_diagram`, whose partition $C_0, C_1, C_2$ is proved in `Peeling.card_peelW_le_sum`) represent heuristic commentary rather than standalone theorem statements.

## Module Structure

- [`Papers/arxiv_2605_26051.lean`](Papers/arxiv_2605_26051/): Root module re-exporting all submodules of `Papers.arxiv_2605_26051`.
- [`Defs.lean`](Papers/arxiv_2605_26051/Defs.lean): Lower and asymptotic bounds on $|\mathcal{A}_k|$, perfect-matching star/link/weak-spread bounds, two-sided graph relabeling (`exists_translateFamily_of_isPartialPerm`), $(r, t)$-spreadness (`IsRTSpread`), and greedy spread-link extraction.
- [`Estimates.lean`](Papers/arxiv_2605_26051/Estimates.lean): Elementary factorial, binomial, close-binomial, and comparison estimates (`\label{lem:binom_bound}`, `\label{lem:binom_bound_2}` repaired with counterexample), plus `akTerm` sum maximization.
- [`SpreadLemma.lean`](Papers/arxiv_2605_26051/SpreadLemma.lean): Self-contained probabilistic proof of the spread lemma (`\label{lem:spread}`, with `1 < r * δ` counterexample) and disjoint pair corollary.
- [`SpreadApprox.lean`](Papers/arxiv_2605_26051/SpreadApprox.lean): Section 3 iterative spread approximation, strong density boost, spread link extraction, and accurate spread approximation.
- [`SmallTRegime.lean`](Papers/arxiv_2605_26051/SmallTRegime.lean): Small-$t$ regime ($t \le n^{0.99}$) of `\label{thm:not_too_close}` via Kupavskii's spread approximation (`small_t_not_too_close`) and derangement avoidance stability on `akPermFamily n t 0`.
- [`Peeling.lean`](Papers/arxiv_2605_26051/Peeling.lean): Section 4 simplification (`simplifyFamily`), downward peeling layers (`peelT`, `peelW`), rough base-$(k + 1)$ bounds (`card_peelW_le_sum`), maximizer location, and `cor:bound_W_k` (`200` constant), together with four compiling formalization note counterexamples.
- [`GoodSets.lean`](Papers/arxiv_2605_26051/GoodSets.lean): Section 5.1 existence and $(0, r - 1, r)$-multiplicity structure of good $r$-tuples, plus the Section 6 derangement Hilton–Milner stability estimate (`card_inter_akPermFamily_le_of_not_subset`).
- [`LayerBounds.lean`](Papers/arxiv_2605_26051/LayerBounds.lean): Instantiation of `\label{lem:good_A}` on `peelW` (`exists_good_tuple_peelW`) and Section 5.2 uniform slice bounds (`peelLayer`, `\label{lem:bound_G_j}` with counterexample to literal equality in part (b), and `\label{cor:bound_T_k}`).
- [`LargeTRegime.lean`](Papers/arxiv_2605_26051/LargeTRegime.lean): Section 6 large-$t$ regime ($n^{0.99} < t < n - n^{5/7 + \varepsilon}$) of `\label{thm:not_too_close}` (`large_t_not_too_close`).
- [`MainTheorem.lean`](Papers/arxiv_2605_26051/MainTheorem.lean): Full statement of `\label{thm:not_too_close}` (`thm_not_too_close`), asymptotic resolution of `Equiv.Perm.PermTIntersectingConjecture` (`permTIntersectingConjecture_of_lt`), and concrete intended-domain joint-satisfiability witnesses (`exists_extremal_and_stability_witnesses`).
- `## Formalization Notes`: Verified compiled-source discrepancies and Lean counterexamples.
