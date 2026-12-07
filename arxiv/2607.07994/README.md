# An Upper Bound on the Hat Guessing Number of Graphs (`arXiv:2607.07994`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mason Shurman and Scott Albert Sibley, *"An Upper Bound on the Hat Guessing Number of Graphs"* (`arXiv:2607.07994`, July 2026).

## Formalization Notes

Source preprint: Mason Shurman and Scott Albert Sibley, *"An Upper Bound on the Hat Guessing Number of Graphs"*, `arXiv:2607.07994` (`draft.tex`).

All numbered theorem, corollary, lemma, observation, and claim statements in `arXiv:2607.07994` hold mathematically as stated and are formalized under standard Lean axioms without altering their statements. We record two minor notes concerning a prose remark in Section 1 and an explicit threshold in the final sentence of the proof of Corollary 2.

---

### 1. Strictness Criterion in the Section 1 Prose Remark (`draft.tex`, line 248)

- **Source location**: `draft.tex`, Section 1, paragraph preceding Corollary 2, line 248 (`arXiv:2607.07994`).
- **Source prose text**:
  > It may be initially unclear whether the inequality in Theorem `\ref{thm:main}` is always better than the trivial bound of $n$. With some algebraic manipulation, we see that not only is it always better than the trivial bound for non-complete graphs, but if $\Delta=(1-\varepsilon) n$, it is asymptotically better than the trivial bound as well.
- **Note**: Because the upper bound in Theorem 1.1 depends on $G$ only through $n = |V(G)|$ and $\Delta = \Delta(G)$, strict improvement over $n$ holds if and only if $G$ has no universal vertex ($\Delta < n - 1$). Whenever a non-complete graph $G$ has a universal vertex ($\Delta = n - 1$), the Theorem 1.1 upper bound evaluates to $1 + \frac{n - 1}{2} + \frac{n - 1}{2} = n$.
- **Counterexample on genuine carriers**: Take the connected $3$-vertex path $P_3 = K_{1, 2}$ on `Fin 3` (with center vertex `1` adjacent to `0` and `2`). Then $P_3$ is a finite, nonempty, connected, non-complete simple graph ($P_3 \ne K_3$) with $\Delta(P_3) = 2 = n - 1$, and the Theorem 1.1 upper bound evaluates to $3 = n$. This is formalized in `Papers.arxiv_2607_07994.exists_noncomplete_connected_hatUpperBound_eq_card` (`Papers/arxiv_2607_07994/MainBound.lean`).
- **Sharp characterization**: On any nonempty finite graph $G$, the Theorem 1.1 upper bound is strictly less than $|V|$ if and only if $\Delta(G) + 1 < |V|$, formalized in `Papers.arxiv_2607_07994.hatUpperBound_lt_card_iff` and `Papers.arxiv_2607_07994.hatGuessingNumber_lt_card_of_maxDegree_add_one_lt`.

---

### 2. Explicit Threshold in the Proof of Corollary 2 (, `draft.tex`, line 493)

- **Source location**: `draft.tex`, Section 4, Proof of Corollary 2, lines 492–494 (`arXiv:2607.07994`).
- **Source proof text**:
  > To prove the last sentence of Corollary `\ref{cor:e-d}`, observe that if the maximum degree $\Delta$ of $G$ is less than $(1-\varepsilon)n$ for some $\varepsilon \in (0,1]$,
  > $$HG(G)\leq 1+\frac{3n}{4}+\frac{(1-\varepsilon)^2n}{4}=1+\left(1-\frac{\varepsilon}{2}+\frac{\varepsilon^2}{4}\right)n.$$
  > If we choose $\zeta(\varepsilon)= \varepsilon/8<\varepsilon/2-\varepsilon^2/4$, then for graphs $G$ on $n>8$ vertices, $HG(G) \leq (1-\zeta)n$.
- **Note**: Comparing $1 + \left(1 - \frac{\varepsilon}{2} + \frac{\varepsilon^2}{4}\right) n$ against $\left(1 - \frac{\varepsilon}{8}\right) n$ requires
  $$1 \le \left(\frac{3\varepsilon}{8} - \frac{\varepsilon^2}{4}\right) n = \frac{\varepsilon}{8}\, n + \frac{\varepsilon(1 - \varepsilon)}{4}\, n,$$
  which holds for $n \ge \frac{8}{\varepsilon}$ across all $\varepsilon \in (0, 1]$, rather than for $n > 8$ independent of $\varepsilon$ (`/\varepsilon` was omitted in `n > 8`). The statement of Corollary 2 itself (`draft.tex`, line 253) quantifies `"for any \varepsilon > 0 ... for n sufficiently large"` and is unaffected.
- **Counterexample on genuine carriers**: Take $G = K_9$ (`(⊤ : SimpleGraph (Fin 9))`) on $n = 9 > 8$ vertices and $\varepsilon = \frac{1}{10} \in (0, 1]$. Then $\Delta(K_9) = 8 < \frac{81}{10} = (1 - \varepsilon) n$, satisfying all standing and local assumptions of Corollary 2 and lines 492–493, while $\mathrm{HG}(K_9) = 9 > \frac{711}{80} = \left(1 - \frac{\varepsilon}{8}\right) n$. This is formalized in `Papers.arxiv_2607_07994.not_hatGuessingNumber_le_one_sub_div_eight_completeGraph_nine` (`Papers/arxiv_2607_07994/MainBound.lean`).
- **Amended threshold and Corollary 2 statement**: Replacing $n > 8$ by $n \ge 8 / \varepsilon$ gives $\mathrm{HG}(G) \le (1 - \varepsilon / 8) n$ for all $\varepsilon \in (0, 1]$, formalized in `Papers.arxiv_2607_07994.hatGuessingNumber_le_one_sub_div_eight`, from which the full statement of Corollary 2 (`Papers.arxiv_2607_07994.exists_pos_hatGuessingNumber_le_one_sub_mul` and `Papers.arxiv_2607_07994.exists_pos_eventually_hatGuessingNumber_le_one_sub_mul`) follows immediately.

## Source & Attribution

- **Title**: *An Upper Bound on the Hat Guessing Number of Graphs*
- **Author(s)**: Mason Shurman, Scott Albert Sibley
- **Copyright**: Copyright © 2026 Mason Shurman, Scott Albert Sibley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07994 (`arXiv:2607.07994v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, observation, claim, lemma, theorem, and corollary in `draft.tex` (`arXiv:2607.07994`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms, megatheorems, or conditional open-conjecture hypotheses:

- **Canonical carriers**: finite simple graphs `G : SimpleGraph V`, deterministic hat-guessing strategies `SimpleGraph.HatStrategy`, ordinary hat-guessing numbers `SimpleGraph.hatGuessingNumber` (`PaperLib.Combinatorics.SimpleGraph.HatGuessing`), uniform probability distributions `ProbabilityTheory.uniformOn`, binomial Erdős–Rényi random graphs `SimpleGraph.binomialRandom` (`G(Fin n, 1/2)`), and uniform labeled-graph asymptotic density `SimpleGraph.AlmostAll`.
- **Headline Theorem 1.1**: for every finite graph $G$ on $n = |V|$ vertices with maximum degree $\Delta$,
  $$\mathrm{HG}(G) \le 1 + \frac{\Delta}{2} + \frac{\sqrt{(\Delta + 2)^2 + 2(n^2 - 3n - n\Delta)}}{2},$$
  formalized as `Papers.arxiv_2607_07994.hatGuessingNumber_le_upperBound` (and `hatGuessingNumber_le_hatUpperBound`), together with strict inequality $\mathrm{HG}(G) < n$ whenever $\Delta + 1 < n$ (`hatGuessingNumber_lt_card_of_maxDegree_add_one_lt`) and exact equality on complete graphs $\mathrm{HG}(K_n) = n$ (`hatGuessingNumber_top_eq_upperBound`).
- **Corollary 1**: in the fair binomial random graph $G_{n, 1/2}$, with probability tending to $1$ as $n \to \infty$ (and equivalently for almost all labeled simple graphs on $\mathrm{Fin}\,n$),
  $$\mathrm{HG}(G_{n, 1/2}) \le (1 + o(1)) \left(\frac{1 + \sqrt{5}}{4}\right) n,$$
  formalized in explicit little-$o$ form (`exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le`), multiplicative $(1 + \varepsilon)$ form (`tendsto_binomialRandom_half_hatGuessingNumber_le`, `almostAll_hatGuessingNumber_le`), and rational enclosure $0.809 < \frac{1 + \sqrt{5}}{4} < 0.810$ (`goldenHalf_bounds`, `tendsto_binomialRandom_half_hatGuessingNumber_le_eightyOne_hundredths`).
- **Corollary 2**: for every nonempty finite graph $G$ on $n = |V|$ vertices with maximum degree $\Delta$,
  $$\mathrm{HG}(G) \le 1 + \frac{3n}{4} + \frac{\Delta^2}{4n},$$
  formalized as `hatGuessingNumber_le_one_add_three_quarters_add_sq`, together with the uniform linear gap $\mathrm{HG}(G) \le (1 - \zeta) n$ for graphs of maximum degree $\Delta \le (1 - \varepsilon) n$ on sufficiently large vertex sets (`exists_pos_hatGuessingNumber_le_one_sub_mul`, `exists_pos_eventually_hatGuessingNumber_le_one_sub_mul`, and `hatGuessingNumber_le_one_sub_div_eight`).

## Section-to-Module Mapping

| Paper section (`draft.tex`) | Lean module | Key declarations (`Papers.arxiv_2607_07994`) |
|:--- |:--- |:--- |
| §1.1 Proof Outline (Observation 1.2 ) | `Papers/arxiv_2607_07994/AuxiliaryGraph.lean` | `correctGuesses`, `sum_correctGuesses_eq`, `avg_correctGuesses_eq_div`, `expect_correctGuesses_eq_div` |
| §2 Auxiliary Graph $H$ (Definition 2.1, $X_1, \dots, X_n$, $Y$, Lemma 2.2 ) | `Papers/arxiv_2607_07994/AuxiliaryGraph.lean` | `singleCorrectFinset`, `AuxStep`, `auxGraph`, `auxGraph_adj_of_mem_singleCorrect`, `levelFinset`, `excludedFinset`, `sum_card_levelFinset_add_excludedFinset`, `weighted_sum_div_sum_le_card_div` |
| §3 Analysis of $H$ (Observation 3.1 , Claims 3.3–3.4, Lemmas 3.2, 3.5, 3.6, 3.7 ) | `Papers/arxiv_2607_07994/AuxiliaryGraph.lean` | `card_edgeFinset_auxGraph_eq_sum_degree_singleCorrect`, `card_edgeFinset_auxGraph_eq_sum_degree_compl`, `sub_one_sub_maxDegree_le_degree_auxGraph`, `degree_auxGraph_le_mul_sub_one`, `double_counting_edgeFinset_auxGraph`, `sum_card_levelFinset_add_half_le_weighted_sum`, `sum_card_levelFinset_le_card_singleCorrect_div`, `min_two_one_add_le_card_div` |
| §1 & §4 Deterministic Main Results (Theorem 1.1 , Corollary 2 , sharpness & witnesses) | `Papers/arxiv_2607_07994/MainBound.lean` | `hatUpperBound`, `radicand_nonneg`, `hatGuessingNumber_le_upperBound`, `hatUpperBound_lt_card_iff`, `exists_noncomplete_connected_hatUpperBound_eq_card`, `hatGuessingNumber_le_one_add_three_quarters_add_sq`, `hatGuessingNumber_le_one_sub_div_eight`, `exists_pos_hatGuessingNumber_le_one_sub_mul`, `hatGuessingNumber_top`, `exists_noncomplete_large_maxDegree_witness` |
| §1 & §4 Random Graph Application (Corollary 1 ) | `Papers/arxiv_2607_07994/RandomGraph.lean` | `hatUpperBoundReal`, `hatUpperBoundReal_mono_right`, `tendsto_hatUpperBoundReal_half_add_div`, `tendsto_binomialRandom_half_maxDegree_le`, `exists_isLittleO_tendsto_binomialRandom_half_hatGuessingNumber_le`, `tendsto_binomialRandom_half_hatGuessingNumber_le`, `almostAll_hatGuessingNumber_le`, `goldenHalf_bounds` |
| Top-level paper umbrella | `Papers/arxiv_2607_07994.lean` | Re-exports `AuxiliaryGraph`, `MainBound`, and `RandomGraph` |
