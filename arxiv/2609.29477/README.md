# On a Conjecture Concerning Antipodal Labelings for Cycles (`arXiv:2609.29477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell, *"On a conjecture concerning antipodal labelings for cycles"* (`arXiv:2609.29477`). All definitions, intermediate lemmas, constructions, and theorems are formalized inside `namespace Papers.arxiv_2609_29477` on the canonical graph carriers `SimpleGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.dist`, and `SimpleGraph.diam`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *On a conjecture concerning antipodal labelings for cycles*
- **Author**: John M. Campbell
- **Source**: `arXiv:2609.29477v1` (`AntipodalV174.tex`)

None.

## Source & Attribution

- **Title**: *On a conjecture concerning antipodal labelings for cycles*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29477 (`arXiv:2609.29477`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2609_29477.lean`: Umbrella module re-exporting all modules of the formalization.
- `Papers/arxiv_2609_29477/Defs.lean`: Antipodal labelings (`IsAntipodalLabeling`, Equation (1)), labeling span (`labelingSpan`, Equation (2)), antipodal number (`antipodalNumber`), cycle diameter and distance identities (`diam_cycleGraph_four_mul`, `dist_cycleGraph_eq_min_natDist`), Lemma 1 (`lemma_distance`), normalized ordered antipodal labelings (`OrderedAntipodalLabeling`, Equations (5)–(7)), and Lemma 2 (`OrderedAntipodalLabeling.lemma_bound_f_sum`, together with Equations (8)–(13)).
- `Papers/arxiv_2609_29477/QuotientWalk.lean`: Quotient projection $\rho : V(C_{4k}) \to V(C_{2k})$ (`quotientProj`, Equations (14)–(15)), antipodal involution $\tau : V(C_{2k}) \to V(C_{2k})$ (`antipodeMap`, Equation (16)), quotient distance identities (`dist_quotientProj`, `dist_quotientProj_antipodeMap`, `dist_quotientProj_le_two_mul_sub_dist`, `antipodeMap_ne_self`, Equations (17)–(19) and (34)), twisted vertex sequence $y_i = \tau^{\lfloor i/2 \rfloor}(\rho(x_i))$ (`OrderedAntipodalLabeling.ySeq`, Equations (20)–(28)), closed tuple $W$ (`OrderedAntipodalLabeling.wTuple`, Equation (29)), metric length $\mathrm{met}(W)$ (`OrderedAntipodalLabeling.metW`), upper bound (`OrderedAntipodalLabeling.metW_le`, Equation (33)), distinct vertices lower bound (`OrderedAntipodalLabeling.k_le_card_yFinset`, Equation (35)), and metric length lower bound (`OrderedAntipodalLabeling.two_mul_sub_two_le_metW`, Equation (36)).
- `Papers/arxiv_2609_29477/UpperBound.lean`: Explicit optimal Juan–Liu antipodal labeling of $C_{4k}$ (`juanLiuLabeling`, `isAntipodalLabeling_juanLiuLabeling`, `labelingSpan_juanLiuLabeling`), upper bound $\mathrm{an}(C_{4k}) \leq 2k^2 - 1$ (`antipodalNumber_cycleGraph_four_mul_le`, Equation (3)), base case $k = 1$ (`c4CyclicLabeling`, `one_le_labelingSpan_of_cycleGraph_four`, `antipodalNumber_cycleGraph_four`), and Remark 1 explicit antipodal labelings of $C_8$ (`remarkOrdering`, `remarkSpanNineLabeling`, `remarkSpanSevenLabeling`).
- `Papers/arxiv_2609_29477/Main.lean`: Reindexing identities (`OrderedAntipodalLabeling.sum_epsilonStep_eq`, `OrderedAntipodalLabeling.fStep_add_sum_epsilonStep_eq`, Equations (37)–(39)), span lower bound $\mathrm{sp}(f) \geq 2k^2 - 1$ (`two_mul_sq_sub_one_le_labelingSpan`, Equation (40)), antipodal number lower bound $\mathrm{an}(C_{4k}) \geq 2k^2 - 1$ (`two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul`, Equation (4)), Juan–Liu two-sided bounds (`juanLiu_bounds_cycleGraph_four_mul`, Equation (3)), Theorem 1 (`main_theorem`, `antipodalNumber_cycleGraph_four_mul`, `main_theorem_int`), and Remark 1 evaluation on $C_8$ (`antipodalNumber_cycleGraph_eight`, `remark_correction_suboptimal`).

## Statement Correspondence

| Paper Reference | Description | Lean Declaration |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | Antipodal labeling condition $\|f(u) - f(v)\| \geq \mathrm{diam}(G) - d_G(u, v)$ | `Papers.arxiv_2609_29477.IsAntipodalLabeling` |
| Section 1, Eq. (2) | Span $\mathrm{sp}(f) = \max\{f(u) - f(v) : u, v \in V(G)\}$ | `Papers.arxiv_2609_29477.labelingSpan` |
| Section 1, lines 108–109 | Antipodal number $\mathrm{an}(G)$ | `Papers.arxiv_2609_29477.antipodalNumber` |
| Section 1, Eq. (3) | Juan–Liu bounds $2k^2 - \lfloor k/2 \rfloor \leq \mathrm{an}(C_{4k}) \leq 2k^2 - 1$ | `Papers.arxiv_2609_29477.juanLiu_bounds_cycleGraph_four_mul` |
| Section 2, Eq. (4) | Reverse inequality $\mathrm{an}(C_{4k}) \geq 2k^2 - 1$ | `Papers.arxiv_2609_29477.two_mul_sq_sub_one_le_antipodalNumber_cycleGraph_four_mul` |
| Section 2, Remark 1 | $C_8$ antipodal labelings of span $9$ and span $7$, and $\mathrm{an}(C_8) = 7$ | `Papers.arxiv_2609_29477.remark_correction_suboptimal` |
| Section 2, Lemma 1 | $d(u, v) + d(v, w) + d(w, u) \leq 4k$ in $C_{4k}$ | `Papers.arxiv_2609_29477.lemma_distance` |
| Section 2, Lemma 2 | $f_i + f_{i+1} \geq k$ for $0 \leq i \leq 4k - 3$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.lemma_bound_f_sum` |
| Section 2, Eq. (13) | $\|k - d(x_i, x_{i+2})\| \leq \varepsilon_i$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.natDist_k_dist_add_two_le_epsilonStep` |
| Section 2, Eqs. (17)–(19) (–) | Quotient cycle distance identities for $\rho$ and $\tau$ | `Papers.arxiv_2609_29477.dist_quotientProj`, `Papers.arxiv_2609_29477.dist_quotientProj_antipodeMap` |
| Section 2, Eq. (21) | $\overline{d}(y_i, y_{i+2}) \leq \varepsilon_i$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.dist_ySeq_add_two_le_epsilonStep` |
| Section 2, Eq. (33) | $\mathrm{met}(W) \leq f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.metW_le` |
| Section 2, Eq. (35) | $\|\{y_i : 0 \leq i \leq 4k - 1\}\| \geq k$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.k_le_card_yFinset` |
| Section 2, Eq. (36) | $\mathrm{met}(W) \geq 2k - 2$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.two_mul_sub_two_le_metW` |
| Section 2, Eqs. (38)–(39) | Reindexing identity $f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i = 2\mathrm{sp}(f) - (4k-2)k$ | `Papers.arxiv_2609_29477.OrderedAntipodalLabeling.fStep_add_sum_epsilonStep_eq` |
| Section 2, Eq. (40) | $\mathrm{sp}(f) \geq 2k^2 - 1$ for any antipodal labeling $f$ of $C_{4k}$ | `Papers.arxiv_2609_29477.two_mul_sq_sub_one_le_labelingSpan` |
| Section 2, Theorem 1 | $\mathrm{an}(C_{4k}) = 2k^2 - 1$ for every positive integer $k$ | `Papers.arxiv_2609_29477.main_theorem`, `Papers.arxiv_2609_29477.antipodalNumber_cycleGraph_four_mul` |
