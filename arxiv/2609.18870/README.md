# A non-trivial bound for 3AP-intersecting families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Keevash, *"A non-trivial bound for 3AP-intersecting families"* (`arXiv:2609.18870v1`).

## Source & Attribution

- **Title**: A non-trivial bound for 3AP-intersecting families
- **Author**: Peter Keevash (Mathematical Institute, University of Oxford)
- **Source**: `arXiv:2609.18870v1` (2026-09-16), https://arxiv.org/abs/2609.18870 (`3APint.tex`)
- **Copyright**: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of warranties**: The source work is licensed "as is", without warranties or conditions of any kind, as set out in Section 5 of CC BY 4.0.
- **Adaptation notice**: The Lean 4 modules in `Papers/arxiv_2609_18870/` (together with `Papers/arxiv_2609_18870.lean` and `README.md`) are an AI-generated formalization adapted and modified from the source preprint above.
- **Non-endorsement**: Nothing in this formalization constitutes or implies endorsement by the licensor or original author.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and sharpness constructions in `arXiv:2609.18870v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses:

1. **Bounded-codegree $3$-graph intersection bound (Theorem 1.1)**: For every $\Delta \in \mathbb{N}$, there exists $c_\Delta > 0$ (explicitly realized by `Papers.arxiv_2609_18870.codegreeIntersectingConst Δ = 1 / (2880 * (max Δ 1 + 1)^4)`) such that for every finite $3$-uniform hypergraph $H$ with maximum pair codegree $\Delta_2(H) \le \Delta$ and every $H$-intersecting family $F$ of subsets of $V(H)$, $|F| \le (\tfrac{1}{2} - c_\Delta) 2^{|V(H)|}$ (`Papers.arxiv_2609_18870.exists_pos_const_card_isIntersectingFamily_le`).
2. **3AP-intersecting bound on $[n]$ (Corollary 1.2)**: Because the $3$-uniform hypergraph of non-trivial three-term arithmetic progressions on $\{1, \dots, n\}$ has maximum pair codegree at most $3$ (`Papers.arxiv_2609_18870.maxCodegree_threeAPHypergraph_le_three`), there exists an absolute constant $c > 0$ (with explicit quantitative bound $c = 1 / 18000$) such that every 3AP-intersecting family on $\{1, \dots, n\}$ has cardinality at most $(\tfrac{1}{2} - c) 2^n$ (`Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersecting_le`, `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersectingIcc_le`).
3. **Clique-majority sharpness of bounded codegree (Section 1)**: On the $3$-uniform hypergraph formed by a complete $3$-graph on $2k + 1$ vertices together with $s$ isolated vertices, the family of subsets meeting the clique in at least $k + 2$ vertices is $H$-intersecting of exact density $\tfrac{1}{2} - \binom{2k+1}{k+1} / 2^{2k+1} \to \tfrac{1}{2}$ as $k \to \infty$, proving that no uniform $(\tfrac{1}{2} - c) 2^{|V(H)|}$ bound holds without a pair-codegree restriction (`Papers.arxiv_2609_18870.tendsto_density_cliqueMajorityFamily`, `Papers.arxiv_2609_18870.not_exists_pos_const_card_isIntersectingFamily_le_without_codegree`).
4. **All intermediate ingredients (Sections 2 & 3)**:
   - Gillott's inhomogeneous Bernoulli concentration inequality (Lemma 2.1), proved from first principles via a two-point cubic potential induction on $\mathbb{F}_2^m$.
   - The Plünnecke–Petridis and Cayley vertex-isoperimetric additive reduction (Lemma 2.2), proved via Mathlib's Plünnecke–Petridis inequality and a submodular ratio-minimization argument on finite abelian groups.
   - Greedy incidence-forest $2$-coloring, shortest Berge-cycle $2\ell$-vertex distinctness, symmetric spectral trace bounds, and the $(\Delta K)^2 / (1 - \Delta K)$ splitting estimate for $\mathbb{P}(Y_P \notin \mathcal{I}(H) + \mathcal{I}(H))$ (Lemma 2.3 and Section 3).

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: $H$-intersecting families, $\mathcal{I}(H)$, 3AP $3$-graph on $[n]$ | `Papers/arxiv_2609_18870/Preliminaries.lean` | `Papers.arxiv_2609_18870.IsIntersectingFamily`, `Papers.arxiv_2609_18870.indepFinset`, `Papers.arxiv_2609_18870.threeAPHypergraph`, `Papers.arxiv_2609_18870.maxCodegree_threeAPHypergraph_le_three`, `Papers.arxiv_2609_18870.IsThreeAPIntersecting`, `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc` |
| Section 1: Theorem 1.1, Corollary 1.2, clique-majority sharpness | `Papers/arxiv_2609_18870/MainTheorem.lean` | `Papers.arxiv_2609_18870.exists_pos_const_card_isIntersectingFamily_le`, `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_codegreeIntersectingConst`, `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersecting_le`, `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersectingIcc_le`, `Papers.arxiv_2609_18870.tendsto_density_cliqueMajorityFamily`, `Papers.arxiv_2609_18870.not_exists_pos_const_card_isIntersectingFamily_le_without_codegree` |
| Section 2: $\mathbb{F}_2^{V(H)}$ indicator correspondence & sumset disjointness | `Papers/arxiv_2609_18870/Preliminaries.lean` | `Papers.arxiv_2609_18870.indicatorZModTwoEquiv`, `Papers.arxiv_2609_18870.indepVecFinset`, `Papers.arxiv_2609_18870.IsIntersectingFamily.disjoint_add_indepVecFinset_add_ones`, `Papers.arxiv_2609_18870.cubeUniformMeasure` |
| Section 2: Lemma 2.1 (Gillott concentration) | `Papers/arxiv_2609_18870/GillottConcentration.lean` | `Papers.arxiv_2609_18870.gillottGoodFinset`, `Papers.arxiv_2609_18870.eventually_exists_eta_gillott_concentration`, `Papers.arxiv_2609_18870.exists_eta_gillott_concentration`, `Papers.arxiv_2609_18870.card_gillottGoodFinset_ge_of_le_one_sixteenth` |
| Section 2: Lemma 2.2 (Plünnecke–Cayley reduction) | `Papers/arxiv_2609_18870/AdditiveReduction.lean` | `Papers.arxiv_2609_18870.exists_nonempty_subset_card_add_add_le`, `Papers.arxiv_2609_18870.card_add_ge_one_add_two_mul_of_closure_eq_top`, `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine`, `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine` |
| Sections 2 & 3: Lemma 2.3 and Section 3 proof | `Papers/arxiv_2609_18870/SplittingNoise.lean` | `Papers.arxiv_2609_18870.exists_isStrongIndep_union_of_not_exists_closedBergeWalk`, `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk`, `Papers.arxiv_2609_18870.splittingMatrix`, `Papers.arxiv_2609_18870.trace_splittingMatrix_sq_le`, `Papers.arxiv_2609_18870.trace_splittingMatrix_pow_le`, `Papers.arxiv_2609_18870.splitting_prob_notMem_le` |
| Paper umbrella | `Papers/arxiv_2609_18870.lean` | Re-exports all modules above |
