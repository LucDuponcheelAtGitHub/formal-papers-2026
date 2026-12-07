# Even Smaller Universal Posets (`arXiv:2607.12980v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Even smaller universal posets* (`arXiv:2607.12980v1`, single version `arXiv:2607.12980v1`, submitted 2026-07-14) by József Balogh, Ramon I. Garcia, and Marcelo Sales.

Every definition, proposition, theorem, lemma, corollary, and numbered claim of the compiled paper (`EvenSmallerUniversalPosets.tex`) is formalized inside `namespace Papers.arxiv_2607_12980` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom declarations or conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *Even smaller universal posets*
- **Author(s)**: József Balogh, Ramon I. Garcia, Marcelo Sales
- **Copyright**: Copyright © 2026 József Balogh, Ramon I. Garcia, Marcelo Sales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12980 (`arXiv:2607.12980v1`, `arXiv:2607.12980v1`, submitted 2026-07-14); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

A poset $Q$ is *universal* for the family $\mathcal{P}_n$ of all $n$-element posets if every $P \in \mathcal{P}_n$ admits an order embedding $P \hookrightarrow_o Q$. Writing $f(n) = \min\{\lvert Q \rvert : Q \text{ is universal for } \mathcal{P}_n\}$, the classical Boolean-lattice downset embedding gives $f(n) \le 2^n$, and Bastide, Groenland, and Nenadov lowered the exponent below $n$ to $2^{2n/3 + o(n)}$. Balogh, Garcia, and Sales prove that for every $\eta \in (0, 1)$ and all sufficiently large $n$, there exists a poset universal for $\mathcal{P}_n$ of cardinality at most $2^{n/2 + \eta n}$.

The proof combines two main ingredients:

1. **Compressed Boolean-lattice labeling (Section 2)**: Given a family of posets on $\mathrm{Fin}\,n$ and an auxiliary vertex subset $\varphi(P) \subseteq \mathrm{Fin}\,n$ for each $P$, each element $x$ receives the label $(x, \varphi(P), U_x^P, D_x^P)$ storing full closed upsets/downsets when $x \notin \varphi(P)$ and intersections with $\varphi(P)$ when $x \in \varphi(P)$. A 4-case comparison rule $\le_Q$ defines a genuine partial order on the set $Q(\mathcal{P}, \varphi)$ of realized labels into which every $P$ embeds, reducing $\lvert Q \rvert$ to counting auxiliary sets $\varphi(P)$ and local upset/downset profiles $(U_x^P, D_x^P)$.
2. **Comparability-graph regularity and net-graph freeness (Sections 3–4)**: Partitioning each $n$-element poset into antichain rank layers (`Order.height`) grouped into $k$ nearly equal consecutive blocks $W_1, \dots, W_k$ and applying a refined Szemerédi Regularity Lemma to the comparability graph $G_P$ yields an equitable $\varepsilon$-regular partition $V_0 \sqcup V_1 \sqcup \dots \sqcup V_t$ refining $W_1, \dots, W_k$. Because comparability graphs omit induced copies of the 6-vertex net graph $F$ (Figure 1), the Alon–Balogh–Bollobás–Morris hereditary regularity embedding lemma forces the reduced graph $R_{\mathrm{grey}}$ of intermediate-density regular pairs to be triangle-free. Choosing $\varphi(P) = S_1(P) \cup S_2(X(P))$ from high-degree vertices of an auxiliary bad-pair graph $G_{\mathrm{aux}}$ and non-neighbors of a maximum-degree vertex in $R_{\mathrm{grey}}$ ensures both $\lvert \varphi(P) \rvert \le (1/2 + o(1))n$ (bounding profiles for $x \in \varphi(P)$) and grey degree at most $t/2$ outside $S_2$ (bounding profiles for $x \notin \varphi(P)$), yielding $\lvert Q \rvert \le 2^{n/2 + \eta n}$.

## Module Structure & Source Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2607_12980` and are re-exported by `Papers/arxiv_2607_12980.lean`.

| Source item (`EvenSmallerUniversalPosets.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 universality & Question 1.1 | `PosetConstruction.lean` | `IsUniversalForFamily`, `IsUniversalForCard`, `minUniversalPosetCard`, `exists_universal_card_le_two_pow`, `minUniversalPosetCard_le_two_pow` |
| Theorem 1.2 | `UniversalBound.lean` | `exists_universal_poset_bound`, `minUniversalPosetCard_le_two_rpow` |
| Proposition 2.1 | `PosetConstruction.lean` | `UniversalGroundSet`, `labelLe`, `instPartialOrderUniversalGroundSet` |
| Proposition 2.2 | `PosetConstruction.lean` | `posetToUniversalEmb`, `posetToUniversalEmb_of_equiv` |
| Proposition 2.3 | `PosetConstruction.lean` | `auxiliarySetFinset`, `localProfileFinset`, `card_universalGroundSet_eq_sum`, `card_universalGroundSet_le` |
| Theorem 3.1 | `RefinedRegularity.lean` | `RegularPartition`, `exists_refined_regular_partition` |
| Hereditary classes & greedy regular embedding | `RegularPairEmbedding.lean` | `InHereditaryClass`, `erdosSzekeresBound`, `exists_isClique_or_isIndepSet`, `exists_induced_of_parts_regular` |
| Lemma 3.2 | `HereditaryEmbedding.lean` | `exists_induced_of_hereditary_regular_ge`, `exists_induced_of_hereditary_regular` |
| Figure 1 net graph $F$ & Corollary 3.3 | `HereditaryEmbedding.lean` | `netGraphF`, `comparabilityGraph_netGraphF_free`, `comparabilityGraph_netGraphF_free_poset`, `netGraphF_inHereditaryClass`, `exists_induced_netGraphF_of_regular` |
| Section 4 antichain layering & blocks | `PosetLayering.lean` | `posetRank`, `antichainLayer`, `isAntichain_antichainLayer`, `layerOrdEquiv`, `layerBlock`, `card_layerBlock_le`, `half_sum_sq_card_layerBlock_le`, `layerBlock_lt_of_comparable` |
| Binomial & asymptotic counting bounds | `AsymptoticCounting.lean` | `card_finset_card_le`, `card_sigma_finset_card_le_fun_fin`, `sum_choose_le_two_rpow`, `sum_choose_mul_three_pow_le_two_rpow`, `linear_mul_le_two_rpow`, `const_le_two_rpow` |
| Claim 1, templates & bijection $\psi_P$ | `PosetDecomp.lean` | `greyReducedGraph_cliqueFree_three`, `RegularTemplate`, `card_templateFinset_le`, `regularPartitionBijection`, `regularPartitionBijection_order`, `regularPartitionBijection_template_uniqueness` |
| Claim 2 & auxiliary sets $S_1, S_2, \varphi(P)$ | `AuxiliarySets.lean` | `auxGraph`, `card_edgeFinset_auxGraph_le`, `auxHighDegSet`, `templateSetS2`, `degree_grey_le_of_not_subset_templateSetS2`, `partitionAuxSet`, `card_auxiliarySetFinset_le_two_rpow` |
| Local profile bounds Case A & Case B | `UniversalBound.lean` | `card_templateProfileFinset_le_of_notMem`, `card_templateProfileFinset_le_of_mem`, `card_localProfileFinset_le_two_rpow` |
