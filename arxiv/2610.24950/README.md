# On the Strong Domination Relation of Order Sequences for Some Group Extensions (`arXiv:2610.24950`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the strong domination relation of order sequences for some group extensions*
- **Author(s)**: Mihai-Silviu Lazorec
- **Copyright**: Copyright © 2026 Mihai-Silviu Lazorec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24950v1 (`arXiv:2610.24950v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, main theorems, numerical GAP-table specializations, and concrete counterexamples of Mihai-Silviu Lazorec, *On the strong domination relation of order sequences for some group extensions* (`arXiv:2610.24950`, compiled source version `arXiv:2610.24950v1`). All formalized statements are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3's open problems (Questions 3.1, 3.2, and 3.3) are open research questions rather than assertions to prove, while the Section 3 necessary condition pair `(r3)` and its refutation via the order-600 counterexample are formalized in full.

## Section-to-Module Mapping

| Source section / result | Lean module & declarations |
|:--- |:--- |
| Section 1, Definition of $\mathrm{os}(G)$, domination, strong domination; Section 2, Lemma 2.2(ii), Lemma 2.3, Lemma 2.4, Hall's marriage criterion | `PaperLib.GroupTheory.Order.OrderSequence` (`Group.orderSequence`, `Group.osDominates`, `Group.osStronglyDominates`, `Group.not_osStronglyDominates_of_not_osDominates`, `Group.not_osStronglyDominates_of_orderMultipleCount_lt`, `Group.osStronglyDominates_iff_hall`, `Group.existsUnique_mul_of_orderOf_eq_mul_of_coprime`) |
| Section 1, Theorem 1.1 (Cameron–Dey [4, Theorem 8]) and Section 2, Lemmas 2.2, 2.3, 2.4 | `Papers.arxiv_2610_24950.CoprimeExtensions` (`theorem_1_1`, `theorem_1_1_semidirect`, `lemma_2_2_i`, `lemma_2_2_ii`, `lemma_2_3`, `lemma_2_4`) |
| Section 2, Central products, equation `(r1)`, and Lemma 2.1(i)–(ii) on extraspecial $2$-groups $D_8^{\circ n}$ and $Q_8 \circ D_8^{\circ (n-1)}$ | `Papers.arxiv_2610_24950.ExtraspecialTwo` (`D8CentralPow`, `Q8D8CentralPow`, `nonempty_mulEquiv_d8_central_d8_q8_central_q8`, `exponent_d8CentralPow`, `lemma_2_1_i`, `exponent_q8D8CentralPow`, `lemma_2_1_ii`) |
| Section 2, Theorem 2.5(i)–(iii) and small-group table ($n = 2, 3, 4$) | `Papers.arxiv_2610_24950.Theorem25` (`Theorem25G`, `Theorem25K`, `theorem25_i`, `theorem25_ii`, `theorem25_iii`, `theorem25_table_n2`, `theorem25_table_n3`, `theorem25_table_n4`) |
| Section 2, Theorem 2.6(i)–(iii) and small-group table ($s = 1, 2, 3$) | `Papers.arxiv_2610_24950.Theorem26` (`Theorem26G`, `Theorem26H`, `Theorem26K`, `theorem26_i`, `theorem26_ii`, `theorem26_iii`, `theorem26_table_s1`, `theorem26_table_s2`, `theorem26_table_s3`) |
| Section 2, Bipartite graph $\mathcal{G}_{G,H,K}$, Hall criterion, orders $150, 450, 240, 600$ examples; Section 3, condition `(r3)` | `Papers.arxiv_2610_24950.ExamplesAndGraph` (`orderDivisibilityGraph`, `osStronglyDominates_iff_hall_graph`, `SatisfiesNecessaryR3`, `orderType_G₁_prod_H₁`, `orderType_K₁`, `orderType_G₂_prod_H₂`, `orderType_K₂`, `orderType_G₃_prod_H₃`, `orderType_K₃`, `orderType_G₄_prod_H₄`, `orderType_K₄`, `satisfiesNecessaryR3_G₄_H₄_K₄`, `not_osStronglyDominates_G₄_prod_H₄_K₄`) |
