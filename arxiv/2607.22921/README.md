# Hereditary Pattern-Free Classes Are Not Always $2$-WQO (`arXiv:2607.22921v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were found in the compiled LaTeX source `2wqo-pattern.tex` (`arXiv:2607.22921v1`).

### Formalization Notes

- In Section 2, Lemma 2.1 part (3), the proof selects $k$ vertices of $L_j \cap I$ and inspects the smallest and largest neighborhoods $A \subseteq B$, implicitly assuming $k \ge 1$. For $k = 0$ (and $k = 1$), the bound $|L_{j+1} \cap I^+| \ge k - 1$ holds trivially in $\mathbb{N}$ since $0 - 1 = 1 - 1 = 0$, so `clean_consecutive_layers_interval_propagation` holds uniformly for all $k \in \mathbb{N}$ without requiring $1 \le k$.
- In Section 1, the preprint cites Brignall, Engen, and Vatter (Proposition 4.4) for the fact that $\mathcal{C} = \mathrm{Age}(W_\infty)$ is not $2$-wqo. The formalization proves this directly in `Papers/arxiv_2607_22921/NotTwoWqo.lean` under standard Lean axioms (`not_isTwoWqo_widdershinsClass`), making the combined theorem `widdershinsClass_hereditary_patternFree_not_isTwoWqo` completely self-contained.

## Source & Attribution

- **Title**: *Hereditary pattern-free classes are not always 2-wqo*
- **Author(s)**: Robert Brignall
- **Copyright**: Copyright © 2026 Robert Brignall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22921 (`arXiv:2607.22921v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural properties, lemmas, and main theorems of `2wqo-pattern.tex` (`arXiv:2607.22921v1`), **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Main theorem**: The Widdershins age $\mathcal{C} = \mathrm{Age}(W_\infty)$ (`Papers.arxiv_2607_22921.widdershinsClass`) is $(14, 4)$-pattern-free (`widdershinsClass_isPatternFreeAt_fourteen_four`) and hence pattern-free (`widdershinsClass_isPatternFree`).
- **Non-$2$-wqo result (Abstract and Section 1, Proposition 4.4 of Brignall–Engen–Vatter)**: Rather than assuming the cited non-$2$-wqo property externally, `NotTwoWqo.lean` proves unconditionally under standard Lean axioms that $\mathcal{C}$ is not $2$-well-quasi-ordered (`not_isTwoWqo_widdershinsClass`, and more generally not $k$-wqo for any $k \ge 2$ in `not_isKWqo_widdershinsClass`), yielding the full combined result `widdershinsClass_hereditary_patternFree_not_isTwoWqo`.

## Module Structure

- `Papers/arxiv_2607_22921.lean` — Top-level entry module exporting the full formalization.
- `Papers/arxiv_2607_22921/Defs.lean` — Vertex set $U \cup V$ (`WiddershinsVertex`), the infinite Widdershins graph $W_\infty$ (`widdershinsGraph`), its hereditary age $\mathcal{C} = \mathrm{Age}(W_\infty)$ (`widdershinsClass`), and the canonical linear order $v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$.
- `Papers/arxiv_2607_22921/Widdershins.lean` — Alternating order-adjacency characterization, interval expansions $I^+$ and $I^{+t}$ (`intervalExpand`, `intervalExpandIter`), outside-interval cardinality bounds for $I^{+3}$, interior non-consecutive witness extraction (`exists_mem_Ioo_not_covBy`), distinguishing vertices (`mem_intervalExpand_of_adj_xor`), and neighborhood inclusions.
- `Papers/arxiv_2607_22921/NotTwoWqo.lean` — Finite induced Widdershins subgraphs $W_k$ (`finWiddershinsGraph`), canonical $2$-labeling (`finWiddershinsLabel`), embedding rigidity (`eq_of_label_preserving_embedding_finWiddershinsGraph`), and unconditional proofs of `¬ widdershinsClass.IsTwoWqo` and `¬ widdershinsClass.IsKWqo k` ($k \ge 2$).
- `Papers/arxiv_2607_22921/PatternFree.lean` — Clean embedded patterns (`IsCleanEmbeddedPattern`), interval propagation (`lemma_interval_propagation`), reduction from $(14, 4)$-patterns to clean $(10, 4)$-patterns (`exists_clean_subpattern_of_embedding`), refutation of clean $(10, 4)$-patterns (`not_isCleanEmbeddedPattern_ten_four`), main pattern-freeness theorems (`widdershinsClass_isPatternFreeAt_fourteen_four`, `widdershinsClass_isPatternFree`, `widdershinsClass_hereditary_patternFree_not_isTwoWqo`), and the concrete finite witness `finWiddershinsGraph_four_witness`.

## Reusable Library Extensions

Foundational definitions and properties of graph ages $\mathrm{Age}(G)$, finite $L$-labeled graph preorders, $k$-well-quasi-ordering, and Duron–Mählmann–Toruńczyk layered $(m, r)$-patterns live in:

- `PaperLib/Combinatorics/HereditaryGraph/Age.lean`
- `PaperLib/Combinatorics/HereditaryGraph/Pattern.lean`
