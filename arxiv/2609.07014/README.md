# Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs (`arXiv:2609.07014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saieed Akbari and Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs*.

## Formalization Notes

Formalized source: Saieed Akbari and Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs*, `arXiv:2609.07014` (2026-09-07), `main.tex`.

None.

*(Formalization note: Remark 9 in `main.tex` states in its opening sentence that the constant "$5.5$" cannot be replaced by any $c \ge \sqrt{6}$, omitting the radical on $\sqrt{5.5}$ that appears in the theorem statement, the abstract, the introduction, and the displayed bound $\lceil 6 / (c\sqrt{6}) \rceil + 1 = 2$ within the same remark; this minor typographical omission does not affect the theorem or the sharpness argument.)*

## Source & Attribution

- **Title**: *Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs*
- **Author(s)**: Saieed Akbari, Arash Beikmohammadi
- **Copyright**: Copyright © 2026 Saieed Akbari and Arash Beikmohammadi (retained by the authors under CC BY 4.0; no explicit copyright notice line appears in `main.tex`).
- **Source**: [`https://arxiv.org/abs/2609.07014`](https://arxiv.org/abs/2609.07014) (`arXiv:2609.07014v1`, 2026-09-07; arXiv math.CO (2026); `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The underlying work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_07014.lean`, `Papers/arxiv_2609_07014/*.lean`) and accompanying `README.md` are an AI-generated mathematical formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable theorem, lemma, problem resolution, corollary, remark, and sharpness witness in `main.tex` is formalized without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem assumptions:

- **Computer-search-free proofs**: Theorem 1 ($\chi(G) \le \lceil m / \sqrt{n} \rceil$ for $n \ge 5$) and the sharp ceiling-free bound Theorem 5 ($\chi(G) \le m / \sqrt{n}$ for $n \ge 14$) are proved directly without invoking exhaustive finite graph searches.
- **Unconditional triangle-free order bounds**: In Section 4 (Theorem 6), Case 2 uses Chvátal's theorem $f(4) = 11$, which is proved directly in `PaperLib.Combinatorics.SimpleGraph.TriangleFreeOrder` via Brooks' theorem, odd girth, and $5$-cycle neighborhood analysis (with the Grötzsch graph realized as `(cycleGraph 5).mycielskian` in `PaperLib.Combinatorics.SimpleGraph.Mycielskian`). Case 3 cites $f(5) = 22$ in the preprint whereas the inequality $n_H \le 12.375$ only requires $f(5) \ge 13$; our formalization proves $15 \le f(5)$ directly in `Papers.arxiv_2609_07014.Preliminaries` from $f(4) = 11$ and the paper's recursion $f(k) \ge f(k - 1) + k - 1$ (Lemma 4), avoiding any unverified computer search.
- **Density generalization**: Lemma 3 (`Papers.arxiv_2609_07014.card_edgeFinset_ge_of_connected_of_isChromaticCritical`) strictly generalizes the paper's density inequality by omitting the unused hypothesis $\chi(G) = k$; `Papers.arxiv_2609_07014.exists_subgraph_isChromaticCritical_card_edgeFinset_ge` provides the existential form retaining $\chi(G) = k$.

## Module Structure

- **`Papers.arxiv_2609_07014`** (`Papers/arxiv_2609_07014.lean`): Top-level umbrella module re-exporting all formalization results for the paper.
- **`Papers.arxiv_2609_07014.Preliminaries`** (`Papers/arxiv_2609_07014/Preliminaries.lean`): Critical-subgraph density inequality, recursive and quadratic lower bounds on the minimum triangle-free chromatic order $f(k)$, and $f(3) = 5$, $f(4) = 11$, $15 \le f(5)$.
- **`Papers.arxiv_2609_07014.SqrtOrderBound`** (`Papers/arxiv_2609_07014/SqrtOrderBound.lean`): General connected-graph upper bounds $\chi(G) \le \lceil m/\sqrt{n}\rceil$ ($n \ge 5$) and $\chi(G) \le m/\sqrt{n}$ ($n \ge 14$), together with the $13$-vertex sharpness graph ($K_5$ with $8$ pendants) and $14$-vertex witness ($K_5$ with $9$ pendants).
- **`Papers.arxiv_2609_07014.TriangleFreeBound`** (`Papers/arxiv_2609_07014/TriangleFreeBound.lean`): Main bound $\chi(G) \le \lceil m/\sqrt{5.5n}\rceil + 1$ for connected triangle-free $G \not\cong C_5$, affirmative resolution $\chi(G) \le \lceil m/(2\sqrt{n})\rceil + 1$ of the triangle-free problem, sharpness witnesses ($C_5$, the Grötzsch graph, and odd cycles $C_\ell$ for $7 \le \ell \le 21$), and the $C_5$-with-pendant witness showing $\sqrt{5.5}$ cannot be replaced by any $c \ge \sqrt{6}$.

Supporting general graph-theory infrastructure lives in:
- `PaperLib.Combinatorics.SimpleGraph.ChromaticCritical` (subgraph criticality, degree/edge bounds, connected subgraph extension, and odd-cycle characterization of $3$-critical graphs)
- `PaperLib.Combinatorics.SimpleGraph.Mycielskian` (Mycielski construction, triangle-freeness preservation, chromatic number increment, and Grötzsch graph)
- `PaperLib.Combinatorics.SimpleGraph.TriangleFreeOrder` ($f(k)$ API, exact small values $f(0..3)$, and Chvátal's theorem $f(4) = 11$)

## Source Correspondence

All paper declarations live in `namespace Papers.arxiv_2609_07014`.

| Source Location (`main.tex`) | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1 (line 71) | Small values $f(3)=5$, $f(4)=11$, $f(5) \ge 15$ | `minTriangleFreeOrder_three_eq_five`, `minTriangleFreeOrder_four_eq_eleven`, `fifteen_le_minTriangleFreeOrder_five` |
| §1 (`theorem: m over sqrt n`) | $\chi(G) \le \lceil m/\sqrt{n} \rceil$ for connected $n \ge 5$ | `chromaticNumber_le_ceil_div_sqrt` |
| §1 (`problem: triangle-free`), §4 (`corollary: problem`) | $\chi(G) \le \lceil m/(2\sqrt{n}) \rceil + 1$ for connected triangle-free graphs | `chromaticNumber_le_ceil_div_two_mul_sqrt_add_one` |
| §2 (`lemma: density`) | $m \ge n + \frac{k-3}{2} n_H$ for $k$-critical subgraph $H$ | `two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical`, `card_edgeFinset_ge_of_connected_of_isChromaticCritical`, `exists_subgraph_isChromaticCritical_card_edgeFinset_ge` |
| §2 (`lemma: f(k)`) | Recursion and quadratic bound $f(k) \ge \frac{k(k-1)}{2} + 2$ | `minTriangleFreeOrder_rec`, `minTriangleFreeOrder_quadratic_nat`, `minTriangleFreeOrder_quadratic_alt_nat`, `minTriangleFreeOrder_quadratic`, `minTriangleFreeOrder_quadratic_alt` |
| §3 (`theorem: no ceiling`) | Ceiling-free bound $\chi(G) \le m/\sqrt{n}$ ($n \ge 14$) and $n=13$ sharpness | `chromaticNumber_le_div_sqrt`, `chromaticNumber_le_floor_div_sqrt`, `k5WithEightPendants`, `div_sqrt_lt_five_k5WithEightPendants`, `exists_connected_card_thirteen_div_sqrt_lt_chromaticNumber`, `k5WithNinePendants`, `five_le_div_sqrt_k5WithNinePendants` |
| §4 (`theorem: triangle-free main`) | Main bound $\chi(G) \le \lceil m/\sqrt{5.5n} \rceil + 1$ ($G \not\cong C_5$) | `chromaticNumber_le_ceil_div_sqrt_eleven_halves_add_one` |
| §4 (`remark: sharpness`, `figure: grotzsch`) | Equality for $C_5$, Grötzsch graph $G_{11}$, and $C_\ell$ ($7 \le \ell \le 21$) | `cycleGraph_five_eq_corollary_bound`, `isEmpty_mycielskian_cycleGraph_five_iso_cycleGraph_five`, `grotzschGraph_eq_triangleFree_main_bound`, `cycleGraph_odd_eq_triangleFree_main_bound` |
| §4 (`remark: constant`) | $C_5$ with pendant vertex fails for every $c \ge \sqrt{6}$ | `cycleGraphFiveWithPendant`, `isEmpty_cycleGraphFiveWithPendant_iso_cycleGraph_five`, `ceil_div_mul_sqrt_add_one_cycleGraphFiveWithPendant_eq_two`, `not_chromaticNumber_le_ceil_div_mul_sqrt_of_sqrt_six_le` |
