# On The Number of Irreducible FAT Colorings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saeed Shaebani**, *On The Number of Irreducible FAT Colorings*
(`arXiv:2606.22374v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Saeed Shaebani, *On The Number of Irreducible FAT Colorings*, `arXiv:2606.22374v1` (2026),
https://arxiv.org/abs/2606.22374.

All numbered definitions (`Definition 1` and `Definition 2`) and the main theorem (`Theorem 1`) in
`Irreducible.tex` hold as stated under the paper's standing assumption of finite nonempty simple
graphs. One minor parameter-range qualification in an unnumbered background remark in Section 2 is
recorded below.

### 1. Section 2, Lines 147–155 (`Irreducible.tex`): Explicit Parameter Formula on Edgeless Graphs

- **Source statement** (`Irreducible.tex`, Lines 147–155): Given a FAT $k$-coloring
  $V_1, \dots, V_k$ of a graph $G$ with parameters $\alpha, \beta \in [0, 1]$ and a positive
  divisor $\ell$ of $k$ with $\ell \neq 1$, merging groups of $k / \ell$ color classes into $\ell$
  blocks $W_1, \dots, W_\ell$ produces a FAT $\ell$-coloring with parameters
  $\alpha' = \frac{k}{\ell}\alpha$ and $\beta' = \beta + \left(\frac{k}{\ell} - 1\right)\alpha$.
- **Discrepancy on edgeless graphs**: By definition (`Irreducible.tex`, Lines 96–104), FAT
  parameters must belong to $[0, 1]$, and the paper's standing scope (`Irreducible.tex`, Line 69)
  includes finite nonempty graphs without edges (hence Line 113 explicitly assumes a vertex of
  positive degree before deriving $\beta + (k - 1)\alpha = 1$). On an edgeless graph such as
  $G = \overline{K_4}$ (`⊥ : SimpleGraph (Fin 4)`), every vertex has degree $0$, so $\alpha = 1$
  and $\beta = 1$ belong to $[0, 1]$ and satisfy the defining FAT $4$-coloring equations for the
  singleton partition $\{\{0\}, \{1\}, \{2\}, \{3\}\}$. Merging pairs of singletons for
  $\ell = 2 \mid 4$ ($\ell \neq 1$) gives $\alpha' = \frac{4}{2} \cdot 1 = 2 \notin [0, 1]$ and
  $\beta' = 1 + \left(\frac{4}{2} - 1\right) \cdot 1 = 2 \notin [0, 1]$.
- **Lean formalization** (`Papers/arxiv_2606_22374/Coarsening.lean`):
  - `Papers.arxiv_2606_22374.not_isFatColoringWith_edgeless_fin4_uniformMerge`: machine-checked
    counterexample on `⊥ : SimpleGraph (Fin 4)` with $k = 4$, $\ell = 2$, and $\alpha = \beta = 1$.
  - `Papers.arxiv_2606_22374.IsFatKColoring.uniformMerge`: proves unconditionally (including on
    edgeless graphs and for $\ell = 1$) that the merged $\ell$-coloring is a FAT $\ell$-coloring of
    $G$.
  - `Papers.arxiv_2606_22374.IsFatColoringWith.uniformMerge`: proves that when $G$ possesses a
    vertex of positive degree (as in Line 113), $\beta + (k - 1)\alpha = 1$ holds and the explicit
    parameters $\alpha' = \frac{k}{\ell}\alpha$ and $\beta' = \beta + \left(\frac{k}{\ell} - 1\right)\alpha$
    both lie in $[0, 1]$ and witness `IsFatColoringWith`.

## Source & Attribution

- **Title**: *On The Number of Irreducible FAT Colorings*
- **Author(s)**: Saeed Shaebani
- **Copyright**: Copyright © 2026 Saeed Shaebani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22374 (`arXiv:2606.22374v1` / `arXiv:2606.22374v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every definition, structural property, case classification, and theorem in `Irreducible.tex` is
formalized in `namespace Papers.arxiv_2606_22374` on top of `SimpleGraph V` and
`Finpartition (Set.univ : Set V)` under standard Lean axioms:

- **Section 1 (`Papers/arxiv_2606_22374/Defs.lean`)**:
  - Neighbor count `edgeCount G v S` (`e(v, S) = |N_G(v) ∩ S|`), FAT colorings `IsFatColoringWith`,
    `IsFatKColoring`, and `IsFatColoring`.
  - Fundamental parameter identity `add_sub_one_mul_eq_one_of_isFatColoringWith`
    ($\beta + (k - 1)\alpha = 1$ when $G$ has a vertex of positive degree) and the connected
    $d$-regular bound `card_parts_le_deg_add_one_of_connected_regular` ($k \le d + 1$).
  - Existence of the trivial $1$-coloring (`isFatKColoring_one_top`) and the FAT chromatic number
    `fatChromaticNumber` ($\chi^{\mathrm{FAT}}(G)$).
- **Section 2 (`Papers/arxiv_2606_22374/Coarsening.lean`)**:
  - Equivalence between union-of-blocks refinement (`IsFinerPartition`) and `Finpartition` order
    (`isFinerPartition_iff_le`), the coarsening order `Coarsens` ($\preceq$, `Definition 1`) and
    `StrictlyCoarsens` ($\prec$), and the poset `FatColoring G` with minimum $1$-coloring element.
  - Preservation of FAT colorings under uniform block merging (`IsFatKColoring.uniformMerge` and
    `IsFatColoringWith.uniformMerge`; see `## Formalization Notes` for the edgeless-graph
    parameter-range note and `not_isFatColoringWith_edgeless_fin4_uniformMerge`).
  - Irreducible and reducible FAT colorings (`IsIrreducibleFatColoring`, `IsReducibleFatColoring`,
    `Definition 2`) and the generating-set theorem `exists_isIrreducibleFatColoring_coarsens`.
- **Section 3 (`Papers/arxiv_2606_22374/{SmallCases,IsolatedClique,MainTheorem}.lean`)**:
  - Case $s = 1$ (`ncard_irreducibleFatColorings_completeGraph`): every complete graph $K_n$ with
    $n > 1$ admits `singletonPartition` as its unique irreducible FAT coloring.
  - Case $s = 2$ (`isFatColoring_cycleGraph_six_iff`,
    `ncard_irreducibleFatColorings_cycleGraph_six`): the six-cycle $C_6$ (`SimpleGraph.cycleGraph 6`)
    admits three FAT colorings ($\varphi_1, \varphi_2, \varphi_3$) and two irreducible FAT
    colorings ($\varphi_2, \varphi_3$).
  - Case $s \ge 3$ (`isIrreducibleFatColoring_completePlusIsolated_iff`,
    `ncard_irreducibleFatColorings_completePlusIsolated`): the graph $K_{s-1} \cup K_1$
    (`completePlusIsolated s`) admits one irreducible FAT coloring with $\{0\}$ as a color class and
    $s - 1$ irreducible FAT colorings $f_1, \dots, f_{s-1}$ without $\{0\}$ as a color class, for a
    total of $s$.
  - Main theorem (`Theorem 1`, `exists_graph_ncard_irreducibleFatColorings_eq` and
    `exists_graph_natCard_maximal_fatColoring_eq`): for every positive integer $s$, there exists a
    finite nonempty simple graph possessing $s$ irreducible FAT colorings.
