# Cantor's Powerset Theorem, Graph-Theoretically (`arXiv:2602.13663v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saeed Salehi's paper *"Cantor's Powerset Theorem, Graph-Theoretically"* (`arXiv:2602.13663v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared `Digraph`, `Digraph.outNeighborSet`, and `Digraph.walkOutSet` abstractions from `Mathlib` and `PaperLib`.

## Formalization Notes

Formalization notes for Saeed Salehi, *"Cantor's Powerset Theorem, Graph-Theoretically"* (`arXiv:2602.13663v2`, `arXiv-Cantor-graph.tex`):

None.

## Source & Attribution

- **Title**: *Cantor's Powerset Theorem, Graph-Theoretically*
- **Author(s)**: Saeed Salehi
- **Copyright**: Copyright © 2026 Saeed Salehi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13663 (`arXiv:2602.13663v2`); DOI: https://doi.org/10.1080/00255572.2026.2648570; arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All mathematical definitions, arguments, inclusion laws, and corollaries in the compiled LaTeX source (`arXiv-Cantor-graph.tex`, lines 1–187; mathematical body in lines 47–136) are formalized under standard Lean axioms across two submodules inside `namespace Papers.arxiv_2602_13663` and exported by `Papers/arxiv_2602_13663.lean`:

- **`Papers/arxiv_2602_13663/Defs.lean`**:
  - `IsLooped`, `IsUnlooped`: vertex loop predicates (`D.Adj v v` and `¬ D.Adj v v`), related to `Digraph.IsLoopless`.
  - `antiDiag` ($\mathcal{D}$): Cantor's anti-diagonal set $\{u \in V \mid \neg u E u\}$.
  - `antiDiagNat` ($\mathcal{D}_n$): Quine's $n$-step anti-diagonal set of vertices with no closed directed walk of length $n + 1$, defined via `Digraph.walkOutSet` with finite-sequence (`Fin (n + 2) → V`), list-chain (`List V`), and `antiDiagNat_zero` ($\mathcal{D}_0 = \mathcal{D}$) characterizations.
  - `IsInfiniteWalkFrom`, `antiDiagInf` ($\mathcal{D}_\infty$): Raja's anti-diagonal set of vertices admitting no infinite outgoing directed walk.
  - `antiDiagSet` ($\mathcal{D}_S$): Salehi's generalized anti-diagonal set for $S \subseteq \mathbb{N}$.
  - `memDigraph`: the directed membership graph $(V, E_f)$ with $v E_f w \iff w \in f(v)$ and `(memDigraph f).outNeighborSet v = f v`.
- **`Papers/arxiv_2602_13663/Main.lean`**:
  - **Cardinality and pigeonhole arguments**: `card_range_outNeighborSet_le`, `exists_set_ne_outNeighborSet_of_finite` ($n < 2^n$), `mk_range_outNeighborSet_lt_mk_set`, and `exists_set_ne_outNeighborSet` ($|V| < 2^{|V|}$).
  - **Cantor's diagonal argument**: `mem_symmDiff_outNeighborSet_antiDiag` ($v \in \mathsf{Out}(v) \mathbin{\triangle} \mathcal{D}$) and `antiDiag_ne_outNeighborSet`.
  - **Non-outgoing theorems for $\mathcal{D}_n$, $\mathcal{D}_\infty$, and $\mathcal{D}_S$**: `antiDiagNat_subset_outNeighborSet_imp`, `antiDiagNat_ne_outNeighborSet`, `antiDiagInf_subset_outNeighborSet_imp`, `antiDiagInf_ne_outNeighborSet`, `antiDiagSet_subset_outNeighborSet_imp` (with explicit `S.Nonempty`), and `antiDiagSet_ne_outNeighborSet`.
  - **Inclusion and intersection laws**: `antiDiagInf_subset_antiDiagNat`, `antiDiagNat_subset_antiDiag`, `antiDiagSet_eq_biInter` ($\mathcal{D}_S = \bigcap_{n \in S} \mathcal{D}_n$), `antiDiagSet_singleton`, and `antiDiagInf_subset_antiDiagSet`.
  - **Cantor's powerset theorem corollaries**: `cantor_not_surjective_of_antiDiag`, `cantor_not_surjective_of_antiDiagNat`, `cantor_not_surjective_of_antiDiagInf`, and `cantor_not_surjective_of_antiDiagSet`.
  - **Witnesses**: `witnessDigraph_separations` on a 5-vertex digraph separating $\mathcal{D}_\infty$, $\mathcal{D}_1$, $\mathcal{D}_2$, and $\mathcal{D}$, and `sharpness_empty_set_complete_fin_two` showing the necessity of `S.Nonempty`.

Note that the formalization works over an arbitrary universe-polymorphic vertex type `V : Type*` without requiring `[Nonempty V]`, strictly generalizing the paper's standing nonempty-vertex assumption while applying identically to nonempty directed graphs.
