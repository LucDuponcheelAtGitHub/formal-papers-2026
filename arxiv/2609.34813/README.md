# Some Étale Groupoids as Groupoids of Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark V. Lawson, *"Some étale groupoids as groupoids of fractions"* (`arXiv:2609.34813`).

## Formalization Notes

Reference source: Mark V. Lawson, *"Some étale groupoids as groupoids of fractions"*, `arXiv:2609.34813`, `PMA.tex` (compiled text lines 1–721 through `\end{document}`).

### 1. Proposition `prop:eleven` (`PMA.tex` lines 598–600): Left vs. Right Reversibility (and Standing Cancellativity)

#### Compiled source statement
In `PMA.tex` (`arXiv:2609.34813`, lines 598–600):
> If $(X, M)$ is a topological directed strongly partial action then $C(X, M)$ is an étale cancellative right reversible category with respect to the topology with base $\alpha$.

#### Note
1. **Reversibility side**: Under the paper's left-to-right composition ($ab$ defined when $\mathbf{r}(a) = \mathbf{d}(b)$), a category $C$ is *left reversible* when $aC \cap bC \neq \varnothing$ for all $a, b \in C$ with $\mathbf{d}(a) = \mathbf{d}(b)$ (`PMA.tex` lines 205–206), and *right reversible* when $Ca \cap Cb \neq \varnothing$ for $\mathbf{r}(a) = \mathbf{r}(b)$. Section 2 (`prop:three` at lines 250–252 and the summary at lines 383–387) proves that directed strongly partial actions yield **left reversible** categories $C(X, M)$, which is precisely the hypothesis required by `them:four` and `them:main`. As stated at line 599, "right reversible" is reversed: a directed topological strongly partial action need not make $C(X, M)$ right reversible.
2. **Standing cancellativity hypothesis**: Cancellativity of $C(X, M)$ requires the standing assumption from Section 2 (`lem:two` and lines 260, 337, 577) that the monoid $M$ is cancellative (`[IsCancelMul M]`).

#### Lean counterexample
In [TopologicalAction.lean](Papers/arxiv_2609_34813/TopologicalAction.lean), `Papers.arxiv_2609_34813.shiftPartialOp_not_right_reversible` constructs a concrete counterexample on the global binary shift `shiftPartialOp : PartialOp (ℕ → Bool) (Multiplicative ℕ)` with the Cantor product topology on `ℕ → Bool`. It verifies that `shiftPartialOp` satisfies every standing and local hypothesis of the paper (`PartialActionCat shiftPartialOp` is an étale cancellative left reversible topological category, and `Multiplicative ℕ` embeds injectively into `Multiplicative ℤ` via `natToIntMultHom`), yet exhibits morphisms
$$f : \mathrm{true} :: \mathrm{false}^{\omega} \longrightarrow \mathrm{false}^{\omega}, \qquad g : \mathrm{false}^{\omega} \longrightarrow \mathrm{false}^{\omega}$$
both labeled by $1 \in \mathbb{N}$, which share the codomain $\mathrm{false}^{\omega}$ while admitting no object $z$ and morphisms $c : z \longrightarrow x$, $d : z \longrightarrow y$ with $c \gg f = d \gg g$.

#### Sharp amended statement
In [TopologicalAction.lean](Papers/arxiv_2609_34813/TopologicalAction.lean), `Papers.arxiv_2609_34813.partialActionCat_etale_cancellative_leftReversible` proves the amended statement for any topological directed strongly partial action `P : PartialOp X M` of a cancellative monoid `[IsCancelMul M]`: `PartialActionCat P` is an étale (`IsEtaleCategory`), topological (`IsTopologicalCategory`), cancellative (`IsCancellativeCategory`), and **left reversible** (`IsLeftReversibleCategory`) category. Consequently, `leftFracGroupoid_partialActionCat_etale_groupoid` embeds `PartialActionCat P` into its étale topological groupoid of fractions `LeftFracGroupoid (PartialActionCat P)`.

## Source & Attribution

- **Title**: *Some étale groupoids as groupoids of fractions*
- **Author(s)**: Mark V. Lawson
- **Copyright**: Copyright © 2026 Mark V. Lawson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34813 (`arXiv:2609.34813v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and motivating examples across Sections 1–3 of the compiled preprint `PMA.tex` (`arXiv:2609.34813`, lines 1–721 through `\end{document}`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external postulates or sorry placeholders.

One statement discrepancy in Proposition 3.8 (`prop:eleven`, `PMA.tex` lines 598–600) is repaired: under the paper's left-to-right composition convention, a topological directed strongly partial action of a cancellative monoid yields a left reversible (rather than right reversible) étale cancellative category $C(X, M)$. See `## Formalization Notes` for the compiled counterexample and amended statement.

## Module Structure & Source Correspondence

| Module | Source Coverage (`PMA.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [PartialAction.lean](Papers/arxiv_2609_34813/PartialAction.lean) | Section 1–2 (`lem:one`, `lem:two`, `lem:ten`, `prop:three`, `rem:trump`; lines 100–257) | `PartialOp`, `PartialTriple`, `PartialActionCat`, `isPartialAction_iff_triple_mulClosed`, `isPartialAction_iff_exists_category_comp`, `IsCancellativeCategory`, `instIsCancellativeCategoryPartialActionCat`, `PartialOp.IsStronglyPartialAction`, `isLeftReversibleCategory_iff`, `isLeftReversibleCategory_of_isDirected`, `isLeftReversibleCategory_of_isGlobalAction` |
| [EtaleCategory.lean](Papers/arxiv_2609_34813/EtaleCategory.lean) | Section 3 (`lem:base-base` + dual, `lem:local-sections` + dual, `prop:open-multiplication`, `cor:mary`; lines 400–470) | `IsDomainInjective`, `IsRangeInjective`, `IsLocalBisection`, `IsOpenLocalBisection`, `isTopologicalBasis_open_isDomainInjective`, `isTopologicalBasis_open_isRangeInjective`, `IsDomainInjective.mul`, `IsRangeInjective.mul`, `IsLocalBisection.mul`, `isOpenMap_totalCompMap`, `IsOpenLocalBisection.mul`, `isTopologicalBasis_openLocalBisections`, `isOpen_identitiesSet` |
| [GroupoidOfFractions.lean](Papers/arxiv_2609_34813/GroupoidOfFractions.lean) | Section 1–2 (`them:four`, `them:five`; lines 116–120, 260–351) | `LeftFracGroupoid`, `leftFracInclusion`, `IsGroupoidOfFractions`, `isoCatOfGroupoidOfFractions`, `existsUnique_functor_of_comp_eq`, `TripleGroupoid`, `RWGroupoid`, `rwGroupoidIsoCat` |
| [FractionTopology.lean](Papers/arxiv_2609_34813/FractionTopology.lean) | Section 3 (`lem:kingdoms`, `them:main`, Remark, `them:twelve`; lines 475–572, 637–664) | `fracBisectionSet`, `betaBetaInv`, `isTopologicalBasis_betaBetaInv`, `instIsTopologicalGroupoidLeftFracGroupoid`, `instIsEtaleCategoryLeftFracGroupoid`, `isOpenEmbedding_leftFracInclusionTotal`, `wideSubcategory_etale_cancellative_and_fracBasis` |
| [TopologicalAction.lean](Papers/arxiv_2609_34813/TopologicalAction.lean) | Section 3 (`prop:eleven` repaired and Renault–Williams basis correspondence; lines 577–628) | `PartialOp.IsTopologicalStronglyPartialAction`, `PartialOp.slicePreimage`, `PartialActionCat.basicOpen`, `partialActionCat_etale_cancellative_leftReversible`, `leftFracGroupoid_partialActionCat_etale_groupoid`, `rwBasicOpen`, `image_rwBasicOpen_rwGroupoid`, `shiftPartialOp_not_right_reversible` |
| [GraphExample.lean](Papers/arxiv_2609_34813/GraphExample.lean) | Section 2–3 (`ex:mark` and final Paterson-topology example; lines 353–375, 666–681) | `totalPrefix`, `prependTotal`, `cylinderSet`, `graphShiftPartialOp`, `mem_rwTotalSet_graphShiftPartialOp_iff_prepend`, `invPrefixSet`, `prefixImageSet`, `patersonRWSet`, `patersonRWSet_eq_image_rwBasicOpen`, `image_rwBasicOpen_eq_iUnion_patersonRWSet`, `rwGroupoidLawsonTopology_eq_patersonTopology`, `isTopologicalBasis_patersonRWBasis`, `GraphPathTopology`, `completeTwoQuiver_exMark_and_paterson_witness` |
| [../arxiv-2609.34813.lean](Papers/arxiv_2609_34813/) | Full compiled paper (`PMA.tex`, lines 1–721) | Public umbrella module exporting all six submodules |

## Reusable Infrastructure

Foundational definitions for topological and étale categories on `Quiver.Total C` (`CategoryTheory.IsTopologicalCategory`, `CategoryTheory.IsEtaleCategory`), topological groupoids (`TauCeti.IsTopologicalGroupoid`), finite quiver paths (`TauCeti.Quiver.TotalPath`), and infinite directed rays in quivers (`Quiver.InfinitePath`, `Quiver.CompleteTwoQuiver`) are imported from `TauCeti`, `PaperLib.Topology.CategoryTheory.Basic`, and `PaperLib.Combinatorics.Quiver.InfinitePath`.

## Formalization Notes on Minor Proof Notation

Several minor typographical slips appear in compiled proof and example prose without affecting the truth of the main theorems (aside from Proposition `prop:eleven` in `## Formalization Notes`):
- Proof of `lem:ten` (`PMA.tex` lines 231–232): writes "right reversible" while proving left reversibility.
- Proof of `them:five` (`PMA.tex` line 343): writes $C(X, N)$ for $C(X, M)$ (consistent with line 346).
- Proof of `lem:local-sections` (`PMA.tex` lines 440–442): writes $\mathbf{d}(ab) = \mathbf{d}(b)$ and $b = c$ under left-to-right composition instead of $\mathbf{d}(ab) = \mathbf{d}(a)$ and $b = d$.
- Proof of `them:main` (`PMA.tex` lines 533, 561): writes $(ap_1)$ for $(a_1 p)$ and $\mathbf{d}(v_1) = \mathbf{d}(v_2)$ where $u_1 = u_2$ directly yields $\mathbf{r}(v_1) = \mathbf{r}(v_2)$ so $v_1 = v_2$ by $\mathbf{r}$-injectivity of $V$.
- Proof of `prop:eleven` (`PMA.tex` line 607): writes $O(mn, U)$ with swapped arguments for $O(U, mn)$ and $O((U)m^{-1}, n)$ for the second factor; covering a composable pair in $O(U, mn)$ directly uses $O(U, m)$ and $O(X, n)$ (`mulTotalSet_basicOpen_subset`).
- Final example (`PMA.tex` line 667): writes $C(G^{\ast}, \mathbb{N})$ for $C(G^{\omega}, \mathbb{N})$.

## Verification

- Built and linted via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2609_34813'`, and `lake exe axioms --module 'Papers.arxiv_2609_34813'`.
