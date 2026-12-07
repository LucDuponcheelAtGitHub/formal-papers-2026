# Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs (`arxiv-2603.15543`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of C. Mendes Araújo, Faustino Maciala, and Pedro Patrício,
*Drazin inverses and walk structure of oriented Dutch windmill graphs* (`arXiv:2603.15543v1`), from
`Oriented_Duch_Windmill.tex`.

## Source & Attribution

- **Title**: *Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs*
- **Author(s)**: C. Mendes Araújo, Faustino Maciala, Pedro Patrício
- **Copyright**: Copyright © 2026 C. Mendes Araújo, Faustino Maciala, Pedro Patrício (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15543 (`arXiv:2603.15543v1`); DOI: https://doi.org/10.1515/ms-2025-1060; De Gruyter Mathematics (Crelle / Forum Math. / Adv. Calc. Var.) (Rank #140)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Section 1 (`Oriented_Duch_Windmill.tex`, line 297, `arXiv:2603.15543v1`) — Repairable typographical equation in the Drazin inverse definition**:
  In Section 1 (`line 297`), the defining equations of the Drazin inverse $A^D$ of an $n \times n$
  real matrix $A$ are printed as $A^{k+1}X = A^k$, $XAX = A$, and $AX = XA$ for some non-negative
  integer $k$, with $XAX = A$ appearing in place of the standard Drazin equation $XAX = X$.
  Under the literal equation $XAX = A$:
  - Uniqueness fails even for $2 \times 2$ nilpotent matrices: for
    $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, both $X = I_2$ and
    $X = -I_2$ satisfy $A^3 X = A^2$, $XAX = A$, and $AX = XA$, whereas the Drazin inverse
    $A^D = 0$ satisfies $A^D A A^D = 0 \neq A$ (proved under standard Lean axioms in
    [`Papers.arxiv_2603_15543.not_unique_drazin_typo_eq_self_two_by_two`](Papers/arxiv_2603_15543/DrazinInverse.lean)).
  - For every oriented Dutch windmill graph $D_n^m$ with $m \ge 2$ and $n \ge 3$ and adjacency
    matrix $M$, there is no integer $k \ge 0$ and no real matrix $X$ satisfying $M^{k+1}X = M^k$,
    $XMX = M$, and $MX = XM$ (proved under standard Lean axioms in
    [`Papers.arxiv_2603_15543.not_exists_drazin_typo_eq_self`](Papers/arxiv_2603_15543/DrazinInverse.lean)), and the
    Drazin inverse $M^D = \frac{1}{m} M^{n-1}$ satisfies `IsDrazinInverseOf M M^D (n - 1)` (where
    $M^D M M^D = M^D$) while violating $M^D M M^D = M$ (proved in
    [`Papers.arxiv_2603_15543.drazinInverse_not_satisfies_typo_eq_self`](Papers/arxiv_2603_15543/DrazinInverse.lean)).
  - **Sharp repair**: Replacing the typographical right-hand side $A$ in $XAX = A$ by $X$
    ($XAX = X$, formalized via `IsDrazinInverseOf`) restores uniqueness and yields all downstream
    theorems of Sections 3.1 and 3.2
    ([`Papers.arxiv_2603_15543.drazinIndex_adjMatrix`](Papers/arxiv_2603_15543/DrazinInverse.lean),
    [`Papers.arxiv_2603_15543.drazinInverse_adjMatrix`](Papers/arxiv_2603_15543/DrazinInverse.lean),
    [`Papers.arxiv_2603_15543.drazinInverse_adjMatrix_spec`](Papers/arxiv_2603_15543/DrazinInverse.lean), and their
    isomorphism and similarity transport theorems).

## Reusable `PaperLib` Foundations

General mathematical prerequisites absent from Mathlib and `TauCeti` live in concrete `PaperLib`
modules under standard Lean axioms:

- [`PaperLib.Combinatorics.Digraph.WalkCounting`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/WalkCounting.lean):
  recursive finite sets of fixed-length directed walks (`Digraph.finsetWalkLength`), the matrix
  power identity `(D.adjMatrix R ^ k) u v = (Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} : R)`,
  trace formulas, characteristic-zero nonvanishing and uniqueness criteria, and isomorphism
  transport for adjacency matrix powers and walk counts.
- [`PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/GeneralizedInverse/PolynomialIndex.lean):
  unit conjugation (`Units.conjRingEquiv`, `Units.conjAlgEquiv`), matrix similarity and
  reindexing invariance (`Matrix.drazinIndex_conj`, `Matrix.drazinInverse_conj`,
  `Matrix.minpoly_reindex`), one-sided power stabilization
  (`IsDrazinInverseOf.pow_mul_pow_succ_eq`), annihilating-polynomial Drazin criteria, and exact
  equality `drazinIndex a = (minpoly K a).rootMultiplicity 0` for integral elements and square
  matrices over a field.

## Module Architecture & Source Correspondence

- **Root export module**: [`Papers/arxiv_2603_15543.lean`](Papers/arxiv_2603_15543/)
  (`Papers.arxiv_2603_15543`).
- **[`Basic.lean`](Papers/arxiv_2603_15543/Basic.lean)**: canonical vertex model on `Fin (m * (n - 1) + 1)`
  (`Papers.arxiv_2603_15543.windmillCenter`, `Papers.arxiv_2603_15543.windmillPetalVertex`,
  `Papers.arxiv_2603_15543.windmillVertexEquiv`, `Papers.arxiv_2603_15543.petalStart`,
  `Papers.arxiv_2603_15543.petalEnd`), `Papers.arxiv_2603_15543.orientedDutchWindmill`, and
  adjacency characterizations (Section 1–2, `lines 306--380`).
- **[`Cycles.lean`](Papers/arxiv_2603_15543/Cycles.lean)**: looplessness, asymmetry for $n \ge 3$ and sharpness at
  $n = 2$, concrete $D_3^4$ witness, vertex degrees and arc
  count, petal cycles $C^k$ (`Papers.arxiv_2603_15543.windmillCycle`) and vertex sets $V^k$
  (`Papers.arxiv_2603_15543.windmillCycleVertices`), and isomorphic realizations
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill` (Section 2, `lines 321--387`).
- **[`WalkFragments.lean`](Papers/arxiv_2603_15543/WalkFragments.lean)**: intra-petal segments
  (`Papers.arxiv_2603_15543.petalSegmentWalk`), petal-to-center walks
  (`Papers.arxiv_2603_15543.petalToCenter`), cycle chains
  (`Papers.arxiv_2603_15543.windmillCycleChain`), shortest center-bridging walks
  (`Papers.arxiv_2603_15543.toCenterWalk`, `Papers.arxiv_2603_15543.fromCenterWalk`), and
  center-split walks (`Papers.arxiv_2603_15543.centerSplitWalk`) (Section 2, `lines 384--554`).
- **[`WalkDecomposition.lean`](Papers/arxiv_2603_15543/WalkDecomposition.lean)**: center-decision extractor, injectivity
  and uniqueness of `Papers.arxiv_2603_15543.centerSplitWalk`, center-avoiding vs.
  center-visiting dichotomy, and length `pn - 1` center-bridging reductions (Section 2,
  `lines 400--504`).
- **[`WalksSubOne.lean`](Papers/arxiv_2603_15543/WalksSubOne.lean)**: existence, uniqueness, and 1-based coordinate
  characterizations for walks of length `n - 1` within a petal and between
  distinct petals (Section 2, `lines 389--441`).
- **[`Walks.lean`](Papers/arxiv_2603_15543/Walks.lean)**: structural classification and exact enumeration of walks of
  lengths `2n - 1`, `pn - 1`, `n`, `n - 2`, and `2n - 2` (Section 2, `lines 453--554`).
- **[`AdjacencyMatrix.lean`](Papers/arxiv_2603_15543/AdjacencyMatrix.lean)**: exact rank `m * (n - 2) + 2` over any
  field `K` and `ℝ`, invertibility iff `m = 1` with `M⁻¹ = Mᵀ`, diagonal/trace identities for
  `M ^ n`, the five matrix-power assertions `\label{adj_pwr}` (`(1)`–`(5)`), and transport to
  arbitrary isomorphic realizations `Papers.arxiv_2603_15543.IsOrientedDutchWindmill`
  (Section 2 & 3, `lines 361--363`, `556--595`).
- **[`DrazinInverse.lean`](Papers/arxiv_2603_15543/DrazinInverse.lean)**: annihilating polynomial
  $X^{n - 1}(X^n - m)$ and non-annihilating $\varphi_1, \varphi_2, \varphi_3$, minimal-polynomial
  zero-multiplicity and exact Drazin index `n - 1`, non-group-invertibility,
  stabilization $M^{n - 1} = M^n (\frac{1}{m} M^{n - 1})$, closed-form formula
  $M^D = \frac{1}{m} M^{n - 1}$, exact nonzero entries equal to $\frac{1}{m}$, four-case and
  unique length-`(n - 1)` walk characterizations (Section 3.2), similarity and isomorphism
  transport, sharpness witnesses (`m = 1`, `m = 0`, `n = 2`), joint intended-domain witnesses on
  $D_3^2$ and $D_3^4$, and Section 1 (`line 297`) typographical-equation disproofs (Section 1, 2
  & 3.1–3.2, `lines 297`, `361--363`, `599--695`).
