# The converse to Borsuk's result on fans fails (`arXiv:2604.12517v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The converse to Borsuk's result on fans fails*
- **Author(s)**: Benjamin Vejnar
- **Copyright**: Copyright © 2026 Benjamin Vejnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12517 (`arXiv:2604.12517`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In 1954, Borsuk proved that every dendroid is hereditarily decomposable and one-dimensional, and
hence every fan (a dendroid with a unique branching point) can be expressed as the union of a
family of arcs any two of which intersect solely at the branching point. In 1963, Borsuk defined a
**broom** to be a one-dimensional compact metric continuum covered by a family $\mathcal{L}$ of at
least three arcs meeting pairwise only at a distinguished point $t$ that is an endpoint of each
member, and asked whether every broom is a fan (later posed explicitly as Problem 3.4 of Hoehn et
al.).

This Lean 4 development formalizes Benjamin Vejnar's general construction (`arXiv:2604.12517v1`):
given any continuous surjection $f : C \to T$ from the Cantor set onto a metric continuum $T$ whose
fibers have cardinality at most $2$ and are two-element sets for at most countably many points of
$T$, there exists a one-dimensional metric continuum $X = \mathrm{BroomSpace}(f)$ with a top vertex
$t$ and an uncountable family of arcs $\mathcal{L}$ witnessing that $X$ is a broom while
containing homeomorphic copies of both $T$ and the unit circle $S^1$. Instantiating $T = [0, 1]$
and $f$ as the standard Cantor–Lebesgue map produces a broom containing simple closed curves,
which therefore fails to be hereditarily unicoherent, a dendroid, a fan, or a Carolyn pan
(answering Problem 4.17 of Hoehn et al. in the negative).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

- [`Papers/arxiv_2604_12517.lean`](Papers/arxiv_2604_12517/): Top-level export module re-exporting
  all formalization files under `namespace Papers.arxiv_2604_12517`.
- [`DimensionAndCantor.lean`](Papers/arxiv_2604_12517/DimensionAndCantor.lean): Countable closed sum theorem for covering
  dimension $\le 1$ (Lemma 5 / Engelking Theorem 1.5.3), zero-dimensionality and compactness of
  `cantorSet`, continuity and surjectivity of the Cantor–Lebesgue map `cantorToUnitInterval`,
  fiber cardinality bounds, and uncountability of compact connected Hausdorff spaces.
- [`QuotientY.lean`](Papers/arxiv_2604_12517/QuotientY.lean): The Cantor fan `CantorFan`, the base quotient continuum
  `QuotientY f` ($Y_f$), the closed embedding `tEmbed` of $T$, covering dimension $\le 1$ via
  closed horizontal truncations, and embedded circles from two-point fibers.
- [`QuotientZ.lean`](Papers/arxiv_2604_12517/QuotientZ.lean): The auxiliary quotient continuum `QuotientZ` ($Z$) obtained
  from $Y_0$ by identifying the base arc $B$ with the ray $q_0(I_0)$, exact point identification
  (`zPt_eq_iff`), covering dimension $\le 1$, and subarc decompositions.
- [`SpaceWAndX.lean`](Papers/arxiv_2604_12517/SpaceWAndX.lean): Enumeration of two-point fibers (`fiberA`, `fiberB`, `rF`),
  the countable tree index set `LambdaIdx f` ($\Lambda$), and the compact metrizable null-sequence
  union `CompactW f` ($W = Y_f \sqcup \bigsqcup_{s \in \Lambda} Z_s$ compactified at $t$).
- [`QuotientX.lean`](Papers/arxiv_2604_12517/QuotientX.lean): The quotient space `BroomSpace f hf_cnt` ($X = u(W)$),
  closedness of the gluing relation `setoidX`, closed embeddings `xInY` and `xInZ`, exact pairwise
  slice intersections, metric continuum structure (`isMetricContinuum_broomSpace`), and
  one-dimensionality (`smallInductiveDimension_broomSpace`).
- [`ArcFamily.lean`](Papers/arxiv_2604_12517/ArcFamily.lean): The family of arcs
  $\mathcal{L} = \mathcal{L}_\emptyset \cup \bigcup_{s \in \Lambda} \mathcal{L}_s$, endpoint
  verification (`isArcBetween_of_mem_arcFamily`), full covering (`sUnion_arcFamily_eq_univ`), and
  pairwise $\{x_{\mathrm{top}}\}$ intersections (`inter_eq_singleton_of_mem_arcFamily`).
- [`MainResults.lean`](Papers/arxiv_2604_12517/MainResults.lean): Cardinality $|\mathcal{L}| \ge 3$
  (`three_le_encard_arcFamily`), embeddings of $T$ and `Circle`, Theorem 2 (`mainTheorem`),
  Corollary 3 (`exists_broom_not_fan`), and Theorem 14 (`broomSpace_not_carolynPan`).

## Reusable Continuum-Theory Background

General definitions and theorems in continuum theory—metric continua, hereditary unicoherence,
simple triods, dendroids, fans, Borsuk brooms (including equivalence with and without the endpoint
condition), Carolyn pans, and circle obstructions—are formalized in
[`PaperLib/Topology/Connected/Dendroid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Connected/Dendroid.lean).

## Scope

This formalization covers every definition, construction, lemma, theorem, and corollary in the
compiled LaTeX source of `arXiv:2604.12517v1` (Definition 4, Lemma 5, Section 3 construction and
verifications, Theorem 2, Corollary 3, and Theorem 14). Question 1 is answered in the negative by
Theorem 2 and Corollary 3; the concluding open questions and expository remarks (Remarks 6, 7, 9,
10, 12 and Questions 8, 11, 13) are non-theorem commentary and are not formalized as theorems.
