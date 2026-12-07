# Formalization of `arXiv:2607.10125v1` — *Finite Three-Colourable $(0,2)$-Graphs Are Bipartite*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Christopher Williamson's proof that every finite
three-colourable $(0,2)$-graph is bipartite, and consequently no finite $(0,2)$-graph has chromatic
number equal to three (`arXiv:2607.10125v1`), depending only on standard Lean axioms.

## Formalization Notes

- **Generalization of Lemma 6 (`lem:least-squares`)**: In `arXiv:2607.10125v1`, Lemma 6 assumes
  that the finite $(0,2)$-graph $G$ is triangle-free (`CliqueFree 3`). In the formalization,
  `isCycle_four_iff` and `isCycle_neighborDiffEquiv` hold for arbitrary $(0,2)$-graphs without
  triangle-freeness, so `Papers.arxiv_2607_10125.eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero` and
  `Papers.arxiv_2607_10125.exists_edgeGrad_eq_of_isSquareClosed` are stated and proved at their
  natural generality for all finite $(0,2)$-graphs without an unused `CliqueFree 3` hypothesis.
- **Namespace**: All paper-specific definitions, lemmas, theorems, and witnesses are placed in
  `namespace Papers.arxiv_2607_10125`.

## Source & Attribution

- **Title**: *Finite Three-Colourable $(0,2)$-Graphs Are Bipartite*
- **Author**: Christopher Williamson
- **Source**: https://arxiv.org/abs/2607.10125v1 (`arXiv:2607.10125v1`, `math.CO`, 2026-07-11;
  compiled source `final02__1_.tex`)
- **Public-Domain Dedication / Source Paper License**: Dedicated to the public domain by the author
  under the Creative Commons CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/; legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or
  conditions of any kind, express or implied, as set out in Section 4(b) of the CC0 1.0 Universal
  legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in
  `Papers/arxiv-2607.10125/`, the umbrella file `Papers/arxiv-2607.10125.lean`, and the companion
  documentation (`README.md`) are an AI-generated formalization adapted from the
  source preprint `arXiv:2607.10125v1`. No endorsement by or affiliation with the original author is
  implied.

## Mathematical Scope

- **Scope**: Every definition, lemma, corollary, equation, and theorem in Sections 1–5 of
  `arXiv:2607.10125v1` is formalized unconditionally over Mathlib's `SimpleGraph V`,
  `SimpleGraph.Coloring`, `SimpleGraph.Colorable`, `SimpleGraph.IsBipartite`,
  `SimpleGraph.chromaticNumber`, `SimpleGraph.Walk`, and `SimpleGraph.Dart`, together with
  König's odd-cycle theorem (`SimpleGraph.isBipartite_iff_not_exists_odd_isCycle`) from
  `PaperLib.Combinatorics.SimpleGraph.OddGirth`. Zero sections, lemmas, or proof steps are
  omitted.

## Mathematical Overview

A simple undirected graph $G$ is a *$(0,2)$-graph* (`Papers.arxiv_2607_10125.IsZeroTwoGraph`) if
every two distinct vertices share either $0$ or $2$ common neighbours. Answering Payan's finite
$(0,2)$-graph question (1992), Williamson proves:

1. **Triangle-free & rectagraph reduction (Section 2)**: Given a proper $\mathbb{Z}/3\mathbb{Z}$
   vertex colouring $c$, orienting each edge $uv$ as $u \to v$ when $c(v) = c(u) + 1 \pmod 3$
   (`Papers.arxiv_2607_10125.cyclicAdj`) forces the incoming degree $p(v)$
   (`Papers.arxiv_2607_10125.cyclicInDegree`) to satisfy $p(v) \ge p(u) + 1$ along every directed
   edge (`Papers.arxiv_2607_10125.cyclicInDegree_add_one_le`). Hence no directed $3$-cycle can
   exist, so every finite $3$-colourable $(0,2)$-graph is triangle-free
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.cliqueFree_three`), and every length-$2$ path lies in
   a unique $4$-cycle
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.existsUnique_four_cycle_of_isPath_length_two`,
   `Papers.arxiv_2607_10125.IsZeroTwoGraph.existsUnique_induced_four_cycle`).
2. **Least-squares exactness of square-closed edge-labels (Section 3)**: On a finite $(0,2)$-graph,
   minimizing the Euclidean squared norm $\|\alpha + \mathrm{d}f\|^2$ over vertex potentials
   $f : V \to \mathbb{R}$ (`Papers.arxiv_2607_10125.exists_isMin_normSq_add_edgeGrad`) yields a
   divergence-free representative $\omega = \alpha + \mathrm{d}f_0$
   (`Papers.arxiv_2607_10125.edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad`). If $\alpha$ has
   sum zero around every $4$-cycle (`Papers.arxiv_2607_10125.EdgeLabel.IsSquareClosed`), summing
   the square-closed identity over the neighbour-complement bijection
   $N(u) \setminus \{v\} \simeq N(v) \setminus \{u\}$
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.neighborDiffEquiv`) at an oriented edge of maximum
   weight $W > 0$ produces the contradiction $(d + 1) W \le (d - 1) W$, forcing $\omega = 0$
   (`Papers.arxiv_2607_10125.eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero`) and
   $\alpha = \mathrm{d}(-f_0)$ (`Papers.arxiv_2607_10125.exists_edgeGrad_eq_of_isSquareClosed`).
   Because `isCycle_four_iff` and `isCycle_neighborDiffEquiv` hold on all $(0,2)$-graphs without
   requiring triangle-freeness, Lemma 6 is formalized at its natural generality for arbitrary
   finite $(0,2)$-graphs.
3. **Colouring edge-label $\eta$ and completion of the proof (Sections 4–5)**: For a proper
   colouring $c : V \to \mathbb{Z}/3\mathbb{Z}$, the skew-symmetric edge-label $\eta(x, y) \in \{\pm 1\}$
   (`Papers.arxiv_2607_10125.coloringEdgeLabel`) satisfies $\eta(x, y) \equiv c(y) - c(x) \pmod 3$
   (`Papers.arxiv_2607_10125.cast_coloringEdgeSign_zmod_three`). Around any $4$-cycle its sum lies
   in $\{-4, -2, 0, 2, 4\}$ and is divisible by $3$, hence vanishes
   (`Papers.arxiv_2607_10125.isSquareClosed_coloringEdgeLabel`). Writing $\eta = \mathrm{d}F$
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.exists_edgeGrad_eq_coloringEdgeLabel`), the sum of
   $\eta$ around any cycle telescopes to $0$, ruling out cycles of odd length
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.not_odd_length_isCycle_of_colorable_three`). Combined
   with the odd-cycle characterization of bipartiteness
   (`SimpleGraph.isBipartite_iff_not_exists_odd_isCycle` from
   `PaperLib.Combinatorics.SimpleGraph.OddGirth`), this proves that $G$ is bipartite
   (`Papers.arxiv_2607_10125.IsZeroTwoGraph.isBipartite_of_colorable_three`) and that
   $\chi(G) \neq 3$ (`Papers.arxiv_2607_10125.IsZeroTwoGraph.chromaticNumber_ne_three`).

## Section-to-Module Mapping

| Module | Sections Covered | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_10125/Defs.lean` | Sections 1–2 & §3 bijection | `IsZeroTwoGraph` (`Set.encard`, `Set.ncard`, and `neighborFinset` characterizations; isomorphism invariance and Cartesian product closure), `ZMod 3`-colourings, cyclic orientation `cyclicAdj` and `cyclicInDegree`, Lemma 3 (`cyclicInDegree_add_one_le`), Corollary 4 (`cliqueFree_three`), Lemma 5 (`existsUnique_four_cycle_of_isPath_length_two`, `existsUnique_induced_four_cycle`), and neighbour-complement equivalence `neighborDiffEquiv` with degree equality `degree_eq_of_adj`. |
| `Papers/arxiv_2607_10125/LeastSquares.lean` | Section 3 | Skew-symmetric `EdgeLabel`, squared norm `normSq` and Euclidean norm `edgeNorm`, discrete `edgeGrad` and `edgeDiv`, `walkSum` and `IsSquareClosed`, compact affine norm-minimizer existence, discrete integration by parts `sum_dart_mul_edgeGrad`, divergence-free stationarity, vanishing of harmonic square-closed labels, Lemma 6 (`exists_edgeGrad_eq_of_isSquareClosed`), and sharpness witnesses on $K_2 \square K_2$ (`boxSquareCirculation_sharpness`) and $K_3$. |
| `Papers/arxiv_2607_10125/MainTheorem.lean` | Sections 1, 4 & 5 | Integer sign `coloringEdgeSign` and real label `coloringEdgeLabel`, mod-$3$ walk telescoping, Lemma 7 (`isSquareClosed_coloringEdgeLabel`), Equation (3) (`exists_edgeGrad_eq_coloringEdgeLabel`), Theorem 2 (`isBipartite_of_colorable_three`, via `SimpleGraph.isBipartite_iff_not_exists_odd_isCycle` from `PaperLib.Combinatorics.SimpleGraph.OddGirth`), Corollary 8 (`chromaticNumber_ne_three`, `not_exists_isZeroTwoGraph_chromaticNumber_eq_three`), and witnesses on $Q_3$, $K_4$ (`isZeroTwoGraph_top_fin_four_sharpness`), and $C_5$ (`not_isZeroTwoGraph_cycleGraph_five_sharpness`). |
| `Papers/arxiv_2607_10125.lean` | Umbrella | Re-exports `Defs`, `LeastSquares`, and `MainTheorem`. |

## Source Correspondence Table

| Source Item (`final02__1_.tex`) | Lean Declaration(s) (in `Papers.arxiv_2607_10125`) | Module |
|:--- |:--- |:--- |
| Definition 1 (`lines 47–52`): $(0,2)$-graph | `IsZeroTwoGraph`, `isZeroTwoGraph_iff_ncard`, `isZeroTwoGraph_iff_card_neighborFinset` | `Defs.lean` |
| Theorem 2 (`thm:main`, `lines 58–60, 333`) | `IsZeroTwoGraph.isBipartite_of_colorable_three`, `IsZeroTwoGraph.chromaticNumber_ne_three` | `MainTheorem.lean` |
| $\mathbb{Z}/3\mathbb{Z}$-colourings & cyclic orientation (`lines 62–74`) | `colorable_three_iff_nonempty_coloring_zmod_three`, `cyclicAdj`, `cyclicInDegree` | `Defs.lean` |
| Lemma 3 (`lem:p-increases`, `lines 76–89`) | `cyclicInDegree_add_one_le` | `Defs.lean` |
| Corollary 4 (`cor:triangle-free`, `lines 91–97`) | `IsZeroTwoGraph.cliqueFree_three` | `Defs.lean` |
| Lemma 5 (`lem:rectagraph-property`, `lines 101–113`) | `IsZeroTwoGraph.existsUnique_four_cycle_of_adj_of_adj`, `IsZeroTwoGraph.existsUnique_four_cycle_of_isPath_length_two`, `IsZeroTwoGraph.existsUnique_induced_four_cycle` | `Defs.lean` |
| Real edge-labels, norm, gradient & divergence (`lines 117–134`) | `EdgeLabel`, `EdgeLabel.normSq`, `EdgeLabel.edgeNorm`, `edgeGrad`, `edgeDiv` | `LeastSquares.lean` |
| Lemma 6 (`lem:least-squares`, `lines 136–275`) | `exists_isMin_normSq_add_edgeGrad`, `edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad`, `IsZeroTwoGraph.neighborDiffEquiv`, `eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero`, `exists_edgeGrad_eq_of_isSquareClosed` | `Defs.lean`, `LeastSquares.lean` |
| Colouring label $\eta$ (`lines 281–290`) | `coloringEdgeSign`, `coloringEdgeLabel` | `MainTheorem.lean` |
| Lemma 7 (`lem:eta-square-closed`, `lines 291–315`) | `coloringEdgeLabel_walkSum_eq_zero_of_length_four`, `isSquareClosed_coloringEdgeLabel` | `MainTheorem.lean` |
| Equation (3) (`eq:eta-gradient`, `lines 317–320`) | `IsZeroTwoGraph.exists_edgeGrad_eq_coloringEdgeLabel` | `MainTheorem.lean` |
| Odd-cycle exclusion & bipartiteness (`lines 324–333`) | `IsZeroTwoGraph.even_length_walk_of_colorable_three`, `IsZeroTwoGraph.not_odd_length_isCycle_of_colorable_three`, `IsZeroTwoGraph.isBipartite_of_colorable_three` (via `SimpleGraph.isBipartite_iff_not_exists_odd_isCycle` in `PaperLib.Combinatorics.SimpleGraph.OddGirth`) | `MainTheorem.lean` |
| Corollary 8 (`lines 335–341`): no $\chi(G) = 3$ | `IsZeroTwoGraph.chromaticNumber_ne_three`, `not_exists_isZeroTwoGraph_chromaticNumber_eq_three`, `IsZeroTwoGraph.chromaticNumber_le_two_or_four_le` | `MainTheorem.lean` |
