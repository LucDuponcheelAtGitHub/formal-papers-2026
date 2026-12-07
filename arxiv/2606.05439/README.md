# In How Many Ways can a Rectangle be Rectangled?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *In How Many Ways can a Rectangle be Rectangled?* (`arXiv:2606.05439`) by
Pablo Blanco, Robert Dougherty-Bliss, Natalya Ter-Saakov, and Doron Zeilberger.

## Formalization Notes

Source formalized: Pablo Blanco, Robert Dougherty-Bliss, Natalya Ter-Saakov, and Doron Zeilberger,
*In How Many Ways can a Rectangle be Rectangled?*, `arXiv:2606.05439`
(`recto3.tex`).

Two minor index-shift discrepancies in the prose description of the cross-section automaton are
noted below, together with Lean counterexamples on the `3 × 3` rectangular grid (`m = 3, n = 3`)
and the corresponding amended statements proved in `Papers.arxiv_2606_05439`.

### 1. Cross-Section Second-Coordinate Shift (`recto3.tex`, lines 290–291)

- **Source location**: `recto3.tex`, lines 290–291
  (`arXiv:2606.05439`, section *Getting Generating Functions by Guessing the Grammar*).
- **Source statement**: For $1 \le j \le n$, the $j$-th letter of the cross-section word of an
  $m \times n$ tiling is described as being obtained by intersecting the tiling with the
  cross-section $[0, m] \times [j - 1, j)$ and *"subtracting $j$ from the second coordinates,
  making it a subset of $S(m)$ defined above"*, where
  $S(m) = \{\{[i, 0], [i + 1, 0]\} \mid 0 \le i \le m - 1\} \cup
  \{\{[i, 0], [i, 1]\} \mid 0 \le i \le m\}$.
- **Note**: Because the $j$-th strip $[0, m] \times [j - 1, j)$ starts at second coordinate
  $j - 1$, translating its participating vertical edges $\{[i, j - 1], [i + 1, j - 1]\}$ and
  horizontal edges $\{[i, j - 1], [i, j]\}$ onto $[0, m] \times [0, 1]$ requires subtracting
  $j - 1$ rather than $j$ from the second coordinates. Subtracting $j$ at $j = 1$ sends the
  mandatory top border edge $\{[0, 0], [0, 1]\}$ of every $m \times n$ tiling ($m, n \ge 1$) to
  $\{[0, -1], [0, 0]\} \notin S(m)$.
- **Counterexample in Lean**:
  `Papers.arxiv_2606_05439.crossSection_shift_by_j_notMem_crossSectionEdges`
  (`Papers/arxiv_2606_05439/GrammarBijection.lean`) verifies that `gridTilings 3 3` is nonempty and
  that for every tiling `P ∈ gridTilings 3 3`, shifting the `j = 1` strip edge `horizEdge 0 0` by
  `-(1 : ℤ)` in the second coordinate leaves `crossSectionEdges 3`.
- **Formalized statement**:
  `Papers.arxiv_2606_05439.image_shiftEdgeSecond_tilingCrossSection_oneBased` (and the 0-indexed
  `Papers.arxiv_2606_05439.image_shiftEdgeSecond_tilingCrossSection` in
  `Papers/arxiv_2606_05439/GrammarBijection.lean`) proves that subtracting $j - 1$ from the second
  coordinates maps the $j$-th cross-section of every `P ∈ gridTilings m n` onto
  `(tilingWord m n P ⟨j - 1, _⟩).toEdgeSet ⊆ crossSectionEdges m`.

### 2. Walk Length in the `(N + 2)`-Vertex Automaton Digraph (`recto3.tex`, lines 309–320 and 545–550)

- **Source location**: `recto3.tex`, lines 309–320
  (section *Getting Generating Functions by Guessing the Grammar*) and lines 545–550 (section
  *Weighted Counting*), `arXiv:2606.05439`.
- **Source statement**: After forming the directed graph on $N + 2$ vertices consisting of `START`
  (vertex $1$), the $N$ alphabet letters, and `END` (vertex $N + 2$), with directed edges from
  `START` to each starting letter, from $L_1$ to $L_2$ whenever $L_2$ can follow $L_1$, and from
  every letter to `END`, lines 313–314 state: *"Now the set of tilings of the $m \times n$ grid
  graph is in bijection with walks of length $n$ in the directed graph"*, paired with the resolvent
  formula $\sum_{n = 0}^{\infty} w(n) x^n = ((I - x A)^{-1})_{1, N + 2}$ on lines 319 and 548.
- **Note**: The resolvent identity $\sum_{k = 0}^{\infty} w(k) x^k = ((I - x A)^{-1})_{1, N + 2}$
  itself holds for every directed graph and arc-weighted matrix $A$. However, in the
  $(N + 2)$-vertex graph adjoining both `START` and `END` as separate vertices, a legal $n$-letter
  word $L_1 \cdots L_n$ ($n \ge 1$) corresponds to the directed path
  $\mathrm{START} \to L_1 \to \cdots \to L_n \to \mathrm{END}$, which traverses $n + 2$ vertices
  and therefore $n + 1$ directed edges (walk length $n + 1$, whereas walks of length $0$ and $1$
  from `START` to `END` do not exist). On the $3 \times 3$ grid ($m = 3, n = 3$), there are
  $a(3, 3) = 322$ rectangular tilings, while the number of walks of length $3$ from `START` to
  `END` is $w(3) = a(3, 2) = 34$ (and $w(4) = 322$). Consequently, the $(1, N + 2)$ entry of
  $(I - x A)^{-1}$ equals $\sum_{n = 1}^{\infty} a(m, n) x^{n + 1} = x (F_m(x) - 1)$, and
  analogously $x (F^{(\bullet)}_m(x, \dots) - 1)$ in the monomial-weighted setting.
- **Counterexample in Lean**:
  `Papers.arxiv_2606_05439.card_finsetWalkLength_three_grammarDigraph_three`,
  `Papers.arxiv_2606_05439.walkLength_three_ne_tilingCount_three_three`, and
  `Papers.arxiv_2606_05439.not_nonempty_gridTilings_equiv_walkLength_three`
  (`Papers/arxiv_2606_05439/WeightedWalks.lean`) prove on `m = 3, n = 3` that `grammarDigraph 3`
  has `34` walks of length `3` from `start` to `finish` versus `tilingCount 3 3 = 322` rectangular
  tilings, so no bijection of length `3` exists.
- **Amended statements**:
  `Papers.arxiv_2606_05439.gridTilingsEquivWalks`,
  `Papers.arxiv_2606_05439.tilingCount_eq_card_walk_succ`,
  `Papers.arxiv_2606_05439.grammarDigraph_resolvent_eq_X_mul_sub_one`,
  `Papers.arxiv_2606_05439.tileWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.edgeWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.biEdgeWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.tileWeightMatrix_resolvent`,
  `Papers.arxiv_2606_05439.edgeWeightMatrix_resolvent`, and
  `Papers.arxiv_2606_05439.biEdgeWeightMatrix_resolvent`
  (`Papers/arxiv_2606_05439/WeightedWalks.lean`) establish the exact bijection with walks of length
  $n + 1$ for all $m \ge 1, n \ge 1$ and the corresponding unweighted and monomial-weighted
  resolvent generating function identities.

## Source & Attribution

- **Title**: *In How Many Ways can a Rectangle be Rectangled?*
- **Author(s)**: Pablo Blanco, Robert Dougherty-Bliss, Natalya Ter-Saakov, Doron Zeilberger
- **Copyright**: Copyright © 2026 Pablo Blanco, Robert Dougherty-Bliss, Natalya Ter-Saakov, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05439 (`arXiv:2606.05439v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical definition, recurrence, bijection, transfer-matrix theorem, rational generating
function, worked grammar diagram, and monomial-weighted walk generating function in the compiled TeX
source (`recto3.tex`) is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture
assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_2606_05439` and
are exported through `Papers/arxiv_2606_05439.lean`.

Companion Maple scripts (`RectTile.txt`, `Recto.txt`) and precomputed external output files
(`oRectTile1sv.txt`, `oRectTile3.txt`–`oRectTile6.txt`) cited only as external web links in
`recto3.tex` are outside the compiled manuscript; all explicit generating functions ($F_1(x)$
through $F_5(x)$), numerical counts ($3 \times n$ for $1 \le n \le 11$ and $a(6, 6) =
535236230270$), and general rationality/weighted-walk theorems appearing in `recto3.tex` are
proved in full. Two minor index-offset discrepancies in the automaton description are recorded in
`## Formalization Notes` along with counterexamples on the `3 × 3` grid and amended theorems.

## Section-to-Module Mapping

| Manuscript section (`recto3.tex`) | Lean module(s) | Key formalized results |
|:--- |:--- |:--- |
| **Abstract & Preface** (lines 61–96) | `Configurations.lean` | Exact rectangular tilings `gridTilings m n` (`Finpartition (rectBoard m n)`), counts `tilingCount m n` ($a(m, n)$), $1 \times n$ closed form $2^{n - 1}$ (`tilingCount_one_left`), transpose symmetry $a(m, n) = a(n, m)$ (`tilingCount_comm`), and sharp extremal bounds $1 \le \mathrm{numTiles} \le mn$ and $2m + 2n \le \mathrm{numGridEdges} \le 2mn + m + n$ attained by `singleRectTiling` and `unitSquareTiling`. |
| **First Step: Crank out a few values** (lines 98–142) | `Configurations.lean`, `GeneratingFunctions.lean` | Left-justified row configurations `Config m`, board `configBoard`, `children` via removal of rectangular tiles containing the rightmost-topmost surviving cell, base case $F([0, \dots, 0]) = 1$ (`configTilingCount_zero`), dynamic programming recurrence $F(L) = \sum_{L' \in \mathrm{Children}(L)} F(L')$ (`configTilingCount_eq_sum_children`), $a(m, n) = F([n, \dots, n])$ (`tilingCount_eq_configTilingCount`), and exact evaluation $F([6, 6, 6, 6, 6, 6]) = a(6, 6) = 535236230270$ (`configTilingCount_six_six`, `tilingCount_six_six`). |
| **Second Step: Go to the OEIS!** & **Guessing the Answer** (lines 143–263) | `SmithVerrill.lean`, `GeneratingFunctions.lean` | Recursive $2^{m - 1} \times 2^{m - 1}$ matrices $M_m, B_m$ (`svMatrixM`, `svMatrixB`), proof of Smith–Verrill's theorem $a(m, n) = \mathbf{1} M_m^{n - 1} \mathbf{1}^T$ (`smith_verrill_tilingCount`), exact $m = 3$ sequence for $1 \le n \le 11$ (`tilingCount_three_seq`), matrix-resolvent corollary $F_m(x) = 1 + x \mathbf{1} (I - x M_m)^{-1} \mathbf{1}^T$ (`tilingSeries_eq_one_add_resolvent`), universal rationality $F_m(x) = N_m(x) / \det(I - x M_m)$ and C-finite recurrence of order $\le 2^{m - 1}$ for every $m \ge 1$ (`tilingSeries_eq_svNum_div_svDen`, `tilingCount_cfinite_recurrence`), and explicit reduced rational functions and recurrences for $1 \le m \le 5$ (`tilingSeries_one_eq`..`tilingSeries_five_eq`). |
| **Guessing the Grammar** & **The Deductive Approach to Deriving the Grammar**, incl. Figure 1 (lines 265–513) | `Configurations.lean`, `Automaton.lean`, `GrammarBijection.lean`, `WeightedWalks.lean` | Grid vertices $(m + 1)(n + 1)$ (`card_gridVertices`) and edges $m(n + 1) + n(m + 1)$ (`card_allGridEdges`), unique determination of tilings by participating grid-edges (`tilingEdges_eq_iff`), cross-section set $S(m)$ of size $2m + 1$ (`card_crossSectionEdges`), starting letters of size $2^{m - 1}$ (`card_startingLetters`), deductive `followers` rule and Figure 1 verification (`followers_fig1StartLetter`, `card_followers_fig1StartLetter`), one-step stabilization of `alefBet m` of size $2 \cdot 3^{m - 1}$ (`biUnion_followers_alefBet_eq`, `card_alefBet`), bijection `gridTilingsEquivGrammarWords`, empirical sufficiency of `corpus m 3` (`corpus_three_startingLetters`, `corpus_three_alefBet`, `corpus_three_followers`), and the $(N + 2)$-vertex digraph `grammarDigraph m` with walk bijection `gridTilingsEquivWalks`. |
| **Weighted Counting** (lines 515–553) | `GrammarBijection.lean`, `WeightedWalks.lean` | Weighted counting polynomials $a_T(m, n; t)$ (`tilePoly`), $a_E(m, n; w)$ (`edgePoly`), and $a_{EE}(m, n; w_1, w_2)$ (`biEdgePoly`), formal generating series $F^{(T)}_m, F^{(E)}_m, F^{(EE)}_m$ (`tileGenSeries`, `edgeGenSeries`, `biEdgeGenSeries`), monomial adjacency matrices `tileWeightMatrix`, `edgeWeightMatrix`, `biEdgeWeightMatrix`, and their matrix-power and resolvent generating function theorems (`tileWeightMatrix_resolvent`, `edgeWeightMatrix_resolvent`, `biEdgeWeightMatrix_resolvent`). |
