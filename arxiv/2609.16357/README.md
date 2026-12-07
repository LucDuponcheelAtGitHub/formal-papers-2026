# Independent Domination in Central Graphs (`arXiv:2609.16357v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Abel Cabrera-Martínez, José Luis López-Carmona, Ismael Rios-Villamar,
and Alejandro Serrano-Díaz**, *"Independent domination in central graphs"*, `arXiv:2609.16357v1`
(2026).

## Formalization Notes

All definitions, lemmas, propositions, theorems, and corollaries in Section 2 of
Abel Cabrera-Martínez, José Luis López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz,
*Independent domination in central graphs* (`arXiv:2609.16357v1`), hold as stated and are proved
without modification under standard Lean axioms.

One minor illustrative discrepancy in the introductory figure of Section 1 was identified while
verifying concrete benchmark values:

### 1. Section 1, Figure 1 (lines 85–146) and p. 2, line 158 (`arXiv:2609.16357v1`)

- **Compiled source statement**: Section 1 (line 158) states: *"For each of the graphs given in
  Figure 1, the set of black vertices describes an independent dominating set of minimum
  cardinality."* For the $5$-vertex connected graph $G$ on $\{v_1, v_2, v_3, v_4, v_5\}$ with edge
  set $\{v_1 v_2, v_2 v_3, v_3 v_4, v_2 v_4, v_3 v_5, v_4 v_5\}$ ($n = 5$, $m = 6$, $\delta(G) = 1$,
  $\Delta(G) = 3$, $\omega(G) = 3$), Figure 1 shades $\{v_2, v_5\}$ in $G$ and the four vertices
  $\{v_3, v_4, v_5, v^{1,2}\}$ in $\mathtt{C}(G)$.
- **Note**: On $G$, $\{v_2, v_5\}$ indeed attains the minimum cardinality
  $i(G) = 2$. On $\mathtt{C}(G)$, the four shaded vertices $\{v_3, v_4, v_5, v^{1,2}\}$
  (corresponding to the maximum $3$-clique $X = \{v_3, v_4, v_5\}$ with
  $|E(G - X)| = |\{v_1 v_2\}| = 1$ and $\delta(P_G(X)) = 0$) form an independent dominating set of
  cardinality $4$, which is inclusion-maximal independent in $\mathtt{C}(G)$ but not of minimum
  cardinality. Choosing instead the $2$-clique $S = \{v_2, v_3\}$ leaves only the single edge
  $E(G - S) = \{v_4 v_5\}$ ($v_1$ is isolated in $G - S$) with $P_G(S) = \emptyset$
  ($N_G(v_1) = \{v_2\}$, $N_G(v_4) = \{v_2, v_3, v_5\}$, $N_G(v_5) = \{v_3, v_4\}$), yielding the
  $3$-element independent dominating set $\{v_2, v_3, v^{4,5}\}$ of $\mathtt{C}(G)$. Consequently,
  $i(\mathtt{C}(G)) = 2 + 1 + 0 = 3 < 4$ (attaining the lower bound
  $m - \frac{\omega(G)(2\Delta(G) - \omega(G) - 1)}{2} = 6 - 3 = 3$ of Theorem 2.6 via the
  symmetry $f_{\Delta(G)}(\Delta(G) - 1) = f_{\Delta(G)}(\Delta(G))$ of Lemma 2.5).
- **Lean counterexample and exact evaluation (`Papers/arxiv_2609_16357/DegreeBounds.lean`)**:
  - `Papers.arxiv_2609_16357.figureOneGraph`: the $5$-vertex connected graph $G$ of Figure 1 on
    `Fin 5` (`0, 1, 2, 3, 4` corresponding to $v_1, v_2, v_3, v_4, v_5$), verified to satisfy
    `figureOneGraph.Connected` (`Papers.arxiv_2609_16357.connected_figureOneGraph`),
    `figureOneGraph.edgeSet.ncard = 6` (`Papers.arxiv_2609_16357.ncard_edgeSet_figureOneGraph`),
    and `figureOneGraph.indepDominationNumber = 2`
    (`Papers.arxiv_2609_16357.indepDominationNumber_figureOneGraph`).
  - `Papers.arxiv_2609_16357.isIndepDominatingSet_centralGraph_figureOneGraph_four`: confirms that
    Figure 1's shaded set $\{v_3, v_4, v_5, v^{1,2}\}$ is an independent dominating set of
    `centralGraph figureOneGraph` of cardinality $4$.
  - `Papers.arxiv_2609_16357.isIndepDominatingSet_centralGraph_figureOneGraph_three`: exhibits the
    smaller independent dominating set $\{v_2, v_3, v^{4,5}\}$ of cardinality $3$.
  - `Papers.arxiv_2609_16357.indepDominationNumber_centralGraph_figureOneGraph`: proves
    `(centralGraph figureOneGraph).indepDominationNumber = 3`.

## Source & Attribution

- **Title**: *Independent domination in central graphs*
- **Authors**: Abel Cabrera-Martínez (Universidad de Córdoba), José Luis López-Carmona
  (Universidad de Córdoba), Ismael Rios-Villamar (Universidad Autónoma de Guerrero), and
  Alejandro Serrano-Díaz (Universidad de Córdoba)
- **Copyright**: Copyright © 2026 Abel Cabrera-Martínez, José Luis López-Carmona, Ismael
  Rios-Villamar, and Alejandro Serrano-Díaz (retained under the source license)
- **Source**: <https://arxiv.org/abs/2609.16357v1> (formalized version: `arXiv:2609.16357v1`,
  2026-09-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties or conditions of any kind, per Section 5 of `CC BY 4.0`
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2609.16357/`,
  `Papers/arxiv-2609.16357.lean`, and the accompanying `README.md` files are an
  AI-generated formalization adapted from `arXiv:2609.16357v1`, translating the mathematical
  definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, lemma, proposition, theorem, and corollary of `arXiv:2609.16357v1` is formalized
in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero custom axioms or external `megatheorem`s, and zero unproved conjecture hypotheses.

Graphs are represented on `Mathlib`'s canonical `SimpleGraph V` type:
- Independent dominating sets $\mathcal{ID}(G)$, the independent domination number $i(G)$
  (`SimpleGraph.indepDominationNumber`), equivalence with inclusion-maximal independent sets, and
  Berge's maximum-degree bound $\lceil |V| / (1 + \Delta(G)) \rceil \le i(G)$ are developed as
  reusable graph-domination theory in `PaperLib.Combinatorics.Domination.Independent`.
- Given $G : \mathrm{SimpleGraph}\ V$, the **central graph** $\mathtt{C}(G)$ is constructed directly
  as `centralGraph G : SimpleGraph (V ⊕ G.edgeSet)`, subdividing each edge $e \in E(G)$ once via
  `Sum.inr e` and joining non-adjacent original vertices `Sum.inl u`, `Sum.inl v` via `Gᶜ.Adj u v`.
- Formulas whose intermediate differences can take negative values (such as
  $r(n - r) - n + 3$ at $r = 1$ in Corollary 2.3(ii), $2\delta(G) - \omega(G) - 1$ in Theorem 2.6,
  and $\alpha(G)^2 - \alpha(G)(2n - 3)$ in Theorem 2.12) are stated over $\mathbb{Z}$ or
  $\mathbb{R}$ (with verified $\mathbb{N}$ forms where non-negative) so that truncated natural
  subtraction never alters any algebraic expression.

## Module Overview & Section Mapping

| Module | Source Coverage (`IndDomCentral_Article_.tex`) | Key Contents |
|:--- |:--- |:--- |
| `PaperLib.Combinatorics.Domination.Independent` | Section 1 & Berge bound (Berge, 1973) | `IsIndepDominatingSet`, `indepDominatingFinsets`, `indepDominationNumber`, maximal-independent-set characterization, $\max_{I \in \mathcal{ID}(G)} \lvert I \rvert = \alpha(G)$, disjoint-sum additivity, and $\lceil \lvert V \rvert / (1 + \Delta(G)) \rceil \le i(G)$ |
| `Papers/arxiv_2609_16357/Defs.lean` | Sections 1–1.1, Lemma 2.5, Proposition 2.11 | `centralGraph`, degrees, $\Delta(\mathtt{C}(G)) = n - 1$, $\lvert E(\mathtt{C}(G)) \rvert = m + \binom{n}{2}$, $\omega(\mathtt{C}(G)) = \alpha(G)$ for $G \ne K_n$, `privateNeighborSet` ($P_G(X)$), `privateNeighborIndicator` ($\delta(P_G(X))$), clique deletion edge-counting, quadratic helper `cliqueEdgeQuad`, and `IsDoubleStar` (trees of diameter $3$) |
| `Papers/arxiv_2609_16357/CliqueFormula.lean` | Section 2, Theorem 2.1 | Upper bound from $V_E(G)$, clique upper bounds, attainment on a nonempty clique $D'$ with $\delta(P_G(D')) = 0$, and closed formula $i(\mathtt{C}(G)) = \min_{X \in \mathcal{C}l(G)} (\lvert X \rvert + \lvert E(G - X) \rvert + \delta(P_G(X)))$ |
| `Papers/arxiv_2609_16357/TriangleFree.lean` | Section 2, Theorem 2.2, Corollary 2.3, Theorem 2.4(i)–(iii) | Exact triangle-free formula $m + 3 - \max_{uv \in E(G)} (\deg(u) + \deg(v))$; values for stars, $P_n$, $C_n$, and $K_{r, n - r}$; order-size bounds $1 + \lceil m / n \rceil \le i(\mathtt{C}(G)) \le m$; and characterizations of $i(\mathtt{C}(G)) = 2$ and $i(\mathtt{C}(G)) = m$ |
| `Papers/arxiv_2609_16357/DegreeBounds.lean` | Section 2, Theorem 2.6, Corollary 2.7, Theorem 2.12, and Section 1, Figure 1 | Two-sided clique/degree bounds on $i(\mathtt{C}(G))$, $k$-regular closed formula, exact formula for $i(\mathtt{C}^2(G))$ on all connected graphs of order $n \ge 3$, and concrete verifications on `figureOneGraph` |
| `Papers/arxiv_2609_16357/ConeGraph.lean` | Section 2, Lemma 2.8, Theorem 2.9, Proposition 2.10 | Apex-clique attainment on $K_1 + G$ (`coneGraph G`), cone recurrence $i(\mathtt{C}(K_1 + G)) = i(\mathtt{C}(G)) + 1$, and $i(\mathtt{C}(K_n)) = i(\mathtt{C}(W_n)) = n - 1$ for $n \ge 4$ |
| `Papers/arxiv_2609_16357.lean` | Full paper (`arXiv:2609.16357v1`) | Top-level paper umbrella re-exporting all modules |

## Headline Declarations

| Paper Result | Lean Declaration (`namespace Papers.arxiv_2609_16357`) |
|:--- |:--- |
| Theorem 2.1 | `indepDominationNumber_centralGraph` |
| Theorem 2.2 | `indepDominationNumber_centralGraph_of_cliqueFree_three` |
| Corollary 2.3(i) | `indepDominationNumber_centralGraph_cycleGraph_eq_pathGraph_add_one` |
| Corollary 2.3(ii) | `indepDominationNumber_centralGraph_completeBipartiteGraph_int`, `indepDominationNumber_centralGraph_completeBipartiteGraph` |
| Theorem 2.4(i) | `indepDominationNumber_centralGraph_order_size_bounds` |
| Theorem 2.4(ii) | `indepDominationNumber_centralGraph_eq_two_iff` |
| Theorem 2.4(iii) | `indepDominationNumber_centralGraph_eq_ncard_edgeSet_iff` |
| Lemma 2.5 | `cliqueEdgeQuad_self_eq_sub_one`, `strictAntiOn_cliqueEdgeQuad` |
| Theorem 2.6 | `indepDominationNumber_centralGraph_bounds` |
| Corollary 2.7 ($k$-regular) | `indepDominationNumber_centralGraph_of_isRegularOfDegree` |
| Lemma 2.8 | `exists_isClique_coneGraph_not_subset_some_indepDominationNumber_centralGraph` |
| Theorem 2.9 | `indepDominationNumber_centralGraph_coneGraph` |
| Proposition 2.10 ($K_n$ and $W_n$) | `indepDominationNumber_centralGraph_top_and_wheelGraph` |
| Proposition 2.11 | `cliqueNum_centralGraph` |
| Theorem 2.12 ($\mathtt{C}^2(G)$) | `indepDominationNumber_centralGraph_centralGraph` |

*Convention note on $W_n$*: In `PaperLib`, `SimpleGraph.wheelGraph m` has vertex type
`Option (Fin m)` (hub `none` plus rim `cycleGraph m`, of order $m + 1$), so the paper's wheel graph
$W_n \cong K_1 + C_{n - 1}$ of order $n \ge 4$ corresponds to `wheelGraph (n - 1)`. Both
`indepDominationNumber_centralGraph_wheelGraph` (`(wheelGraph m).centralGraph.indepDominationNumber = m`
for `3 ≤ m`) and `indepDominationNumber_centralGraph_top_and_wheelGraph` (for `4 ≤ n`, on
`wheelGraph (n - 1)`) are provided.
