# Metric Bases of Barycentric and Matching Subdivisions of Zero-Divisor Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 (`v4.36.0`) formalization of **arXiv:2609.09896v1** (source file
`zero_divisor_subdivision_metric_dimension_v3.tex`), *Metric Bases of Barycentric and Matching
Subdivisions of Zero-Divisor Graphs* by Vidya S, Prasanna Poojary, Bilal Ahmad Rather, and
Vadiraja Bhatta G R.

## Formalization Notes

All line and label references below are to the compiled source file
`zero_divisor_subdivision_metric_dimension_v3.tex`
(`arXiv:2609.09896v1`). Commented bibliography material (`\bibitem{edge mixed}`) is excluded.

**Index convention.** The paper indexes $S_q = \{q_1, \dots, q_{p-1}\}$,
$S_p = \{p_1, \dots, p_{q-1}\}$, and edge partitions $M_1, \dots, M_{p-1}$ from $1$, whereas the
Lean formalization uses $0$-based `Fin (p - 1)` and `Fin (q - 1)` indices
($i_{\mathrm{paper}} = i_{\mathrm{Lean}} + 1$, $j_{\mathrm{paper}} = j_{\mathrm{Lean}} + 1$).

### 1. Good-Row Distinguishing Bound in Section 3 (`lemma-3.4` and `coro-3.2`, L440–459)

- **Compiled source claims (`arXiv:2609.09896v1`, L440–459)**:
  - `lemma-3.4` (L440–442): *"Let $S_1$ be as in Lemma \ref{lemma-3.2}. Each good set
    $V_i = M_i \cup \{q_i\}$ can distinguish at most one vertex of $S_1$. A unique set
    $V_j = M_j \cup \{q_j\}$ can distinguish a vertex of $S_1$ only if $q_j \in W_m$."*
  - `coro-3.2` (L453–455): *"If $|W_m \cap S_q| = (e_1 - 1) + a$, then the number of vertices of
    $S_1$ that can be distinguished through good and unique sets is at most $g + a$."*
- **Note**:
  While the second assertion of `lemma-3.4` (on unique sets) holds by definition of $S_1$ (and is
  formalized as `lemma_3_4_unique` in `SubdivisionBounds.lean`), the first assertion on good sets
  $V_i = M_i \cup \{q_i\}$—and consequently the global bound $g + a$ in `coro-3.2`—do not hold
  unconditionally. When a good set $M_i$ contains a selected subdivision vertex
  $m_{i, j} \in M_i \cap W_m$ whose endpoint $p_j$ lies outside $S_1$, $m_{i, j}$ has distance $3$
  to vertices $s \in S_1$ with $q_i s \in M$ and distance $2$ to vertices $s \in S_1$ with
  $q_i s \notin M$. Multiple such landmarks in $V_i \cap W_m$, or combinations across multiple good
  sets, can separate more than one vertex per good set inside $S_1$ even while every landmark
  outside the good sets assigns identical distance coordinates to all of $S_1$. Likewise, a
  selected vertex $q_i \in V_i \cap W_m$ separates $S_1$ into $N_M(q_i) \cap S_1$ (at distance $2$)
  and $S_1 \setminus N_M(q_i)$ (at distance $1$), either of which may have size $\ge 2$.
- **Lean counterexamples (`Counterexamples.lean`)**:
  - `counterexample_lemma_3_4`: On the $M$-subdivision of $\Gamma(\mathbb Z_{35})$ ($p = 5, q = 7$,
    $e_1 = 2$, $g = 2$, $o = 0$, $a = 2$), subdividing
    $M = \{q_1 p_4, q_1 p_5, q_2 p_5, q_2 p_6\}$ (`(0, 3), (0, 4), (1, 4), (1, 5)` in $0$-based
    `Fin`) with resolving set $W_m = \{q_1, q_2, q_3, p_1, p_2\}$ ($|W_m| = 5 = q - 2$) gives a
    good set $V_1 = M_1 \cup \{q_1\}$ whose landmark $q_1$ (`mQVert ... 0`) splits
    $S_1 = \{p_3, p_4, p_5, p_6\}$ into two non-singleton classes ($\{p_4, p_5\}$ at distance $2$ vs
    $\{p_3, p_6\}$ at distance $1$).
  - `counterexample_lemma_3_4_and_coro_3_2`: On the $M$-subdivision of $\Gamma(\mathbb Z_{77})$
    ($p = 7, q = 11$) with $M = \{q_1 p_1, q_1 p_2, q_1 p_3, q_1 p_7, q_1 p_9, q_2 p_1, q_2 p_3,
    q_2 p_8, q_2 p_9\}$ ($e_1 = 4$ null partitions $M_3,\dots,M_6$, $g = 2$ good partitions
    $M_1, M_2$, and $o = 0$ unique partitions), the $9$-element resolving set
    $W_m = \{q_3, q_4, q_5, m_{1,1}, m_{1,2}, m_{2,3}, p_4, p_5, p_6\}$ ($|W_m| = 9 = q - 2$,
    $|W_m \cap S_q| = 3 = e_1 - 1$, so $a = 0$) leaves $S_1 = \{p_7, p_8, p_9, p_{10}\}$ outside
    $W_m$ and non-adjacent to $W_m \cap M$. Every landmark outside $V_1 \cup V_2$ assigns the
    identical distance vector $(1, 1, 1, 2, 2, 2)$ to all four vertices of $S_1$, while
    $(V_1 \cup V_2) \cap W_m = \{m_{1,1}, m_{1,2}, m_{2,3}\}$ assigns all four distinct triples
    $(3, 3, 2), (2, 2, 3), (3, 3, 3), (2, 2, 2)$ to $p_7, p_8, p_9, p_{10}$ ($4$ distinct codes,
    separating $3 > g + a = 2$ vertices from any baseline).
- **Amended proof of `thm-p3-lower` and `theorem-3.2`**:
  The theorem statements `thm-p3-lower` and `theorem-3.2` hold as stated, and are proved in
  `SubdivisionBounds.lean` via the general cluster-and-twin lower bound
  $\dim((K_{a,b})_M) \ge a + b - |M| - 2$ for arbitrary $|M| < a$ (bypassing `lemma-3.4` and
  `coro-3.2`).

### 2. Boundary Case in the Proof Witness of `thm-general-matching` (Section 3, L556–564)

- **Compiled source proof witness (`arXiv:2609.09896v1`, L556–564)**:
  In the proof of `thm-general-matching` ($\dim(G_r) = p + q - r - 4$ for $0 \le r \le p - 2$),
  the upper bound uses the candidate set
  $$W = \{q_1, q_2, \dots, q_{a-1}\} \cup \{p_{r+1}, p_{r+2}, \dots, p_{b-1}\}$$
  (where $a = p - 1$ and $b = q - 1$).
- **Note**:
  When $p = 3$ ($a = 2$) and $r = p - 2 = 1$ (for any odd prime $q \ge 5$), the set $W$ takes the
  form $\{q_1\} \cup \{p_2, \dots, p_{b-1}\}$. In $G_1$, the omitted endpoint $p_b$ and the
  subdivision vertex $m_1 = m_{1,1}$ (on $q_1 p_1$) are both at distance $1$ from $q_1$ and at
  distance $2$ from every $p_j$ ($2 \le j \le b - 1$), so they have identical distance codes
  $(1, 2, \dots, 2)$ with respect to $W$. (The proof's assertion on L564 that $q_i$ separates
  $m_i$ from $p_i$ works for $m_i$ vs $q_i, p_i$, and for $q_i$ vs $p_b$, but misses $m_1$ vs
  $p_b$ when no unmatched $q_k$ with $k > r$ lies in $W$.)
- **Lean counterexample (`Counterexamples.lean`) and repair (`MatchingSubdivision.lean`)**:
  - `counterexample_thm_general_matching_witness`: Verifies on $\Gamma(\mathbb Z_{15})$ ($p = 3$,
    $q = 5$, $r = 1$) that the paper's candidate $W = \{q_1, p_2, p_3\}$ (`{mQVert 0, mPVert 1,
    mPVert 2}` in $0$-based `Fin`) is not a resolving set (assigning identical distances $(1, 2, 2)$
    to $p_4$ and $m_1 = m_{1,1}$).
  - **Amended upper-bound basis**: Replacing the matched $q$-vertices by their subdivision
    vertices,
    $$W' = \{m_1, \dots, m_r\} \cup \{q_{r+1}, \dots, q_{a-1}\} \cup \{p_{r+1}, \dots, p_{b-1}\},$$
    has the same cardinality $r + (a - 1 - r) + (b - 1 - r) = p + q - r - 4$ and is proved to be a
    resolving set (`zdgMatchingWitness`, `isMetricBasis_zdgMatchingWitness`) for all
    $0 \le r \le p - 2$, establishing `thm-general-matching`.

## Source & Attribution

- **Title**: *Metric Bases of Barycentric and Matching Subdivisions of Zero-Divisor Graphs*
- **Author(s)**: Vidya S, Prasanna Poojary, Bilal Ahmad Rather, Vadiraja Bhatta G R
- **Copyright**: Copyright © 2026 Vidya S, Prasanna Poojary, Bilal Ahmad Rather, Vadiraja Bhatta G R (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09896 (`arXiv:2609.09896v1`, source file `zero_divisor_subdivision_metric_dimension_v3.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

The definitions, propositions, theorems, corollaries, lemmas, examples, figures, and comparison
table of Sections 1–4 of the compiled source `zero_divisor_subdivision_metric_dimension_v3.tex`
are formalized on canonical `SimpleGraph (Ring.nonZeroZeroDivisors (ZMod (p * q)))`,
`SimpleGraph.barycentricSubdivision`, and `SimpleGraph.subdivideEdges` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
hypotheses.

In Section 3 (`sec-m-subdivision`), the first assertion of `lemma-3.4` (on good sets) and
`coro-3.2` admit concrete counterexamples, and the upper-bound witness in `thm-general-matching`
omits boundary separation when `p = 3, r = 1` (see `## Formalization Notes`). All three
discrepancies are documented with explicit counterexamples on genuine `ZMod (p * q)` carriers in
[Counterexamples.lean](Papers/arxiv_2609_09896/Counterexamples.lean), the valid second assertion of `lemma-3.4` is proved
as `lemma_3_4_unique`, and the Section 3 theorems (`thm-p3-lower`, `theorem-3.2`, `theorem-3.3`,
`thm-general-matching` / `thm_general_matching_subgraph`, `cor-p3-exact`) hold as stated and are
proved via twin-class bounds, connected-component cluster counting, and the repaired matching basis
`zdgMatchingWitness`.

## Section-to-Module Mapping

| Paper Section | Source Labels & Key Declarations | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `fig:bs-z55`, `remark1`, `remar2`, `ET` (`et_concrete_witnesses`) | [Basic.lean](Papers/arxiv_2609_09896/Basic.lean) |
| Section 2 (Preparatory Lemmas) | `lemma1`, `lemma-mid-set`, `lemma-IND`, `lemma-ind-and-K`, `lemmaD`, `lemma-sp-empty-row` | [BarycentricLemmas.lean](Papers/arxiv_2609_09896/BarycentricLemmas.lean) |
| Section 2 (Basis Criterion) | `thm-barycentric-basis`, `cor-basis-independent`, `prop-projection-basis` (`barycentricPiP`), `ex-barycentric-z55` (`W_b_z55`) | [BarycentricBasis.lean](Papers/arxiv_2609_09896/BarycentricBasis.lean) |
| Section 3 (`M`-Subdivision Setup) | Row partitions `M_i`, counts `e_1, o, g`, twin classes, invisible set `S_1` (`zdgInvisibleSet`) | [SubdivisionSetup.lean](Papers/arxiv_2609_09896/SubdivisionSetup.lean) |
| Section 3 (Lower Bounds) | `lemma-null-count-p3`, `lemma3.1`, `cor-sp-outside`, `lemma-3.2`, `lemma-3.3`, `lemma_3_4_unique`, `thm-p3-lower`, `lemma-null-count-p2`, `theorem-3.2` | [SubdivisionBounds.lean](Papers/arxiv_2609_09896/SubdivisionBounds.lean) |
| Section 3 (Matching Subdivisions) | `matchingSubgraph`, `theorem-3.3`, `thm-general-matching` (`thm_general_matching_subgraph`), `cor-p3-exact`, `zdgMatchingWitness`, `ex-matching-z55` (`ex_matching_z55_universal`) | [MatchingSubdivision.lean](Papers/arxiv_2609_09896/MatchingSubdivision.lean) |
| Section 4 (Applications) | `card_edgeSet_zdg`, `fig:matching-z55`, `tab:comparison`, `prop-efficiency`, `cor-barycentric-efficiency`, `ex-localization-cost` | [Applications.lean](Papers/arxiv_2609_09896/Applications.lean) |
| Section 3 formalization notes Counterexamples | `counterexample_lemma_3_4`, `counterexample_lemma_3_4_and_coro_3_2`, `counterexample_thm_general_matching_witness` | [Counterexamples.lean](Papers/arxiv_2609_09896/Counterexamples.lean) |
| Umbrella Export | All public paper declarations | [`Papers.arxiv-2609.09896`](Papers/arxiv_2609_09896/) |
