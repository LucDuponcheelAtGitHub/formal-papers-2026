# The P-Vertex Problem for Graphs with Perfect Matchings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"The P-Vertex Problem for Graphs with Perfect Matchings"* by G. Arunkumar
and U. S. Jerisha (`arXiv:2608.02107v1`, version `arXiv:2608.02107v1`).

## Source & Attribution

- **Title**: *The P-vertex problem for graphs with perfect matchings*
- **Author(s)**: G. Arunkumar, U. S. Jerisha
- **Copyright**: Copyright © 2026 G. Arunkumar, U. S. Jerisha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02107 (`arXiv:2608.02107v1`, `arXiv:2608.02107v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results of `arXiv:2608.02107v1` (Sections 1–3, including all definitions, remarks, Lemma 1,
Theorem 1, the main dichotomy theorem, Corollary 1, the $2$-generalized star counterexample to
Proposition 7.8 of Andelić–da Fonseca–Mamede, Figures 1–2, and Examples 1–2) are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
external assumptions. All paper-specific declarations live inside
`namespace Papers.arxiv_2608_02107`, generalizing the paper's vertex set $[n] = \{1, \ldots, n\}$
to arbitrary finite types `V`.

For a finite simple graph $G$ on vertex set $V$, let $S(G)$ (`symmMatrixSet G`) be the set of real
symmetric matrices $A \in \mathbb{R}^{V \times V}$ with support graph $G(A) = G$ (`supportGraph A`),
and let $m_A(\mu)$ (`algMult A μ`) denote the algebraic multiplicity of $\mu \in \mathbb{R}$ as a
root of the characteristic polynomial of $A$. A vertex $i \in V$ is a *$P$-vertex* of $A$
(`IsPVertex A i`) if $m_{A(i)}(0) - m_A(0) = 1$, where $A(i)$ (`deleteVertex A i`) deletes row $i$
and column $i$. A graph $G$ has *property $(P)$* (`HasPropertyP G`) if some matrix in $S(G)$ makes
every vertex a $P$-vertex, and its *$P$-vertex covering number* $p(G) \in \mathbb{N} \cup \{\infty\}$
(`pVertexCoverNumber G : ℕ∞`) is the minimum cardinality of a finite collection of non-singular
matrices in $S(G)$ whose $P$-vertices cover $V$.

Note on the empty vertex set: when $V$ is nonempty (`[Nonempty V]`, matching the standard convention
$V = [n]$ with $n \ge 1$), every $P$-vertex covering is nonempty so $1 \le p(G)$, giving the exact
equivalence $p(G) = 1 \iff \text{property }(P)$ and $p(G) = 1$ for graphs with a perfect matching;
the property $(P)$ statements (`HasPropertyP G`), the upper bound $p(G) \le 2$, and the dichotomy
`HasPropertyP G ∨ pVertexCoverNumber G = 2` hold unconditionally for all finite vertex types `V`.

## Section-to-Module Mapping

| Paper section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Defs. 1–5, Remark 1, Note, Lemma 1) | `Papers/arxiv_2608_02107/Basic.lean` | `supportGraph`, `symmMatrixSet`, `deleteVertex`, `deleteTwoVertices`, `algMult`, Cauchy interlacing `algMult_deleteVertex_sub_mem`, `IsPVertex`, cofactor identity `inv_apply_self_eq_det_deleteVertex_div_det`, hollow-inverse equivalence `hasPropertyP_iff_exists_hollow_inv`, singular bound `card_isPVertex_le_pred_of_det_eq_zero` & `det_ne_zero_of_forall_isPVertex` (Remark 1), `AdmitsPVertexCover`, `IsPVertexCover`, `pVertexCoverNumber`, `pVertexCoverNumber_eq_one_iff_hasPropertyP`, and `pVertexCoverNumber_eq_top_of_exists_isIsolated` (Lemma 1) |
| Section 1 & Section 2 (Theorem 1, Main Dichotomy, Remark 2, Corollary 1, $2$-generalized stars) | `Papers/arxiv_2608_02107/CoveringBound.lean` | Smooth Implicit Function Theorem constructions `exists_nonsingular_symmMatrix_of_isMatching` (Step 1) and `exists_nonsingular_symmMatrix_covering_unsaturated` (Step 2), dominating-matching bound `pVertexCoverNumber_le_two_of_dominating_matching` (Remark 2), universal bound `pVertexCoverNumber_le_two` (Theorem 1), coverability characterization `admitsPVertexCover_iff_forall_not_isIsolated`, dichotomy `hasPropertyP_or_pVertexCoverNumber_eq_two` & `not_hasPropertyP_and_pVertexCoverNumber_eq_two`, perfect-matching theorems `hasPropertyP_of_isPerfectMatching` & `pVertexCoverNumber_eq_one_of_isPerfectMatching` (Corollary 1), $2$-generalized star results `exists_nonsingular_isPVertex_center_twoGeneralizedStar` & `pVertexCoverNumber_twoGeneralizedStar`, and non-bipartite $K_4$ benchmark `hasPropertyP_completeGraph_fin_four` |
| Section 3 (Examples 1 & 2, Figures 1 & 2, Remarks 3 & 4) | `Papers/arxiv_2608_02107/Examples.lean` | Example 1 (`example1Graph` on `Fin 6`, `example1Matrix`, `example1_det_deleteVertex_zero`, `example1_det_zero`, `example1Matrix_zero_one_eq_adjMatrix`, `example1Graph_hasPropertyP`, `example1Graph_pVertexCoverNumber = 1`) and Example 2 (`example2Graph` on `Fin 5`, `example2MatrixW`, `example2PhiW`, `example2MatrixU`, `example2PsiU`, `example2_isPVertexCover`, `example2Graph_not_hasPropertyP`, `example2Graph_pVertexCoverNumber = 2`) |
| Paper umbrella | `Papers/arxiv_2608_02107.lean` | Public re-export of `Basic`, `CoveringBound`, and `Examples` |
