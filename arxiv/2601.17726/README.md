# Signless Laplacian Spectral Conditions: Forbidden $4$-Cycle and Star Embeddings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the spectral extremal graph theory paper `arXiv:2601.17726v1` by Zhe Wei,
Zhenzhen Lou, and Changxiang He, establishing a sharp signless Laplacian spectral radius ($Q$-index)
condition forcing either a $4$-cycle $C_4$ or a star $K_{1, m-k}$ in isolated-free graphs of size
$m \ge \max\{7k + 31, k^2 + 8(k + 1)\}$, with unique extremal graph $S^+_{m, k+1}$.

## Formalization Notes

The notes below record verified mathematical discrepancies and minor proof-prose notes encountered
while formalizing **Zhe Wei, Zhenzhen Lou, and Changxiang He**, *"Signless Laplacian spectral
conditions: Forbidden $4$-cycle and star embeddings"*, `arXiv:2601.17726v1` (2026-01-25). All
theorem and lemma statements in the paper hold as stated.

---

### 1. Intermediate Polynomial Evaluation in the Proof of Lemma 2.4

- **Source location**: Section 2, proof of Lemma 2.4, line 203 of
  `The_Q-spectral_existation_of_C4-submittied-5.tex`
  (`arXiv:2601.17726v1`).
- **Note**: For the $3 \times 3$ equitable quotient matrix
  $$B = \begin{pmatrix} m - k - 1 & 2k + 2 & m - 3k - 3 \\ 1 & 3 & 0 \\ 1 & 0 & 1 \end{pmatrix}$$
  with characteristic polynomial
  $$f(x) = \det(xI - B) = x^3 - (m - k + 3)x^2 + 3(m - k)x - 4(k + 1),$$
  line 203 writes the evaluation at $x = m - k + \frac{1}{m^2}$ as
  $$f\!\left(m - k + \frac{1}{m^2}\right) = -\frac{3}{m^4} + \frac{3(m - k)}{m^2} - 4(k + 1).$$
  Because $x^2(x - (m - k + 3)) + 3(m - k)x = x\bigl((x - (m - k))(x - 3)\bigr)$, substituting
  $x - (m - k) = \frac{1}{m^2}$ gives $\frac{x(x - 3)}{m^2} - 4(k + 1)$: compared with the true
  expansion, line 203 omits the terms
  $$\frac{(m - k)(m - k - 6)}{m^2} + \frac{2(m - k)}{m^4} + \frac{1}{m^6}$$
  (replacing the exact leading quadratic numerator $(m - k)(m - k - 3)$ on $m^{-2}$ by $3(m - k)$).
- **Machine-checked counterexample**: `Papers.arxiv_2601_17726.lem_2_line203_mismatch`
  (`Papers/arxiv_2601_17726/Preliminaries.lean`) verifies at $(m, k) = (31, 0)$ (which satisfies
  the hypothesis $m \ge 7k + 31$ of Lemma 2.4) that
  $$\mathrm{eval}\!\left(31 + \frac{1}{31^2}\right)\!\bigl(\mathrm{charpoly}(B)\bigr) \neq -\frac{3}{31^4} + \frac{3 \cdot 31}{31^2} - 4.$$
- **Amended evaluation**: `Papers.arxiv_2601_17726.lem_2_charpoly_eval_true`
  (`Papers/arxiv_2601_17726/Preliminaries.lean`) proves the exact identity
  $$f\!\left(m - k + \frac{1}{m^2}\right) = \frac{(m - k)(m - k - 3)}{m^2} + \frac{2(m - k) - 3}{m^4} + \frac{1}{m^6} - 4(k + 1)$$
  and shows that for all $m \ge 7k + 31$,
  $$\frac{1}{m^2}\!\left(m - k + \frac{1}{m^2}\right)\!\left(m - k - 3 + \frac{1}{m^2}\right) \le \frac{(m + 1)(m - 2)}{m^2} < 1 < 4(k + 1),$$
  so $f(m - k + 1 / m^2) < 0$ holds and Lemma 2.4 (`Papers.arxiv_2601_17726.lem_2`) remains
  valid unchanged.

---

### 2. Minor Typographical Notes in Proof Prose

The following minor typographical slips in the proof prose do not affect any theorem or lemma
statement:

- **Parameter range and $C_4$-freeness in Section 1 remark (line 135)**: Specializing Theorem 1.5
  to $k = 0$ assumes $m \ge 31$ and yields the $C_4$-free case of Theorem 1.3, formalized as
  `Papers.arxiv_2601_17726.thm_zhai_ge_31_of_thm_2` in
  `Papers/arxiv_2601_17726/MainTheorem.lean`; Theorem 1.3 itself holds unconditionally for all
  isolated-free graphs of size $m \ge 4$ (`Papers.arxiv_2601_17726.thm_zhai` in
  `Papers/arxiv_2601_17726/ZhaiXueLou.lean`).
- **Vertex degree of $V_2$ in Section 2 (line 189)**: In $S^+_{m, k+1}$, the $2k + 2$ matching
  vertices in $V_2$ each have graph degree $2$ (one edge to the center and one matching edge), so
  their diagonal degree entry $2$ plus within-$V_2$ adjacency $1$ produces the block row sum $3$ in
  $B_{2, 2}$ (`Papers.arxiv_2601_17726.degree_starPlusMatching_matching`,
  `Papers.arxiv_2601_17726.starPlusQuotientMatrix_11`).
- **Degree count in Claim 3.1 (lines 272–279)**: If every vertex of a component $G_i$ had degree at
  least $m - k - 1$, then $|V(G_i)| \ge m - k \ge 4$, giving
  $e(G_i) \ge \frac{1}{2}(m - k)(m - k - 1)$ (whereas line 272 writes $e(G_i) + 1 \ge 2(m - k - 1)$
  from $|V(G_i)| \ge 2$ without the handshaking factor $\frac{1}{2}$); lines 275 and 279 also print
  $m - k$ and $m - k + 1$ where the argument uses $m - k - 2$ and $m - k - 1$
  (`Papers.arxiv_2601_17726.claim_1_connected`).
- **Inequality direction in Claim 3.2 (line 327)**: Clearing denominators in
  $m + 1 \ge \frac{7}{6}(m - k + 1 / m^2) - \frac{25}{6}$ gives $m^3 - (7k + 31)m^2 + 7 \le 0$
  rather than $> 0$, which contradicts $m \ge 7k + 31$ because the left-hand side is strictly
  positive (`Papers.arxiv_2601_17726.claim_6_adj_A_and_eigenvector`).
- **Isolated vertices after edge swaps in Claims 3.1, 3.8, and 3.9 (lines 277, 565, and 598)**:
  Deleting an edge of $G_2$, $B_2$, or $E(A, B)$ may leave an endpoint of degree $0$; restricting
  the edge-swapped graph to its positive-degree vertices
  (`Papers.arxiv_2601_17726.nonIsolatedSubgraph`) preserves size $m$, $\{C_4, K_{1, m-k}\}$-freeness,
  and the positive signless Laplacian spectral radius needed to contradict $Q$-maximality
  (`Papers.arxiv_2601_17726.IsQMaximal` in `Papers/arxiv_2601_17726/EdgeSwapClaims.lean`).
- **Section outline sentence (line 146)**: Line 146 mentions a Section 4 on applications and open
  problems, whereas the compiled source of `arXiv:2601.17726v1` concludes directly after Section 3
  and the bibliography.

## Source & Attribution

- **Title**: *Signless Laplacian spectral conditions: Forbidden $4$-cycle and star embeddings*
- **Authors**: Zhe Wei, Zhenzhen Lou, Changxiang He
- **Copyright**: Copyright © 2026 Zhe Wei, Zhenzhen Lou, Changxiang He (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2601.17726 (`arXiv:2601.17726v1`, `arXiv math.CO (2026)`,
  submitted `2026-01-25`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available", without warranties or representations of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_17726/` and
  `Papers/arxiv_2601_17726.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2601.17726v1`, translating the paper's
  definitions, lemmas, background theorems, and proofs into machine-checked Lean 4. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, Section 1 background theorems, Section 2 preliminary spectral lemmas, Section 3
structural claims, and the main theorem (Theorem 1.5) in the compiled source of
`arXiv:2601.17726v1` are formalized completely in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without additional axioms. (Although line 146 of the introduction
mentions a Section 4, the compiled `arXiv:2601.17726v1` manuscript ends after Section 3.)

## Mathematical Highlights

Let $S^+_{m, k+1}$ (`Papers.arxiv_2601_17726.starPlusMatching m k`) denote the graph of size $m$
obtained by adding $k + 1$ pairwise disjoint edges among the leaves of the star $K_{1, m-k-1}$, and
let $q(G)$ (`SimpleGraph.signlessLapSpectralRadius G`) denote the largest eigenvalue of the signless
Laplacian matrix $Q(G) = D(G) + A(G)$.

- **Tight Spectral Localization for $S^+_{m, k+1}$** (`Papers.arxiv_2601_17726.lem_2`,
  Lemma 2.4): for $m \ge 7k + 31$, equitable-partition reduction to the $3 \times 3$ quotient
  matrix `Papers.arxiv_2601_17726.starPlusQuotientMatrix m k` together with the Merris–Feng–Yu
  bound gives
  $$m - k + \frac{1}{m^2} < q(S^+_{m, k+1}) < m - k + \frac{2(k + 1)}{m - k - 1}.$$
- **Main Extremal Theorem** (`Papers.arxiv_2601_17726.thm_2`, Theorem 1.5): for integers
  $k \ge 0$ and $m \ge \max\{7k + 31, k^2 + 8(k + 1)\}$, if $G$ is a finite simple graph with $m$
  edges and no isolated vertices satisfying $q(G) \ge q(S^+_{m, k+1})$, then $G$ contains $C_4$ or
  $K_{1, m-k}$ unless $G \cong S^+_{m, k+1}$.
- **Background Extremal Theorems Proved in Full** (`ZhaiXueLou.lean`, `WangStarBounds.lean`,
  `WangClassification.lean`):
  - Wang (2022) adjacency spectral $C_4$-or-extremal classification
    (`Papers.arxiv_2601_17726.thm_wang`, Theorem 1.1);
  - Wang–Guo (2024) adjacency spectral $\{C_4, K_{1, m-k}\}$ condition
    (`Papers.arxiv_2601_17726.thm_wang_11`, Theorem 1.2);
  - Zhai–Xue–Lou (2020) signless Laplacian size bound $q(G) \le m + 1$ with equality iff
    $G \cong K_{1, m}$ (`Papers.arxiv_2601_17726.thm_zhai`, Theorem 1.3);
  - Wang–Guo (2024) signless Laplacian star-embedding bound
    (`Papers.arxiv_2601_17726.thm_wang_guo`, Theorem 1.4).

## Module Mapping

| File | Source Section / Results (`arXiv:2601.17726v1`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_17726/Defs.lean` | Sections 1–3 graph constructions | `IsIsolatedFree`, `nonIsolatedSubgraph`, `starPlusMatching` ($S^+_{m, k+1}$), `starPlusPartition`, `iso_starPlusMatching_of_neighborSet_eq`, and containment helpers inside `Papers.arxiv_2601_17726` |
| `Papers/arxiv_2601_17726/ExceptionalGraphs.lean` | Section 1 (Theorem 1.1) exceptional graphs | `starWithPendantEdge` ($K^e_{1, m-1}$) and `starIsolatedEdge` ($K_{1, m-1} \cup P_2$) |
| `Papers/arxiv_2601_17726/Preliminaries.lean` | Section 2: Lemmas 2.1–2.4, Remark 2.1 | Subgraph monotonicity of $q(G)$, equitable quotient spectrum and spectral radius, Merris–Feng–Yu bound and equality characterization, `starPlusQuotientMatrix`, `lem_2`, `remark_extremal_starPlusMatching` |
| `Papers/arxiv_2601_17726/EdgeSwapClaims.lean` | Section 3: Equation (1), Claims 3.1–3.2 | `IsQMaximal`, `edgeSwap`, `signlessLap_eigenvalue_eq`, `claim_1_connected`, `claim_6_adj_A_and_eigenvector` |
| `Papers/arxiv_2601_17726/NeighborhoodClaims.lean` | Section 3: Claim 3.3, Equation (3), Claims 3.4–3.7 | Partition identities, `eq_3_second_moment`, `claim_degree_bound`, `claim_A_size`, `claim_8_pendant_count`, `claim_9_pendant_weight`, `claim_10_degree_and_weight_bound` |
| `Papers/arxiv_2601_17726/ExtremalIsomorphism.lean` | Section 3: Claims 3.8–3.9, lines 611–621 | `claim_11_B2_empty`, `claim_12_B_empty`, `IsQMaximal.nonempty_iso_starPlusMatching` |
| `Papers/arxiv_2601_17726/ZhaiXueLou.lean` | Section 1: Theorem 1.3 | Shared component/subgraph/star-isomorphism helpers and Zhai–Xue–Lou's bound `thm_zhai` |
| `Papers/arxiv_2601_17726/WangStarBounds.lean` | Section 1: Theorems 1.2 and 1.4 | Adjacency-spectral helpers, `thm_wang_guo_of_le`, `thm_wang_guo`, `thm_wang_11_of_le`, `thm_wang_11` |
| `Papers/arxiv_2601_17726/WangClassification.lean` | Section 1: Theorem 1.1 | Wang's (2022) $C_4$-or-extremal classification `thm_wang` |
| `Papers/arxiv_2601_17726/MainTheorem.lean` | Section 1 (Theorem 1.5, lines 135–137) & Section 3 synthesis | `exists_qMaximal_of_nonempty`, `thm_2`, `thm_2_refines_thm_wang_guo`, `thm_zhai_ge_31_of_thm_2`, and intended-domain witnesses (`thm_2_witness_k0_m31`, `thm_2_witness_k1_m38`, `thm_2_witness_star_k0_m31`) |
| `Papers/arxiv_2601_17726.lean` | Entire paper (`arXiv:2601.17726v1`) | Top-level umbrella module re-exporting all ten submodules |
| `## Formalization Notes` | Section 2 line 203 & minor prose notes | Documentation of the intermediate characteristic-polynomial evaluation on line 203 (`lem_2_line203_mismatch`, `lem_2_charpoly_eval_true`) and minor typographical notes |
