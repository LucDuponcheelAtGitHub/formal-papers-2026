# Linear Lower Bounds for the Modular Chromatic Index (`arXiv:2608.02239v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Linear Lower Bounds for the Modular Chromatic Index** by Xiao-Chuan Liu, Boyan Xu, and Xu Yang (`arXiv:2608.02239v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` declarations or external axioms.

## Formalization Notes

Source: Xiao-Chuan Liu, Boyan Xu, and Xu Yang, *Linear Lower Bounds for the Modular Chromatic Index*, `arXiv:2608.02239v1` (`modk723.tex`).

### 1. Omitted Cardinality Hypothesis $|W| = n$ in Lemma 2.2

- **Location in `arXiv:2608.02239v1`**: Section 2, Lemma 2.2 (`modk723.tex`, lines 537–559).
- **Statement note**: Lemma 2.1 (`modk723.tex`, lines 263–286) assumes in condition (1) that $|W| = n$ and $d_G(w) = n$ for every $w \in W$, and uses $|W| = n$ to deduce that the $n$ pairwise distinct heavy colors $h(w)$ ($w \in W$) force at least $n$ colors overall. When Lemma 2.2 repackages Lemma 2.1 for graphs $F$ completed by pendant vertices at $W$, its printed hypotheses assume $k + 1 \le n \le 2k$ and conditions (1)–(3) ($d_F(x) \le k$ on $X$, $d_F(w) \le n$ on $W$, and at least $2(n - k) - 1$ common neighbors in $X$ for every two distinct vertices of $W$), omitting $|W| = n$ (while inheriting the standing assumption $k \ge 2$ from Section 1, line 84).
- **Counterexample without $|W| = n`**: Set $k = 2$ and $n = 3$ (so $k \ge 2$ and $k + 1 = 3 \le n \le 4 = 2k$), and let $F$ be the connected path graph $P_3$ on three vertices with bipartition $X = \{0\}$ and $W = \{1, 2\}$ and edges $\{0, 1\}, \{0, 2\}$. Then $X$ is nonempty, $|W| = 2 \ge 2$ (so condition (3) is non-vacuous), $d_F(0) = 2 \le k$, $d_F(1) = d_F(2) = 1 \le n$, and the two distinct vertices $1, 2 \in W$ share $1 = 2(n - k) - 1$ common neighbor in $X$. However, in every graph $G$ obtained from $F$ by attaching pendant vertices to vertices of $W$ with $\Delta(G) = 3$, each $w \in \{1, 2\}$ has degree in $\{1, 2, 3\}$: if both have degree $1$ or $3$, coloring all edges incident to $1$ with color $0$ and all edges incident to $2$ with color $1$ gives a $1 \bmod 2$ edge-coloring; and if one vertex (say $1$) has degree $3$ and the other ($2$) has degree $2$ (with one pendant edge $2 y$), assigning color $0$ to the three edges at $1$ together with $2 y$ and color $1$ to $\{0, 2\}$ gives every active vertex degree $1$ or $3 \equiv 1 \pmod 2$. Hence $\chi'_2(G) \le 2 < 3 = n$, so no pendant extension $G$ of $F$ on $W$ satisfies $\Delta(G) = \chi'_2(G) = 3$. This is formalized in `Papers.arxiv_2608_02239.completion_counterexample_without_card_eq` (and `Papers.arxiv_2608_02239.modChromaticIndex_le_two_of_isPendantExtensionOn_pathThreeGraph`) in `Papers/arxiv_2608_02239/Defs.lean`.
- **Amended statement and impact on main results**: Adding `#W = n` (along with the paper's standing assumption `2 ≤ k`) restores Lemma 2.2 in full; see `Papers.arxiv_2608_02239.exists_pendantExtension_maxDegree_eq_modChromaticIndex`, `Papers.arxiv_2608_02239.maxDegree_attachPendants_completion`, and `Papers.arxiv_2608_02239.modChromaticIndex_attachPendants_completion` in `Papers/arxiv_2608_02239/Defs.lean`. Both applications of Lemma 2.2 in the proof of Theorem 1.4 explicitly establish $|W| = n$ (`modk723.tex`, line 679 in Case 1 and line 748 in Case 2), so Theorem 1.2, Theorem 1.3, Theorem 1.4, and Appendix Theorem A.1 all hold unconditionally as stated under standard Lean axioms.

## Source & Attribution

- **Title**: *Linear Lower Bounds for the Modular Chromatic Index*
- **Authors**: Xiao-Chuan Liu, Boyan Xu, and Xu Yang
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors in 2026 under the Creative Commons CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (no separate copyright reservation notice supplied in `modk723.tex`).
- **Source**: https://arxiv.org/abs/2608.02239 (`arXiv:2608.02239v1`, `math.CO`, 2026-08-03; staged TeX source `modk723.tex`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (full legal text: https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or conditions of any kind, express or implied, as set forth in Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2608.02239/`, `Papers/arxiv-2608.02239.lean`, and the accompanying `README.md` documentation are an AI-generated formalization adapted from the source preprint. No endorsement by, or affiliation with, the original authors is implied.

## Mathematical Scope

Let $k \ge 2$ be an integer. A $1 \bmod k$ edge-coloring of a simple graph $G$ assigns a color to each edge so that, in every color class, every vertex of positive color-degree has color-degree congruent to $1$ modulo $k$. Writing $\chi'_k(G)$ for the minimum number of colors in a $1 \bmod k$ edge-coloring of a finite simple graph $G$, and $\chi'_k = \sup_G \chi'_k(G) \in \mathbb{N} \cup \{\infty\}$ for the supremum over all finite simple graphs, this formalization covers every compiled definition, conjecture, lemma, theorem, corollary, remark, and open question in `modk723.tex`:

1. **Key Codegree Obstruction & Kőnig Completion (Section 2, Lemmas 2.1–2.2)**:
   - Lemma 2.1: if a finite bipartite graph $G$ on $(L, W)$ has $|W| = n = k + c + 1$ ($0 \le c < k$), $d_G(w) = n$ on $W$, a subset $X \subseteq L$ with $d_G(x) \le k$ on $X$, and at least $2c + 1$ common neighbors in $X$ for every two distinct vertices of $W$, then $\chi'_k(G) \ge n$, with equality $\chi'_k(G) = n$ whenever $\Delta(G) = n$ (via Kőnig's line-coloring theorem).
   - Lemma 2.2: pendant-vertex completion on $W$ for bipartite graphs $F$ on $(X, W)$ with $|W| = n$ and $k + 1 \le n \le 2k$ (see `## Formalization Notes` regarding the omitted $|W| = n$ hypothesis in the printed statement of Lemma 2.2).
2. **Cyclic Construction & Disproof of the Botler–Colucci–Kohayakawa Conjecture (Theorem 1.2)**:
   - Explicit bipartite graph $G_{k,c}$ (`Papers.arxiv_2608_02239.cyclicModGraph k c`) satisfying $\Delta(G_{k,c}) = \chi'_k(G_{k,c}) = k + c + 1$ for all $c \ge 0$ and $k \ge 3c + 2$, yielding $\chi'_k \ge k + \lfloor (k + 1) / 3 \rfloor$ for all $k \ge 2$ and disproving Conjecture 1.1 even within finite simple bipartite graphs.
3. **Affine-Hyperplane Construction over $\mathbb{F}_3^m$ (Theorem 1.3 & Open Problems)**:
   - Explicit bipartite graph $G_m$ (`Papers.arxiv_2608_02239.affineHyperplaneModGraph m`) built from all affine hyperplanes of $\mathbb{F}_3^m$ for $m \ge 1$, satisfying $\Delta(G_m) = \chi'_{k_m}(G_m) = 3^m = \frac{3}{2} k_m$ where $k_m = 2 \cdot 3^{m-1}$, consequently $\chi'_{2 \cdot 3^{m-1}} \ge 3^m$ (giving $\chi'_6 \ge 9$ at $m = 2$) and forcing $\alpha \ge 3/2$ in any universal upper bound $\chi'_k \le \alpha k + o(k)$, together with formal statements of the two open questions in Section 1.
4. **Structured Random Affine Blowup Construction (Theorem 1.4)**:
   - Deterministic blowup for $r \le s$ and random subset/Bernoulli-multiplicity perturbation for $r > s$ via Azuma–Hoeffding hypergeometric concentration and sub-Gaussian independent Bernoulli concentration, establishing that for every sufficiently large $k$, there exists a finite simple bipartite graph $G_k$ with $\Delta(G_k) = \chi'_k(G_k) \ge \frac{3}{2} k - 10 (k \log k)^{1/3}$, and hence $\chi'_k \ge \frac{3}{2} k - O((k \log k)^{1/3})$.
5. **Deterministic Finite-Geometric Construction (Appendix A, Theorem A.1 & Remark A.2)**:
   - Punctured line-union Cayley graph common-neighbor formula (the geometric common-neighbors identity), Thomason bipartite graph $G_q$ (`Papers.arxiv_2608_02239.thomasonModGraph`) over any finite field of order $q \ge 5$ with $\Delta(G_q) = \chi'_{k_q}(G_q) = n_q = \frac{3}{2} k_q - O(\sqrt{k_q})$, and transfer to all sufficiently large moduli $k$ via the rational Prime Number Theorem (`\Delta(G_k) = \chi'_k(G_k) = (\frac{3}{2} - o(1)) k`).

All proofs are unconditionally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no `megatheorem`s or conditional conjecture hypotheses are used.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2608.02239/Defs.lean` | Section 1 (`lines 84–133`), Section 2 Lemmas 2.1 & 2.2 (`lines 263–334, 537–590`) | `IsModEdgeColoring`, `modChromaticIndex`, `extremalModChromaticIndex`, $\chi'_k(K_{1,k}) = k$, Conjecture 1.1 predicates, Kőnig bridge, Lemma 2.1 codegree obstruction, `attachPendants`, Lemma 2.2 pendant completion, and $P_3$ counterexample without $\lvert W \rvert = n$ |
| `Papers/arxiv_2608_02239/AffineGeometry.lean` | Section 2 (`lines 431–497, 628–662`), Appendix A (`lines 971–1030`) | `IsAffineHyperplane` and hyperplane complements in $\mathbb{F}_3^m$ with point, parallel-class, and single/pair avoidance counts; finite-plane punctured line-union Cayley graph and the geometric common-neighbors identity |
| `Papers/arxiv-2608.02239/CyclicConstruction.lean` | Section 1 Theorem 1.2 (`lines 139–162`), Section 2 (`lines 337–403`) | `cyclicModGraph`, $\Delta(G_{k,c}) = \chi'_k(G_{k,c}) = k + c + 1$, $G_{8,2}$ witness, $\chi'_k \ge k + \lfloor (k + 1) / 3 \rfloor$, disproof of Conjecture 1.1 on bipartite graphs |
| `Papers/arxiv-2608.02239/AffineConstruction.lean` | Section 1 Theorem 1.3 & Open Problems (`lines 165–232`), Section 2 (`lines 413–506`) | `affineHyperplaneModGraph`, $\Delta(G_m) = \chi'_{k_m}(G_m) = 3^m = \frac{3}{2} k_m$, $\chi'_6 \ge 9$, open-problem predicates, and proof that $\chi'_k \le \alpha k + o(k) \implies \alpha \ge 3/2$ |
| `Papers/arxiv-2608.02239/StructuredRandomAffine.lean` | Section 1 Theorem 1.4 (`lines 189–205`), Section 2 (`lines 592–940`) | `affineComplementBlowupGraph`, deterministic Case 1 ($r \le s$), hypergeometric + Bernoulli Hoeffding Case 2 ($r > s$), explicit constant-$10$ bound $\Delta(G_k) = \chi'_k(G_k) \ge \frac{3}{2} k - 10 (k \log k)^{1/3}$, and extremal index lower bound |
| `Papers/arxiv-2608.02239/DeterministicConstruction.lean` | Appendix A Theorem A.1 & Remark A.2 (`lines 955–1185`) | `thomasonModGraph`, exact modulus identity $\Delta(G_q) = \chi'_{k_q}(G_q) = n_q$, $O(\sqrt{k_q})$ error bounds, Prime Number Theorem short-interval prime selection, and $\Delta(G_k) = \chi'_k(G_k) = (\frac{3}{2} - o(1)) k$ |
| `Papers/arxiv-2608.02239.lean` | Full paper (`modk723.tex`) | Top-level umbrella module re-exporting all six formalization modules |
