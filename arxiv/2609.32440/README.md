# Facial Distance and Diameter (`arXiv:2609.32440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Antoine Deza, David Martínez-Rubio, Javier Peña, and Elias Wirth, *Facial distance and diameter* (`arXiv:2609.32440v1`).

All definitions, lemmas, propositions, theorems, and corollaries in the compiled paper (`facial-distance-diameterArXiv.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional axioms.

## Formalized Results

| Paper Reference | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Section 1 | `Papers.arxiv_2609_32440.setDist` | Set-to-set infimum distance $\mathrm{dist}(A, B) = \inf_{x \in A, y \in B} \Vert x - y \Vert$. |
| Section 1 | `Papers.arxiv_2609_32440.facialDistance` | Facial distance (pyramidal width) $\Phi(P) = \min_{F \in \mathcal{F}} \mathrm{dist}(F, \mathrm{conv}(\mathrm{vert}(P) \setminus F))$. |
| Section 1 | `Papers.arxiv_2609_32440.IsRegularKSimplex` | Regular $d$-simplex in a Euclidean space $E$ with equal positive edge lengths. |
| Section 2 | `Papers.arxiv_2609_32440.localFacialDistance` | Local facial distance $\Phi(F, P) = \min_{G \in \mathcal{F},\, G \subseteq F} \mathrm{dist}(G, \mathrm{conv}(\mathrm{vert}(P) \setminus G))$. |
| Lemma 2.1 | `Papers.arxiv_2609_32440.exists_face_nesting_pair_of_empty`, `Papers.arxiv_2609_32440.exists_face_nesting_pair` | For faces $L \subseteq U$ with $\dim(U) - \dim(L) \ge 2$, constructs distinct vertices $a, b \in \mathrm{vert}(U)$ and faces $f_a, f_b, h_a, h_b$ of $U$ with $L \subsetneq f_a \subseteq h_b \subsetneq U$ and $L \subsetneq f_b \subseteq h_a \subsetneq U$. |
| Theorem 1.1 (, upper bound) | `Papers.arxiv_2609_32440.facialDistance_div_diam_le` | Sharp upper bound $\Phi(P) / \mathrm{diam}(P) \le \sqrt{(d+1) / (2\lfloor(d+1)^2/4\rfloor)}$ for every $d$-dimensional convex polytope $P$ ($d \ge 2$). |
| Theorem 1.1 (, equality) | `Papers.arxiv_2609_32440.facialDistance_div_diam_eq_iff` | Equality holds in $\Phi(P) / \mathrm{diam}(P) \le \sqrt{(d+1) / (2\lfloor(d+1)^2/4\rfloor)}$ if and only if $P$ is a regular $d$-simplex. |
| Corollary 2.2 | `Papers.arxiv_2609_32440.localFacialDistance_div_diam_le` | Relative facial distance bound $\Phi(F, P) / \mathrm{diam}(F) \le \sqrt{(i+1) / (2\lfloor(i+1)^2/4\rfloor)}$ for every $i$-dimensional face $F$ of $P$ ($i \ge 1$). |
| Proposition 3.1 | `Papers.arxiv_2609_32440.facialDistance_doublyStochastic` | Exact facial distance $\Phi(B_n) = 1 / \sqrt{\lfloor n^2 / 4 \rfloor}$ of the Birkhoff polytope $B_n$ ($n \ge 3$) equipped with the Frobenius norm. |

## Module Layout

- `Papers/arxiv_2609_32440.lean`: top-level module barrel re-exporting all formalization modules.
- `Papers/arxiv_2609_32440/Defs.lean`: set distance, facial distance, local facial distance, and regular $d$-simplex predicates with attainment and positivity lemmas.
- `Papers/arxiv_2609_32440/FaceNesting.lean`: signed face dimension, Lemma 2.1 (`exists_face_nesting_pair`), minimum vertex distance, and the inductive $t$-step face-nesting chain.
- `Papers/arxiv_2609_32440/MainTheorem.lean`: exact diameter and facial distance of regular $d$-simplices, odd and even dimension averaging bounds, rigidity characterization (Theorem 1.1), and local facial distance bound (Corollary 2.2).
- `Papers/arxiv_2609_32440/BirkhoffPolytope.lean`: Frobenius norm identities, exposed faces of $B_n$, centering projection lower bound, and cyclic permutation matrix upper bound (Proposition 3.1).
- `PaperLib/Geometry/Convex/Polytope/FacetIntersection.lean`: reusable convex polytope results showing every nonempty proper face is the intersection of its containing facets and every vertex is uniquely isolated by its containing facets.

## Formalization Notes

Source inspected: `facial-distance-diameterArXiv.tex` (`arXiv:2609.32440v1`).

### Formalization notes

No formalization notes were found in the compiled LaTeX source of `arXiv:2609.32440v1`. Every lemma, proposition, theorem, and corollary in the paper is formalized with its exact hypotheses and conclusions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalization Notes

- **Standing dimension hypotheses**: Theorem 1.1 (, `facialDistance_div_diam_le` and `facialDistance_div_diam_eq_iff`) explicitly states $d \ge 2$ (`hd : 2 ≤ d`), and Proposition 3.1 (, `facialDistance_doublyStochastic`) explicitly states $n \ge 3$ (`hn : 3 ≤ n`), matching the compiled source text where $\lfloor (d+1)^2 / 4 \rfloor \ge 2$ and $\lfloor n^2 / 4 \rfloor \ge 2$ ensure non-degenerate denominators and nonempty proper faces.
- **Signed face dimension**: In Lemma 2.1, the empty face $\emptyset$ is assigned dimension $-1$ by convention (`\dim(\emptyset) = -1`). Because `Convex.affineDim` takes values in `ℕ`, `Papers.arxiv_2609_32440.faceDim` defines $\dim(\emptyset) = (-1 : \mathbb{Z})$ and $\dim(F) = \mathrm{affineDim}(F)$ for $F \ne \emptyset$, with separate entry points `exists_face_nesting_pair_of_empty` ($L = \emptyset$) and `exists_face_nesting_pair` ($L \ne \emptyset$).

## Source & Attribution

- **Title**: *Facial distance and diameter*
- **Authors**: Antoine Deza, David Martínez-Rubio, Javier Peña, Elias Wirth
- **Source**: `arXiv:2609.32440v1` (<https://arxiv.org/abs/2609.32440>), `facial-distance-diameterArXiv.tex`
- **Copyright**: Original paper copyright (c) 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty & Adaptation Notice**: Provided without warranties as specified in the CC BY 4.0 legal code. This repository contains an adapted AI-generated Lean 4 formalization translating the mathematical statements and proofs of the source paper into Lean 4; no endorsement by the original authors is implied.
