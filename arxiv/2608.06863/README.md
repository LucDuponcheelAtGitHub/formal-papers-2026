# On Two Conjectures on Triangulations of 2-Manifolds (`arXiv:2608.06863`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of John M. Campbell, *On two conjectures on triangulations of 2-manifolds* (`arXiv:2608.06863`, source `TriangulationsV274.tex`), resolving both main conjectures of Chen and Lawrencenko (*Yokohama Math. J.*, 1999) on cyclic face colorations of triangulations of closed, connected 2-manifolds. All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On two conjectures on triangulations of 2-manifolds*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06863 (`arXiv:2608.06863v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a finite abstract simplicial complex $T$, a **cyclic coloration** is a coloring of its triangular 2-faces $F(T)$ such that any two distinct faces sharing a vertex receive distinct colors; the **cyclic chromatic number** $\xi(T)$ is the minimum number of colors in a cyclic coloration of $T$.

1. **Affirmative Proof of Chen and Lawrencenko's Second Conjecture (Theorem 1 / Section 3 & Section 5)**:
   For every closed surface triangulation $T$ with Euler–Poincaré characteristic $\chi(T)$, let
   $$K_M := 18(1 + |\chi(T)|), \qquad C(M) := K_M^2 + 3 K_M.$$
   Splitting vertices into high-degree vertices $H(T) = \{v \in V(T) : d(v) > |V(T)| / 3\}$ (bounded via the handshaking identity $\sum_v d(v) = 3|F(T)| = 6(|V(T)| - \chi(T))$ by $|H(T)| \leq K_M$) and low-degree vertices, and greedily coloring faces with $\ge 2$, $= 1$, and $0$ vertices in $H(T)$ in order, yields
   $$\xi(T) \leq |V(T)| + C(M),$$
   both combinatorially and for topological triangulations `IsTriangulationOf M T` of any connected, closed 2-manifold $M$ (bridged via link homology and topological Euler characteristic in `TopologicalBridge.lean`). Furthermore, iterated stellar edge subdivisions show that $\xi(T_n) \ge d_0 + n$ with $|V(T_n)| = n_0 + n$, yielding the exact asymptotic equality $\limsup_{|V(T)| \to \infty} \xi(T)/|V(T)| = 1$ (Eq. (31)) over all triangulations of $M$.

2. **Disproof of Chen and Lawrencenko's First Conjecture (Theorem 2 / Section 4)**:
   For the Klein bottle $K = [0, 1]^2 / {\sim}$, `KleinBottleQuotient` is homeomorphic to `TauCeti.KleinBottle` (`KleinBottleQuotientHomeomorph`), and `kleinBottle8` satisfies $H_2(|\text{kleinBottle8}|; \mathbb{Z}) = 0$, so every topological Klein bottle triangulation (`IsKleinBottleTriangulation T`, i.e., finite with $|T| \simeq [0, 1]^2 / {\sim}$) satisfies the combinatorial Klein bottle conditions (closed surface triangulation, combinatorially non-orientable, $\chi = 0$). Since every such complex has $|E(S)| = 3|V(S)|$ and $|V(S)| \geq 7$, and every 7-vertex closed surface triangulation with $\chi = 0$ is combinatorially orientable (isomorphic to the unique 7-vertex toroidal triangulation $K_7$), we obtain $V_{\min}(K) = 8$. Cervone's 8-vertex, 16-face triangulation `kleinBottle8` (classified as `323-A`, Figure 1) has geometric realization homeomorphic to $[0, 1]^2 / {\sim}$, admits an explicit 9-coloring (`kleinBottle8Coloring`, Figure 2), and has every color class of size at most $2$ with the face $\{2, 3, 6\}$ meeting all 15 other faces, giving $16 \leq 1 + 2(k - 1)$ and thus $\xi(T) = 9 > 8 = V_{\min}(K)$.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2608_06863`) |
|:--- |:--- |:--- |
| Sections 1–3 | `Papers/arxiv_2608_06863/Defs.lean` | `Face2`, `IsCyclicColoration`, `cyclicChromaticNumber`, `faceDegree`, `highDegreeVertices`, `campbellKappa`, `campbellConstant`, `IsTriangulationOf`, `kleinSquareRel`, `KleinBottleQuotient`, `IsKleinBottleTriangulation`, `kleinBottleMinVertices`, `IsCombinatorialKleinBottleTriangulation`, `combinatorialKleinBottleMinVertices` |
| Sections 2, 3 & 5 | `Papers/arxiv_2608_06863/TopologicalBridge.lean` | `topEulerChar`, `isClosedSurfaceTriangulation_of_homeomorph_chartedSpace`, `isClosedSurfaceTriangulation_of_isTopologicalSurface`, `eulerChar_eq_topEulerChar_of_homeomorph`, `kleinBottleQuotientHomeomorph`, `isClosedSurfaceTriangulation_of_isKleinBottleTriangulation`, `exists_stellarEdgeSubdivide_iter` |
| Sections 3 & 5 (Conclusion) | `Papers/arxiv_2608_06863/SecondConjecture.lean` | `sum_faceDegree_eq_six_mul_sub_eulerChar`, `ncard_highDegreeVertices_le_campbellKappa`, `cyclicChromaticNumber_le_natCard_add_campbellBound` (Theorem 1), `cyclicChromaticNumber_le_natCard_add_campbellBound_of_chartedSpace`, `cyclicChromaticNumber_le_natCard_add_campbellBound_of_isTopologicalSurface`, `exists_const_cyclicChromaticNumber_le`, `limsup_le_one_of_eulerChar_eq`, `ManifoldTriangulation`, `limsup_cyclicChromaticNumber_div_eq_one` (Eq. (31)), `limsup_cyclicChromaticNumber_div_kleinBottle_eq_one` |
| Section 4 (`323-A`) | `Papers/arxiv_2608_06863/KleinBottleTriangulation.lean` | `kleinBottle8Faces`, `kleinBottle8`, `isClosedSurfaceTriangulation_kleinBottle8`, `eulerChar_kleinBottle8`, `not_isCombinatoriallyOrientable_kleinBottle8`, `isCombinatorialKleinBottleTriangulation_kleinBottle8` |
| Section 4 (Figure 1) | `Papers/arxiv_2608_06863/KleinBottleSquare.lean` | `kbTriVert`, `kbVertCoord`, `kbBary`, `kbTriSet`, `kbTriVec`, `kbTriVecRealization`, `kbTriVec_agree` |
| Section 4 (Figure 1) | `Papers/arxiv_2608_06863/KleinBottleRealization.lean` | `kleinBottle8RealizationHomeomorph`, `isKleinBottleTriangulation_kleinBottle8` |
| Section 4 | `Papers/arxiv_2608_06863/KleinBottleBridge.lean` | `ker_orderedBoundary_kleinBottle8_eq_zero`, `isZero_singularHomology_two_kleinBottle8`, `not_isCombinatoriallyOrientable_of_isKleinBottleTriangulation`, `IsKleinBottleTriangulation.toCombinatorial`, `isTriangulationOf_tauCetiKleinBottle_iff` |
| Section 4 (Figure 2, Theorem 2) | `Papers/arxiv_2608_06863/FirstConjecture.lean` | `seven_le_natCard_of_isClosedSurfaceTriangulation_eulerChar_zero`, `isCombinatoriallyOrientable_of_isClosedSurfaceTriangulation_seven`, `combinatorialKleinBottleMinVertices_eq_eight`, `kleinBottleMinVertices_eq_eight`, `kleinBottle8Coloring`, `cyclicChromaticNumber_kleinBottle8_eq_nine`, `exists_minimal_kleinBottleTriangulation_counterexample` (Theorem 2) |

## Formalization Notes

- **Section 5 Eq. (31) base-triangulation witness**: The general Section 5 limit-superior equality theorems (`limsup_cyclicChromaticNumber_div_eq_one` and `limsup_cyclicChromaticNumber_div_of_chartedSpace_eq_one` in `SecondConjecture.lean`) take an explicit base triangulation `(hK₀ : IsTriangulationOf M K₀)` (which supplies compactness of `M` and the starting complex for iterated stellar edge subdivisions, since Radó's triangulability theorem for arbitrary closed surfaces is not currently in `Mathlib`, `TauCeti`, or `PaperLib`). For the Klein bottle (`KleinBottleQuotient`), `limsup_cyclicChromaticNumber_div_kleinBottle_eq_one` discharges this witness unconditionally via `isKleinBottleTriangulation_kleinBottle8`.
- **Section 4 vertex-minimal lower bound**: Rather than importing Franklin's six-color theorem as an unproved assumption for the $7$-vertex exclusion in Section 4 (`TriangulationsV274.tex` lines 475–480), `FirstConjecture.lean` proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that every $7$-vertex closed surface triangulation with $\chi = 0$ is combinatorially orientable, and `KleinBottleBridge.lean` shows every topological Klein bottle triangulation has $H_2 = 0$ and is therefore combinatorially non-orientable.
