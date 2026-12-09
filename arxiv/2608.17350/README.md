# A 15/31 Counterexample Family to the Albertson–Berman Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.17350v1` (*A 15/31 Counterexample Family to the Albertson--Berman Conjecture* by Heejae Jung).

## Source & Attribution

- **Title**: A 15/31 Counterexample Family to the Albertson–Berman Conjecture
- **Author**: Heejae Jung
- **Copyright**: Copyright © 2026 Heejae Jung (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.17350 (`arXiv:2608.17350v1`, `math.CO`, August 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an AI-generated formalization adapted from `arXiv:2608.17350v1`, translating and formalizing its mathematical definitions, constructions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and quantitative remarks in Sections 1–7 of `arXiv:2608.17350v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported `megatheorem`s, and zero unproven conjecture hypotheses. (Appendix A of the preprint describes an external Python verification script redundant to the symbolic proofs in Sections 2–6; all finite graph, rotation-system, path-witness, and degree certifications are proved directly in Lean.)

Planarity is modeled on canonical `SimpleGraph` carriers via topological planar drawings in `ℂ` (`SimpleGraph.IsTopologicallyPlanar`), combinatorial genus-zero rotation systems and sphere triangulations (`SimpleGraph.PlanarRotation`, `SimpleGraph.PlanarRotation.IsTriangularRotation`), and maximal planar graphs (`SimpleGraph.IsMaximalPlanarGraph`). The induced-forest number $a(G)$ is formalized as `SimpleGraph.inducedForestNum` in `PaperLib.Combinatorics.InducedForest`.

## Main Results

- **Main Theorem (`Papers.arxiv_2608_17350.exists_planar_counterexample_family`, `Papers.arxiv_2608_17350.abCounterexampleFamily_main`)**: For every integer $k \ge 2$, the explicit simple graph $M_k$ (`Papers.arxiv_2608_17350.abCounterexampleFamily k` on `Fin k × Fin 31`) is topologically planar and maximal planar (a sphere triangulation) with $|V(M_k)| = 31k$, $a(M_k) = 15k$, $a(M_k) / |V(M_k)| = 15 / 31$, and minimum degree $\delta(M_k) = 5$.
- **Disproof of the Albertson–Berman Conjecture (`Papers.arxiv_2608_17350.not_albertsonBermanConjecture`, `Papers.arxiv_2608_17350.not_albertsonBerman_minDegree_five`)**: Refutes `SimpleGraph.AlbertsonBermanConjecture`, including when restricted to simple planar graphs of minimum degree $5$, and establishes `SimpleGraph.planarInducedForestConstant ≤ 15 / 31` for $c = \inf a(G) / |V(G)|$.
- **Selected-Edge Transfer Law (`Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub`)**: For every finite simple graph $B$ and edge subset $Q \subseteq E(B)$, the gadget-substituted graph $X(B, Q)$ (`Papers.arxiv_2608_17350.abSelectedEdgeSub B Q`) satisfies $a(X(B, Q)) = 6|Q| + \beta(B, Q)$ and preserves topological planarity (`Papers.arxiv_2608_17350.isTopologicallyPlanar_abSelectedEdgeSub`), specializing at $Q = E(B)$ to $a(X(B, E(B))) = 6|E(B)| + \alpha(B)$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| General Induced Forests & Ratio | `PaperLib/Combinatorics/InducedForest/` | `IsInducedForest`, `inducedForestNum`, feedback-vertex-set duality, connected-intersection forest union, `AlbertsonBermanConjecture`, and `planarInducedForestConstant` |
| Section 2 opening & Figure 1 | `Papers/arxiv_2608_17350/Gadget.lean` | 14-vertex two-terminal gadget $X$, spherical rotation system, internal graph $J$, and 5-regular icosahedral graph $I$ |
| Section 2 | `Papers/arxiv_2608_17350/GadgetProfile.lean` | Icosahedral induced-edge lower bounds and symbolic terminal capacity profile $(6, 6, 6, 5)$ |
| Section 3 & Section 4 counts | `Papers/arxiv_2608_17350/Substitution.lean` | General selected-edge substitution $X(B, Q)$, orientation invariance, planarity preservation, selected-edge transfer law, full-edge specialization, and substituted bipyramid counts |
| Section 4 | `Papers/arxiv_2608_17350/Bipyramid.lean` | Pentagonal bipyramid $B = C_5 * \overline{K_2}$, decorated matching $Q = \{01, 23\}$, $\phi(S) \le 3$ obstruction, and general odd bipyramids $B_r = C_{2r+1} * \overline{K_2}$ |
| Section 5 & Ports | `Papers/arxiv_2608_17350/Seed.lean` | Explicit 31-vertex core $H$ and triangulated seed $T$, 58-face spherical rotation system, 15-vertex induced path witness, degree multiset $4^1 5^{17} 6^6 7^7$, and facial ports $P, R$ |
| Sections 3–5 Isomorphism Bridge | `Papers/arxiv_2608_17350/Bridge.lean` | Explicit canonical isomorphism `abSeedCoreGraph ≃g abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated` |
| Section 6 Sphere Splicing | `Papers/arxiv_2608_17350/AnnularSplice.lean` | Sphere rotation reflection and general 6-edge annular join preserving triangular `PlanarRotation`s |
| Sections 1, 6, 7 | `Papers/arxiv_2608_17350/AnnularFamily.lean` | Family $M_k$, sphere-triangulation topology, $a(M_k) = 15k$, $\delta(M_k) = 5$, full degree histogram and $\Delta(M_k) = 9$, $\kappa(M_k) = 3$ and separating triangle $P_1$, Main Theorem, and disproof of the Albertson–Berman conjecture |
| Paper Umbrella | `Papers/arxiv_2608_17350.lean` | Public re-export of all paper modules |

## Related formalizations

- [https://github.com/dcposch/albertson-berman-lean](https://github.com/dcposch/albertson-berman-lean) — Independent Lean 4 formalization referencing arXiv:2608.17350.
