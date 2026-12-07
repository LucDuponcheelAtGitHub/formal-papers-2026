# A tris of perfect matchings in bridgeless claw-free cubic graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean Paul Zerafa, *A tris of perfect matchings in bridgeless claw-free cubic graphs* (`arXiv:2609.28118`).

## Scope & Verification Status

All compiled definitions, constructions, lemmas, main theorem, and multigraph corollary in `Manuscript.tex` — together with the cited structural characterizations of Oum (2011) for simple bridgeless claw-free cubic graphs and Hakobyan--Mkrtchyan (2018) for digon smoothing in cubic multigraphs — are proved in Lean 4 solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2609_28118` and are built on canonical `Graph` (`Mathlib`/`TauCeti`/`PaperLib`) and `SimpleGraph` (`Mathlib`) carriers.

| Source (`Manuscript.tex`) | Lean Declaration | Module |
|---|---|---|
| Core definitions: cubic, bridgeless, claw-free, join, FR-triple (`L45-52, 72-73, 352`) | `IsCubic`, `IsBridgeless`, `IsClawFree`, `IsJoin`, `IsFRTriple`, `HasFRTriple`, `IsSimpleFRTriple`, `HasSimpleFRTriple` | `Defs.lean` |
| Introduction observation: 4-PM cover yields an FR-triple (`L79`) | `isFRTriple_of_four_perfectMatchings_cover` | `Main.lean` |
| 3-even-subgraph cover (Matthews / Jaeger 8-flow, `L86`) | `exists_three_even_cover`, `exists_three_joins_empty_inter` | `TriangleExpansion.lean` |
| Vertex-to-triangle expansion $G^{\triangle}$ (`L89, 100-183`, Fig. 1) | `triangleExpansion`, `extendJoinToMatching` | `Defs.lean`, `TriangleExpansion.lean` |
| **Lemma 1** (`lem:triangle-expansion`, `L88-90`) | `hasFRTriple_triangleExpansion` | `TriangleExpansion.lean` |
| Diamond, ring of diamonds, diamond replacement (`L209-290, 356, 365-415`, Figs. 2--5) | `diamondReplace`, `k4Graph`, `ringOfDiamonds` | `Constructions.lean` |
| **Lemma 2** (`lem:diamond`, `L293-295`) | `hasFRTriple_diamondReplace` | `Replacements.lean` |
| Oum (2011) classification of connected simple bridgeless claw-free cubic graphs (`L352-363`) | `oum_classification`, `DiamondGenerated` | `Main.lean`, `OumIso.lean`, `OumTriangle.lean`, `OumContraction.lean` |
| **Theorem 1** (`thm:claw-free-FR`, `L419-421`) | `hasFRTriple_of_simple_clawFree_cubic`, `hasSimpleFRTriple_of_clawFree_cubic` | `Main.lean` |
| Digon replacement & $K_2^3$ (`L417, 435-469`, Fig. 6) | `digonReplace`, `k2ThreeGraph` | `Constructions.lean` |
| **Lemma 3** (`lem:digon-replacement`, `L472-474`) | `hasFRTriple_digonReplace` | `Replacements.lean` |
| Hakobyan--Mkrtchyan digon-smoothing reduction (`L481-503`) | `digon_smoothing_reduction` | `DigonReduction.lean` |
| **Corollary** (`L497-499`, multigraph extension) | `hasFRTriple_of_clawFree_cubic` | `Main.lean` |

## Module Structure

- `Papers/arxiv_2609_28118.lean`: umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2609_28118/Defs.lean`: core graph predicates, isomorphism invariance, component reduction, `SimpleGraph` bridge, and triangle expansion `triangleExpansion`.
- `Papers/arxiv_2609_28118/Constructions.lean`: diamond and digon edge replacements (`diamondReplace`, `digonReplace`) and base graphs (`k4Graph`, `k2ThreeGraph`, `ringOfDiamonds`).
- `Papers/arxiv_2609_28118/TriangleExpansion.lean`: 3-even-subgraph cover via Jaeger's 8-flow theorem and proof of Lemma 1 (`hasFRTriple_triangleExpansion`).
- `Papers/arxiv_2609_28118/Replacements.lean`: proofs of Lemma 2 (`hasFRTriple_diamondReplace`), Lemma 3 (`hasFRTriple_digonReplace`), and FR-triples for `K₄`, `K₂³`, and rings of diamonds.
- `Papers/arxiv_2609_28118/OumIso.lean`: `DiamondGenerated`, simple-cubic neighborhood helpers, and isomorphism lemmas for `K₄`, rings of diamonds, and diamond replacements.
- `Papers/arxiv_2609_28118/OumTriangle.lean`: triangle-contraction proof that diamond-free connected simple bridgeless claw-free cubic graphs are triangle expansions.
- `Papers/arxiv_2609_28118/OumContraction.lean`: ring link-edge claw-freeness and diamond-contraction reduction (`diamond_contraction_reduction`).
- `Papers/arxiv_2609_28118/DigonReduction.lean`: digon-smoothing reduction for finite connected loopless bridgeless claw-free cubic multigraphs (`digon_smoothing_reduction`).
- `Papers/arxiv_2609_28118/Main.lean`: Oum's classification (`oum_classification`), Theorem 1 (`hasFRTriple_of_simple_clawFree_cubic`, `hasSimpleFRTriple_of_clawFree_cubic`), multigraph Corollary (`hasFRTriple_of_clawFree_cubic`), 4-perfect-matching cover remark, and concrete non-vacuity witnesses (`witness_k4_simpleGraph`, `witness_k2Three_multigraph`).

## Source & Attribution

- **Title**: *A tris of perfect matchings in bridgeless claw-free cubic graphs*
- **Author(s)**: Jean Paul Zerafa
- **Copyright**: Copyright © 2026 Jean Paul Zerafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28118 (`arXiv:2609.28118v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
