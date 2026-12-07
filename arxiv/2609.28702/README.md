# There Are No Nontrivial Chordal Square-Complementary Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pierre Aboulker, Martin Milanič, Peter Muršič, and Miguel A. Pizaña**, *There are no nontrivial chordal square-complementary graphs* (`arXiv:2609.28702`, 2026).

All definitions, lemmas, and theorems of the compiled paper (`chordal-squco.tex`) are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems. All paper-specific declarations reside inside `namespace Papers.arxiv_2609_28702` and are stated on shared `Mathlib` and `PaperLib` `SimpleGraph` carriers.

## Source & Attribution

- **Title**: *There are no nontrivial chordal square-complementary graphs*
- **Author(s)**: Pierre Aboulker, Martin Milanič, Peter Muršič, Miguel A. Pizaña
- **Copyright**: Copyright © 2026 Pierre Aboulker, Martin Milanič, Peter Muršič, Miguel A. Pizaña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28702 (`arXiv:2609.28702v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Map

A simple graph $G$ is **square-complementary** (*squco*) if $G^2 \cong \overline{G}$ (equivalently, $G \cong \overline{G^2}$). Resolving Problems 5 and 6 of Milanič, Pedersen, Pellicer, and Verret (*Discrete Mathematics* **327**, 2014, 62–75), the paper establishes that no finite nontrivial squco graph contains comparable closed neighborhoods, simplicial vertices, chordal structure, or distance-hereditary structure, and gives a second geometric-separator proof of non-chordality via Chang–Nemhauser's radius–diameter inequality and Dirac's minimal-separator clique theorem.

| Module | Contents & Source Correspondence (`chordal-squco.tex`) |
|:--- |:--- |
| `Papers/arxiv_2609_28702/Defs.lean` | `IsSquco`, `isSquco_iff_iso_compl_graphPower`, `compl_graphPower_two_adj_iff`, `neighborSet_compl_graphPower_two`, `metricBall_two_subset_iff` (Section 2, lines 154–158); `IsMinimalNontrivialSquco` and `exists_minimalNontrivialSquco_induce` (Section 3, line 215); `not_isSquco_of_card_eq_two` (Section 3, line 259); `IsTrueDomPair`, `IsFalseDomPair`, `IsDomPair` (Section 3, lines 184–186); concrete nontrivial squco witness `isSquco_cycleGraph_seven` ($C_7$). |
| `Papers/arxiv_2609_28702/RadiusDiameter.lean` | Direct proofs of `IsSquco.connected`, `IsSquco.radius_eq_three`, `IsSquco.ediam_eq_three_or_four`, `IsSquco.diam_eq_three_or_four`, and `IsSquco.connected_radius_diam` (Theorem 2.1), plus witness checks on `cycleGraph 7`. |
| `Papers/arxiv_2609_28702/DominationTwins.lean` | Section 3: Lemma 3.1 (`\label{lem:notruedompairs}`: `IsDomPair.isFalseDomPair_compl_graphPower_two`, `IsSquco.not_isTrueDomPair`, `IsSquco.domPair_spec`); Theorem 3.2 (`\label{thm:notruetwins}`: `IsSquco.not_isDominated`, `IsSquco.not_areTrueTwins`, `IsSquco.not_isSimplicial`, `IsSquco.not_isPendant`, `IsSquco.not_isDominated_not_areTrueTwins_not_isSimplicial`); Theorem 3.3 (`\label{thm:nochordal}`: `IsSquco.not_isChordal`); twin-set preservation (`AreFalseTwins.compl_graphPower_two`, `IsSquco.twinSet_compl_graphPower_two_eq`); and Theorem 3.4 (`\label{thm:notwins}`: `IsMinimalNontrivialSquco.not_hasTwin`, `IsMinimalNontrivialSquco.not_hasTwinPair`, `IsSquco.not_isDistanceHereditary`). |
| `Papers/arxiv_2609_28702/AlternateProof.lean` | Section 4: bridges to `PaperLib.Combinatorics.SimpleGraph.ChordalMetric` for Theorem 4.1 (`\label{thm:chordal-radius-diameter}`: `chordal_two_mul_radius_sub_two_le_diam`), Lemma 4.2 (`\label{lem:minimal-separators}`: `isMinimalSeparator_iff_exists_two_components`), and Theorem 4.3 (`\label{thm:Dirac}`: `chordal_isClique_of_isMinimalSeparator`), together with the complete five-part separator-partition alternate proof `not_isChordal_of_isSquco_alt` (lines 300–368). |
| `Papers/arxiv_2609_28702.lean` | Top-level module re-exporting all four paper modules. |

Reusable general prerequisites on chordal graph metrics (`PaperLib/Combinatorics/SimpleGraph/ChordalMetric.lean`) and distance-hereditary graphs and twin pairs (`PaperLib/Combinatorics/SimpleGraph/DistanceHereditary.lean`) are proved in `PaperLib` under standard Lean axioms.
