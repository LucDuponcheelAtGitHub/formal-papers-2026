# Cographs and Minimum Diamond-Generating Edge Sets in Boolean Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Mahesh Ramani
- **Source version:** `arXiv:2607.19048v1` (`diamond_arxiv_v1.tex`)
- **Lean toolchain:** Lean 4 (`v4.36.0`, `module` system), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
- **Umbrella import:** `Papers.arxiv_2607_19048`

## Formalization Notes

Target source: `diamond_arxiv_v1.tex` (`arXiv:2607.19048v1`).

None.

## Source & Attribution

- **Title**: *Cographs and Minimum Diamond-Generating Edge Sets in Boolean Lattices*
- **Author(s)**: Mahesh Ramani
- **Copyright**: Copyright © 2026 Mahesh Ramani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19048 (`arXiv:2607.19048`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Generalizations

This repository formalizes all definitions, lemmas, propositions, theorems, corollaries, and examples across Sections 1–7 of `arXiv:2607.19048v1`. Section 8 (*Further questions*) poses three open problems with no formal claims or proofs and is outside the scope of this formalization.

- **Main classification (`BooleanLattice.main_classification`):** Formally drops the nonempty hypothesis `[Nonempty X]` from the source statement so that parts (i)–(iii) hold for every finite type `X` (including empty `X`).
- **Counting bijection (`SimpleGraph.cographSeedEquiv`, `SimpleGraph.natCard_cographs_eq_natCard_minDiamondGenerating`):** Stated for every finite vertex type `X`, alongside explicit specializations to `Fin n`.

## Module Structure and Source Mapping

| Source section & labels | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §2 | `Papers/arxiv_2607_19048/CoverEdge.lean` | `BooleanLattice.CoverEdge`, `CoverEdge.equivCovBy`, `CoverEdge.equivHasseEdge`, `BooleanLattice.natCard_coverEdge`, `BooleanLattice.Diamond`, `BooleanLattice.diamondClosure`, `BooleanLattice.IsDiamondGenerating`, `BooleanLattice.coordProj`, `BooleanLattice.coordProj_diamondClosure_subset`, `BooleanLattice.IsDiamondGenerating.coordProj` |
| §3 & §6 | `Papers/arxiv_2607_19048/GraphSeed.lean` | `BooleanLattice.dir_ne_of_mem_diamondClosure`, `BooleanLattice.botStar`, `BooleanLattice.topStar`, `BooleanLattice.minSize_classification`, `BooleanLattice.IsMinDiamondGenerating`, `BooleanLattice.mem_base_iff_mem_base_of_isDiamondGenerating_of_ncard_eq`, `SimpleGraph.diamondSeed`, `SimpleGraph.existsUnique_simpleGraph_diamondSeed_eq`, `BooleanLattice.liftBotFace`, `BooleanLattice.liftTopFace`, `SimpleGraph.coordProj_diamondSeed`, `BooleanLattice.IsDiamondGenerating.diamondSeed_induce` |
| §4 | `PaperLib/Combinatorics/StructuralDecomposition/Twin.lean` | `SimpleGraph.IsFalseTwin`, `SimpleGraph.IsTrueTwin`, `SimpleGraph.AreTwins`, `SimpleGraph.HasTwinPair`, `SimpleGraph.IsCograph.hasTwinPair`, `SimpleGraph.isCograph_iff_forall_induce_hasTwinPair` |
| §1, §5–§7 | `Papers/arxiv_2607_19048/CographClassification.lean` | `SimpleGraph.isDiamondGenerating_diamondSeed_of_isCograph`, `SimpleGraph.exists_diamond_lowerHalf_eq_iff_isFalseTwin`, `SimpleGraph.exists_diamond_upperHalf_eq_iff_isTrueTwin`, `BooleanLattice.IsDiamondGenerating.hasTwinPair_of_nontrivial`, `SimpleGraph.isCograph_of_isDiamondGenerating_diamondSeed`, `SimpleGraph.diamondClosure_diamondSeed_pathGraph_four`, `BooleanLattice.main_classification`, `SimpleGraph.cographSeedEquiv`, `SimpleGraph.natCard_cographs_fin_eq_natCard_minDiamondGenerating` |

## Concrete Witnesses

`Papers/arxiv_2607_19048/CographClassification.lean` also verifies concrete witnesses in both directions:

- `(cycleGraph 4).diamondSeed` is a non-star minimum diamond-generating set (`SimpleGraph.isMinDiamondGenerating_diamondSeed_cycleGraph_four`).
- `(⊤ : SimpleGraph (Fin 3)).diamondSeed` (`topStar (Fin 3)`) is diamond-generating (`SimpleGraph.isDiamondGenerating_diamondSeed_top_fin_three`).
- `(pathGraph 4).diamondSeed` is diamond-closed (`diamondClosure` adds no edges) and fails to generate (`SimpleGraph.not_isDiamondGenerating_diamondSeed_pathGraph_four`), as does `(cycleGraph 5).diamondSeed` (`SimpleGraph.not_isDiamondGenerating_diamondSeed_cycleGraph_five`).
- `{CoverEdge.botEdge 0, CoverEdge.topEdge 1}` in `CoverEdge (Fin 2)` spans all coordinate directions with minimum cardinality `2` while failing to generate (`SimpleGraph.not_isDiamondGenerating_asymSeed_fin_two`), witnessing sharpness of the symmetry condition.
