# Uniquely 2-Colourable 4-Cycle Decompositions (`arXiv:2605.14804`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Andrea C. Burgess, David A. Pike, and Shahriyar
Pourakbar-Saffar, *Uniquely 2-colourable 4-cycle decompositions* (`arXiv:2605.14804`). Every
compiled definition, construction, remark, lemma, theorem, figure, and table in Sections 1–3 of
`U2C4CD_-_arXiv_submission.tex` is formalized and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 discusses open
research directions and poses no theorem statements.

## Source & Attribution

- **Title**: *Uniquely 2-colourable 4-cycle decompositions*
- **Author(s)**: Andrea C. Burgess, David A. Pike, Shahriyar Pourakbar-Saffar
- **Copyright**: Copyright © 2026 Andrea C. Burgess, David A. Pike, Shahriyar Pourakbar-Saffar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14804 (`arXiv:2605.14804v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Shared graph-theoretic notions extracted into `PaperLib`:
- `PaperLib.Combinatorics.SimpleGraph.DecompositionColoring`: weak `k`-colourings
  (`IsWeakDecompColoring`), balanced colourings (`IsBalancedDecompColoring`), weak chromaticity
  (`IsWeakDecompChromatic`), unique `k`-colourability (`IsUniquelyDecompColorable`), surjectivity
  and chromaticity (`IsUniquelyDecompColorable.surjective`,
  `not_isUniquelyDecompColorable_of_card_le`, `IsUniquelyDecompColorable.isWeakDecompChromatic`),
  and bipartite-pair `4`-cycle decompositions (`bipartitePairFourCycleDecomp`), built atop
  `PaperLib.Combinatorics.SimpleGraph.CycleDecomposition` and
  `PaperLib.Combinatorics.EdgeColoring.Factorization`.

Paper formalization in `Papers.arxiv_2605_14804` (entrypoint `Papers/arxiv_2605_14804.lean`):
1. `Papers/arxiv_2605_14804/Defs.lean`: alternating, super-alternating, partially alternating,
   and exclusively (partially) alternating `2`-colourings; ordered `4l`-vertex part `LPoint l`,
   cyclic successor `LPoint.succ`, `α`/`β`/`γ`-partitions and twin-pair counts, bipartite and
   multipartite graphs `BG`/`MG`, `alphaDecomp`/`betaDecomp`/`gammaDecomp`, and
   `AreHomochromatic`/`AreHeterochromatic`/`IsProtoAnchored`/`IsAnchored`.
2. `Papers/arxiv_2605_14804/BipartiteAlts.lean`: double-counting twin-pair lemma (`lem: a b TPT`),
   alt-colouring equivalences (`lem: a b g alt`), `4`-cycle decompositions and alt-colourability of
   `alphaDecomp`, `betaDecomp`, `gammaDecomp` (`rem: a b g alt`), exclusivising via
   `gammaDecomp` (`lem: g dec`), consequences `(I)`–`(III)`, and Figures 1–2 (`fig:Alt-colouring`,
   `fig:E-Alt-colouring`).
3. `Papers/arxiv_2605_14804/FlowerAnchoring.lean`: anchor existence (`L544`), singleton anchor
   criterion for unique `k`-colourability and `k = 2` (`L546`), general flower construction
   `flowerDecomp` / `flowerDecompIn` (`fd_r`), and Lemma `lem: flower form`.
4. `Papers/arxiv_2605_14804/FlowerTables.lean`: verified `4`-cycle decompositions and anchoring for
   Table 1 Rows 1–5 (`K_9` and `\overline{I_{t+4}}, \overline{I'_t}` for `t = 1..4`), Lemma
   `lem: flower form 1`, and key-cycle forcing (`row4_diff_forces_s`).
5. `Papers/arxiv_2605_14804/CocktailFlower.lean`: inductive `4`-cycle decomposition
   `cocktailDecomp t` for all `t ≥ 1` and Lemma `lem: flower form 2` for arbitrary `1`-factors of
   even complete graphs (`exists_anchored_decomp_cocktail`).
6. `Papers/arxiv_2605_14804/ExclusivelyAlt.lean`: multipartite patching `patchDecomp` (`Δ`),
   `abDecomp` (`lem: a b dec`), `k4448_exclusivelyPartiallyAlt`, uniform Theorem (`L512`),
   exclusiviser `exclusiviserDecomp` (`E_h`, `lem: ex dec`), and Theorem `thm: EA4CD`.
7. `Papers/arxiv_2605_14804/CompleteSystem.lean`: Section 1 `4`-cycle system admissibility
   (`n ≡ 1 (mod 8)`) and Theorem `thm: U24CS` (`u24csDecomp` on `K_{8h+1}` for `h ≥ 6`, and
   `exists_uniquely_two_colorable_four_cycle_system` / `_fin` / `_exact` for admissible `n ≥ 49`).
8. `Papers/arxiv_2605_14804/MainTheorems.lean`: Section 1 cocktail party admissibility
   (`n ≥ 2` even), unique-colourability chromaticity properties (`L175`), and Theorem `thm: U24CD`
   (`u24cdDecomp` on `K_{8h+2t} - I_{4h+t}`, and `exists_uniquely_two_colorable_cocktail_decomp`
   / `_fin` / `_exact` for even `n ≥ 50`).

## Main Results Mapping

| Source item | Primary Lean declaration(s) |
|:--- |:--- |
| Section 1 admissibility (`L166`) | `four_cycle_system_admissible_iff`, `four_cycle_system_iff_mod_eight`, `cocktail_four_cycle_admissible_arith`, `cocktail_four_cycle_decomp_of_isKFactor`, `cocktail_four_cycle_decomp_fin_iff` |
| Section 1 chromaticity (`L175`) | `cycle_decomp_uniquelyColorable_chromatic`, `cycle_decomp_not_uniquelyColorable_of_card_le` |
| Figure 1 (`fig:Alt-colouring`) | `fig1Decomp`, `isAltColoring_fig1AltColoring`, `isSuperAltColoring_fig1SuperAltColoring`, `exists_fig1_alt_and_superAlt` |
| Figure 2 (`fig:E-Alt-colouring`) | `fig2Decomp`, `isExclusivelyPartiallyAltColorable_fig2Decomp`, `isPartiallyAlt_and_not_alt_fig2Coloring`, `not_isExclusivelyAltColorable_fig2Decomp` |
| Theorem `thm: EA4CD` (`L352`) | `exclusivelyAlt_four_cycle_decomp`, `exists_exclusivelyAltColorable_fin`, `eaDecompUniform_isExclusivelyAltColorable` |
| Theorem `thm: U24CS` (`L363`) | `u24csDecomp_isUniquelyDecompColorable`, `exists_uniquely_two_colorable_four_cycle_system`, `exists_uniquely_two_colorable_four_cycle_system_fin`, `exists_uniquely_two_colorable_four_cycle_system_exact` |
| Theorem `thm: U24CD` (`L368`) | `u24cdDecomp_isUniquelyDecompColorable`, `exists_uniquely_two_colorable_cocktail_decomp`, `exists_uniquely_two_colorable_cocktail_decomp_fin`, `exists_uniquely_two_colorable_cocktail_decomp_exact` |
| Lemma `lem: a b TPT` (`L395`) | `alphaTwinCount_add_betaTwinCount` |
| Lemma `lem: a b g alt` (`L409`) | `lpoint_alt_tfae`, `lpoint_succ_ne_iff_preimage_trd`, `lpoint_gamma_monochromatic_of_alt` |
| Remark `rem: a b g alt` (`L437`) | `isHDecomposition_alphaDecomp`, `isHDecomposition_betaDecomp`, `isHDecomposition_gammaDecomp`, `isAltColoring_bgDecomps_mg`, `isSuperAltColoring_bgDecomps_mg` |
| Lemma `lem: g dec` (`L445`) | `gammaDecomp_alt_inr_of_inl`, `gammaDecomp_mg_isAltColoring_of_zero_alt` |
| Lemma `lem: ex dec` (`L461`) | `exclusiviser_isExclusivelyAltColorable` |
| Consequences `(I)`–`(III)` (`L480`–`L484`) | `alphaDecomp_isAlphaFree_inr_of_isBetaFree_inl`, `alphaDecomp_not_isBetaFree_of_not_isAlphaFree`, `alphaDecomp_betaTwinCount_pos_inl` (and `betaDecomp` counterparts) |
| Lemma `lem: a b dec` (`L488`) | `abDecomp_isExclusivelyPartiallyAltColorable` |
| Uniform Theorem (`L512`) & `K_{4,4,4,8}` (`L525`) | `exists_exclusivelyAltColorable_uniform`, `k4448_exclusivelyPartiallyAlt` |
| Section 3 anchoring (`L544`, `L546`) | `exists_isAnchored_iff_isWeakDecompColorable`, `isUniquelyDecompColorable_iff_isAnchored_singletons`, `isUniquelyDecompColorable_two_iff_isAnchored_singleton` |
| Lemma `lem: flower form` (`L556`) | `isHDecomposition_flowerDecomp`, `flowerDecomp_isProtoAnchored`, `flowerDecompIn_isProtoAnchored` |
| Lemma `lem: flower form 1` (`L579`) & Table 1 Row 1 | `k9Decomp_isAnchored`, `exists_anchored_decomp_K9`, `exists_anchored_decomp_K9_of_partition` |
| Table 1 Rows 2–5 (`L587`) & Lemma `lem: flower form 2` (`L1235`) | `row1Decomp_isAnchored`..`row4Decomp_isAnchored`, `cocktailDecomp_isAnchored`, `exists_anchored_decomp_cocktail` |

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with scoped `lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module`. See `## Formalization Notes`
for formalization notes (`None.`).
