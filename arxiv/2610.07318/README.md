# A Note on the List Chromatic Number of Two Matroids (`arXiv:2610.07318`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** A Note on the List Chromatic Number of Two Matroids
- **Author:** Bence Garami
- **Source:** `arXiv:2610.07318` (2026-10-05; `list_coloring.tex`)
- **Umbrella Module:** `Papers.arxiv_2610_07318` ([`Papers/arxiv-2610.07318.lean`](Papers/arxiv_2610_07318/))
- **Axioms:** standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero imported megatheorems.

## Formalization Notes

None.

All formalizable definitions, claims, propositions, theorems, corollaries, bounds, and open questions in compiled `list_coloring.tex` (`arXiv:2610.07318`, 2026-10-05) are mathematically sound and have been formalized without discrepancy under the paper's standing finiteness assumption (Section 1.3, "All matroids in the paper are finite"); Proposition 2.2 in fact holds and is formalized without finiteness.

## Source & Attribution

- **Title**: *A note on the list chromatic number of two matroids*
- **Author(s)**: Bence Garami
- **Copyright**: Copyright © 2026 Bence Garami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07318v1 (`arXiv:2610.07318v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, claims, propositions, theorems, corollaries, graphic–partition bounds, and open questions in the compiled LaTeX source `list_coloring.tex` (`arXiv:2610.07318`). All external theorems invoked in the paper's proofs—namely Galvin's list-coloring theorem for bipartite multigraphs, the unit-capacity reduction for finite colorable partition matroids, Bérczi–Schwarcz–Yamaguchi's unit-capacity reduction for finite colorable graphic matroids, minor/duality permanence of strong base orderability, non-base-orderability of `M(K₄)`, and the `k = 2` case of the Davies–McDiarmid theorem—are proved unconditionally from first principles under standard Lean axioms. Background theorems cited solely in introductory prose (such as Seymour's single-matroid theorem and the general-rank Davies–McDiarmid and Aharoni–Berger–Guo–Kotlar bounds) are not required by any proof and are not asserted as axioms.

## Structure and Section Mapping

### Supporting `PaperLib` Modules

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Combinatorics.MatroidColoring.ListColoring` | Single-matroid & common coloring/list coloring (`IsColoring`, `Colorable`, `chromaticNumber`, `IsChoosable`, `listChromaticNumber`, `CommonColorable`, `commonChromaticNumber`, `IsCommonChoosable`, `commonListChromaticNumber`), reductions (`IsReduction`), partition and unit-capacity partition matroids (`IsPartitionMatroid`, `IsUnitPartitionMatroid`), unit-capacity reduction theorem, and Galvin's theorem for unit-capacity partition matroids. |
| `PaperLib.Combinatorics.MatroidColoring.BaseOrderable` | Base-orderable and strongly base-orderable matroids (`IsBaseOrderable`, `IsStronglyBaseOrderable`), intersection fixation, isomorphism and direct-sum closure, unconditional duality and minor permanence, uniform and partition matroids, and non-base-orderability of `M(K₄)`. |
| `PaperLib.Combinatorics.MatroidColoring.GraphicReduction` | Cycle-matroid degeneracy, vertex-peeling edge assignment, Bérczi–Schwarcz–Yamaguchi's unit-capacity reduction theorem for finite colorable graphic matroids, and the graphic–partition common list-coloring bound `χ_ℓ(M₁, M₂) ≤ max (2 χ(M₁) - 1) χ(M₂) ≤ 2 χ(M₁, M₂) - 1`. |

### Paper Modules (`Papers/arxiv-2610.07318/`)

| Source Location | Module | Key Declarations (`Papers.arxiv_2610_07318`) |
|:--- |:--- |:--- |
| Section 1.2 & Section 2.1 (Theorem 1.1, Claim 2.1, Figure 1) & Section 2.2 (non-SBO of `M₁`) | `Papers.arxiv_2610_07318.K4Counterexample` | `k4_complementary_spanningTrees_iff`, `k4_complementary_isBase_iff`, `threeK4Graph`, `counterexampleGraphic`, `counterexamplePartition`, `not_isStronglyBaseOrderable_counterexampleGraphic`, `counterexample_commonChromaticNumber_eq_two`, `counterexample_commonListChromaticNumber_eq_three`, `exists_graphic_partition_commonChromaticNumber_two_commonListChromaticNumber_three` |
| Section 2.2 (Proposition 2.2, Corollary 2.3, `k = 2` Davies–McDiarmid) | `Papers.arxiv_2610_07318.StronglyBaseOrderable` | `stronglyBaseOrderable_exists_unitPartition_reduction`, `stronglyBaseOrderable_isCommonChoosable_two`, `stronglyBaseOrderable_commonListChromaticNumber_le_two`, `stronglyBaseOrderable_commonListChromaticNumber_eq_two`, `stronglyBaseOrderable_commonColorable_two_iff`, `stronglyBaseOrderable_commonChromaticNumber_le_two_iff`, `sbo_two_colorable_nonvacuity_witness` |
| Section 3 (Question 3.1, Question 3.2) | `Papers.arxiv_2610_07318.ConcludingQuestions` | `graphic_partition_commonListChromaticNumber_bounds`, `graphic_partition_bound_tight_at_two`, `AdditiveCommonListGapAt`, `AdditiveCommonListGapQuestion`, `PlusOneCommonListGapQuestion`, `one_le_of_additiveCommonListGapAt`, `additiveCommonListGapAt_zero_false`, `graphic_partition_additiveGap_at_two`, `StronglyBaseOrderableListColoringQuestion`, `stronglyBaseOrderableListColoringQuestion_at_le_two`, `stronglyBaseOrderableListColoringQuestion_of_unitPartition` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_07318'
```
