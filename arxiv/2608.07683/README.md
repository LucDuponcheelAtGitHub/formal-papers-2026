# The Structure of Cycles in Projective Geometry over $\mathbb{F}_q$ (`arXiv:2608.07683`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the projective incidence complex,
cycle girth classification, support-controlled cones, coboundary expansion, gap stability, and
middle-degree optimal external fillings over $\mathbb{F}_q$.

## Source & Attribution

- **Title**: *The Structure of Cycles in Projective Geometry over $\mathbb{F}_q$*
- **Author(s)**: Ran J. Tessler, Elad Tzalik
- **Copyright**: Copyright © 2026 Ran J. Tessler, Elad Tzalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07683 (`arXiv:2608.07683v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All compiled definitions, observations, lemmas, propositions,
  corollaries, and theorems across Sections 1–4 of the staged source (`main.tex`, dated 2026-08-07: `intro.tex`, `preliminaries.tex`, `support.tex`, `stability.tex`, and the compiled part of `results_on_systole.tex`) are formalized in `namespace Papers.arxiv_2608_07683`. Commented-out draft passages (`% \appendix`, `% \input{systole}` in `main.tex` and commented lines 73–146 of `results_on_systole.tex`) are outside the compiled paper and excluded.
- **Open conjecture**: The middle-dimensional systole conjecture is formalized as an explicit `Prop` predicate (`MiddleDimensionalSystoleConjecture`), accompanied by the proved base case `middleDimensionalSystole_one` ($\mathrm{sys}_1(\mathbb{F}_q^2; K) = 2$).
- **Intended-domain witnesses**: Concrete non-degenerate instantiations are verified in `GapStability.lean` (`gap_stability_witness` at $q = 11$, $K = \mathbb{F}_3$, $d = 4$, $n = 6$), `LowDimCycles.lean` (`regulusCycle` in $\mathbb{F}_q^4$), and `ExternalFilling.lean` (`optimal_external_filling_witness` for $\mathbb{F}_3^2 \subset \mathbb{F}_3^3$ over $K = \mathbb{F}_2$).

## Module Overview

| Lean Module | Source Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_07683.lean` | Umbrella (`main.tex`) | Re-exports all 8 submodules of `Papers.arxiv_2608_07683` |
| `Papers/arxiv_2608_07683/Basic.lean` | `preliminaries.tex`, `intro.tex`, `stability.tex` | `qInt`, `qFact`, `univGrFinset`, `subFinset`, `supFinset`, `intervalFinset`, `Chain`, `Cochain`, `boundaryMap`, `boundaryMap_comp_boundaryMap`, `cycles`, `boundaries`, `Homology`, `coboundary`, `cocycles`, `coboundaries`, `Cohomology`, `coboundaryChain`, `restrictedCoboundary`, `subspaceChainIncl`, `chainMapEquiv`, `cycleGirth`, `coboundaryDist`, `coboundaryExpansion` |
| `Papers/arxiv_2608_07683/RelativeTwoCycle.lean` | `support.tex` | `quotGrEquiv`, `quotientLink`, `quotientLink_mem_cycles`, `quotientLink_ne_zero`, `sum_quotientLink_support_card`, `relative_two_cycle_bound`, `three_cycle_support_ge` |
| `Papers/arxiv_2608_07683/LowDimCycles.lean` | `support.tex` | `mem_cycles_one_iff`, `cycles_one_eq_bot_of_finrank_le_one`, `cycleGirth_one`, `cycles_two_eq_bot_of_finrank_le_two`, `mem_cycles_two_finrank_three_eq_smul_boundary`, `cycleGirth_two_finrank_three`, `two_mul_q_add_one_le_support_card_of_mem_cycles_two`, `regulusCycle`, `regulusCycle_mem_cycles`, `regulusCycle_support_card`, `cycleGirth_two_ge_four` |
| `Papers/arxiv_2608_07683/CycleGirth.lean` | `support.tex`, `intro.tex` | `cycle_support_ge_of_three_le`, `cycleGirth_ge_three`, `low_dimensional_cycles`, `cycleGirth_classification`, `cycleGirth_fin_classification`, `quotient_link_defect_identity`, `quotient_link_defect_bound`, `quotient_link_defect_card_le` |
| `Papers/arxiv_2608_07683/Cones.lean` | `stability.tex` (`\label{lem:incidence-commutator}`, Cone def.) | `incidence_commutator`, `odd_middle_cycle_filled`, `odd_dimensional_exactness`, `Cone`, `orderedBasisPrefix`, `coneRank`, `coneSubspace`, `orderedBasisConeMap`, `orderedBasisConeMap_support_le`, `orderedBasisConeMap_identity`, `orderedBasisCone`, `defaultCone`, `orderedBasisConeMap_mapEquiv`, `orthogonalGr`, `perpChainEquiv`, `perpChainEquiv_boundaryMap`, `homologyEquivCohomology`, `stdSymmBilinForm`, `homology_eq_zero_of_even_finrank_ne` |
| `Papers/arxiv_2608_07683/CoboundaryExpansion.lean` | `stability.tex` | `orderedBasisCochainContraction`, `cochain_contraction_zero`, `cochain_contraction_succ`, `coneBound`, `orderedBasisConeMap_support_card_le`, `coneBound_closed_form`, `grassmann_coboundary_expansion`, `grassmann_coboundary_expansion_coneBound`, `weighted_projective_lines_boundary_card_le`, `coboundaryExpansion_zero_three`, `coboundaryExpansion_one_three`, `coboundaryExpansion_two_three`, `three_dimensional_expansion`, `correcting_codimension_one_chain` |
| `Papers/arxiv_2608_07683/GapStability.lean` | `intro.tex`, `stability.tex` | `sliceSubspace`, `boundaryMap_sliceSubspace_support_card_le`, `star_card_lt_four_div_sq`, `exists_large_top_of_near_minimal`, `gap_stability`, `gap_stability_fin`, `gap_stability_witness` |
| `Papers/arxiv_2608_07683/ExternalFilling.lean` | `results_on_systole.tex`, `intro.tex` | `optimal_external_filling_le`, `optimal_external_filling_attained`, `optimal_external_filling`, `middleDimensionalSystole`, `middleDimensionalSystole_one`, `MiddleDimensionalSystoleConjecture`, `optimal_external_filling_witness` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_07683'
lake exe axioms --module 'Papers.arxiv_2608_07683'
```
