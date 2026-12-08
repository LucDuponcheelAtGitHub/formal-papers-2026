# Hamilton Decompositions of the Directed 5-Torus for Odd Modulus (`arXiv:2604.27140v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of SangHyun Park, *Hamilton decompositions of the directed 5-torus for odd modulus* (`arXiv:2604.27140v1`, `d5_odd.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Result

For every odd integer $m \ge 3$, the arc set of the directed 5-dimensional torus
$D_5(m) = \mathrm{Cay}((\mathbb{Z}_m)^5, \{e_0, e_1, e_2, e_3, e_4\})$
decomposes into five directed Hamilton cycles:

- `Papers.arxiv_2604_27140.colorDigraph_hamilton_decomposition` (explicit 5-color decomposition)
- `Papers.arxiv_2604_27140.hamilton_decomposition_directedTorus5` (Theorems `thm:intro-main` & `thm:main` on `directedTorus5 m`)
- `Papers.arxiv_2604_27140.hamilton_decomposition_directedTorus5_cayley` (Theorem `thm:main` on `Digraph.cayley (Multiplicative (Vertex m)) (multiplicativeTorusGenerators m)`)

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2604_27140/Defs.lean` | Sections 1–3, Appendix A (Table 2) | `directedTorus5`, `directedTorus5CayleyIso`, `RootFlat`, `qVec`, `zeroSet`, `lambda1Table`, `selectorP`, selector classification rules |
| `Papers/arxiv_2604_27140/ScheduleAndReturn.lean` | Sections 4, 6, 7 (preliminaries) | `directionSchedule`, `colorDigraph`, `layerMap`, `colorReturnMap`, `coordRot`, `normalizedReturnG`, Flight Lemmas A/B/C, `IsSingleCycle`, `inSectionSigma`, `IsFirstReturnToSigma` |
| `Papers/arxiv_2604_27140/MatchingAndReturn.lean` | Sections 2, 5, 6, 8 (`lem:m3certificate`), Appendices A–B | `return_criterion`, `exact_cover_certificate`, `exact_cover_appendix`, `matching_table_lemma`, `isSingleCycle_colorReturnMap_iff_normalizedReturnG`, `m3_finite_return_certificate` |
| `Papers/arxiv_2604_27140/NormalRowReturn.lean` | Section 7 (`lem:firstblock`, `lem:blockrecurrence`, `lem:normalrowsolved`, `lem:shortlastrow`) | `first_block_normal_row`, `normal_row_block_recurrence`, `normal_row_first_return`, `short_last_row_first_return` |
| `Papers/arxiv_2604_27140/LongWrapReturn.lean` | Section 7 (`lem:longwrapclosing`) | `long_wrap_initial`, `long_wrap_LW1`, `long_wrap_LW2`, `long_wrap_LW3`, `long_wrap_first_return` |
| `Papers/arxiv_2604_27140/MainResults.lean` | Sections 1, 7 (`lem:firstreturn`), 8 (`lem:PhiCycle`, `lem:total`, `lem:splice`, `lem:cycle`), 9 (`thm:main`) | `first_return_table`, `firstReturnPhi_isSingleCycle`, `sum_firstReturnTime`, `induced_map_splice`, `cycle_lemma_ge5`, `hamilton_decomposition_directedTorus5`, `hamilton_decomposition_directedTorus5_cayley` |
| `Papers/arxiv_2604_27140.lean` | Public umbrella | Re-exports all six submodules |

## Scope

All definitions, lemmas, finite certificates (Appendices A and B), and theorems in `d5_odd.tex` are formalized without `sorry`, external megatheorems, or open-conjecture assumptions, relying exclusively on standard Lean axioms. For `lem:exactcover`, `lem:exactcoverappendix`, `lem:matching`, and the Section 6 conjugacy reductions, the Lean statements drop the unused parity hypothesis and hold for every $m \ge 3$ (a strictly stronger statement than the odd-$m$ formulation).

## Source & Attribution

- **Title**: *Hamilton decompositions of the directed 5-torus for odd modulus*
- **Author(s)**: SangHyun Park
- **Copyright**: Copyright © 2026 SangHyun Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27140 (`arXiv:2604.27140v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: SangHyun Park, *Hamilton decompositions of the directed 5-torus for odd modulus* (`arXiv:2604.27140v1`, `d5_odd.tex`).

## Related formalizations

- **aria1th/Torus-Hamilton-Decomposition-Program (Lean 4 formalization by SangHyun Park)** ([https://github.com/aria1th/Torus-Hamilton-Decomposition-Program](https://github.com/aria1th/Torus-Hamilton-Decomposition-Program)) — Author's original Lean 4 formalization (D5Odd/ modules and D5_odd_shared_cayley_uniform) accompanying arXiv:2604.27140 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
