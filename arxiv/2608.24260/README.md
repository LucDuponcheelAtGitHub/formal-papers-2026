# Guillotine and Tiling Cofiniteness in Unary Picture Languages

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **arXiv:2608.24260**
(*Guillotine and Tiling Cofiniteness in Unary Picture Languages* by Pierluigi San Pietro,
Stefano Crespi Reghizzi, and Antonio Restivo), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Guillotine and Tiling Cofiniteness in Unary Picture Languages*
- **Author(s)**: Pierluigi San Pietro, Stefano Crespi Reghizzi, Antonio Restivo
- **Copyright**: Copyright © 2026 Pierluigi San Pietro, Stefano Crespi Reghizzi, Antonio Restivo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24260 (`arXiv:2608.24260v1`); DOI: https://doi.org/10.4204/EPTCS.451.19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

Unary rectangular pictures are represented canonically by their positive dimensions
`(h, w) : ℕ+ × ℕ+`. Tiling membership `F^{++}` (`tilingClosure F`) is defined via genuine
partitions `Tiling F h w` of the grid `rectCells h w` into pairwise disjoint rectangular
`PlacedTile` blocks with sizes in `F`. Guillotine membership `F^{⊖⦶+}` (`guillotineClosure F`)
is the inductive closure of `F` under horizontal and vertical composition.

The formalization reuses upstream declarations from `Mathlib` (`Mathlib.NumberTheory.FrobeniusNumber`,
`Mathlib.Order.WellQuasiOrder`, `Mathlib.RingTheory.RootsOfUnity.Complex`,
`Mathlib.Algebra.Group.Subsemigroup.Basic`, `Mathlib.Data.PNat.Basic`) and `TauCeti`
(`TauCeti.NumberTheory.FrobeniusNumber`).

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_24260.Defs` | `PlacedTile`, `Tiling`, `tilingClosure`, `guillotineClosure`, `IsAsymptoticallyCofinite` (Def. 1), `IsKlarnerSystem` (Def. 2), `klarnerPrimes`, `pnatSetGcd`, Lemma 1 (`lem:semigroup-cofinite`), Remark 2 |
| `Papers.arxiv_2608_24260.FiniteCase` | Section 3: Lemma 2 (`lem:Wh-cofinite`), Corollary 3 (`cor:Wh-cofinite`), Theorem 4 (`thm:guillotine-suff`), Lemma 5 (`lem:root-obstruction`), Theorem 6 (`thm:necessity`), Remark 1, Corollary 7 (`cor:unified`), symmetry & eventual equality |
| `Papers.arxiv_2608_24260.Klarner` | Section 4: Reid's finite-basis theorem for 2D Klarner systems, Proposition 8 (`prop:finite-klarner-reduction`), `Π(I^{⊖⦶+}) ⊆ I`, Theorem 9 (`thm:cofinite-arbitrary`), arbitrary-set symmetry |
| `Papers.arxiv_2608_24260.Examples` | Introduction counterexample `{(2, 3), (2, 5), (7, 3)}`, windmill separation witness `{(1, 5), (4, 2), (3, 3)}`, finite & infinite non-vacuity witnesses |
| `Papers.arxiv_2608_24260` | Top-level re-export umbrella |

## Correspondence with Source (`arXiv:2608.24260`)

Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in
`main.tex` is formalized in `namespace Papers.arxiv_2608_24260`:

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Introduction example (L177–184) | `introCounterexampleTiles`, `introCounterexample_gcd_heights_and_widths`, `introCounterexample_odd_height_width_dvd_three`, `introCounterexample_not_asymptoticallyCofinite` |
| Windmill separation & Figure 3 (L298–387) | `windmillTiles`, `windmillTiling`, `windmill_five_seven_mem_tilingClosure`, `windmill_five_seven_notMem_guillotineClosure`, `windmill_strict_inclusion` |
| Inclusion `F^{⊖⦶+} ⊆ F^{++}` (L418) | `guillotineClosure_subset_tilingClosure` |
| Definition 1: asymptotic cofiniteness (L421–427) | `IsAsymptoticallyCofinite` |
| Lemma 1 (`lem:semigroup-cofinite`, L440–444) | `addSubsemigroup_cofinite_iff_gcd_eq_one`, `closure_cofinite_iff_gcd_eq_one` |
| Lemma 2 (`lem:Wh-cofinite`, L484–488) | `exists_guillotineWidth_not_dvd` |
| Corollary 3 (`cor:Wh-cofinite`, L511–517) | `guillotineWidths_cofinite` |
| Theorem 4 (`thm:guillotine-suff`, L594–597) | `guillotineClosure_asymptoticallyCofinite_of_gcd` |
| Lemma 5 (`lem:root-obstruction`, L632–647) | `tiling_width_dvd_of_tileHeightsAvoid_empty`, `tiling_root_obstruction`, `root_obstruction_lemma` |
| Theorem 6 (`thm:necessity`, L775–783) | `gcd_conditions_of_tilingClosure_asymptoticallyCofinite`, `necessity_of_asymptoticallyCofinite` |
| Remark 1: guillotine induction (L809–826) | `guillotine_divisibility_obstruction` |
| Corollary 7 (`cor:unified`, L835–844) | `unified_characterization_finite` |
| Symmetry & eventual equality (L853–864) | `gcd_conditions_transpose_iff_finite`, `guillotineClosure_eq_tilingClosure_eventually` |
| Definition 2 (`def:Klarner`, L873–888) | `IsKlarnerSystem`, `IsCClosed`, `IsTClosed`, `klarnerPrimes`, `mem_klarnerPrimes_iff` |
| Finite-basis theorem for Klarner systems (L901–911) | `IsKlarnerSystem.finite_klarnerPrimes`, `IsKlarnerSystem.guillotineClosure_klarnerPrimes` |
| Proposition 8 (`prop:finite-klarner-reduction`, L914–928) | `finite_klarner_reduction` |
| Remark on `Π(S_C) ⊆ I` vs `Π(S_T) ⊄ I` (L936–943) | `klarnerPrimes_guillotineClosure_subset`, `windmill_five_seven_mem_klarnerPrimes_notMem` |
| Theorem 9 (`thm:cofinite-arbitrary`, L949–982) | `cofinite_arbitrary_characterization`, `gcd_conditions_transpose_iff` |
| Remark 2: finite gcd witness (L1096–1120) | `pnatSetGcd_eq_one_iff_exists_finite_subset` |

## Formalization Notes

- Several results are stated slightly more generally than in the paper without altering their
  mathematical content: Lemma 1 (`addSubsemigroup_cofinite_iff_gcd_eq_one`), Corollary 7
  (`unified_characterization_finite`), and Theorem 9 (`cofinite_arbitrary_characterization`)
  omit the nonemptiness hypothesis, since under the paper's convention `gcd(∅) = 0` all
  equivalent conditions are simultaneously false when the set is empty.
- No discrepancies or errors were found in the compiled source `arXiv:2608.24260`.
