# Formalization of `arXiv:2606.11139`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Zichao Dong, Minghui Ouyang, and Lan Wei, *"Sharp bounds on $k$-wise generalizations of oddtowns and eventowns"*.

## Formalization Notes

Notes on compiled-source statement discrepancies identified during formalization of Zichao Dong, Minghui Ouyang, and Lan Wei, *"Sharp bounds on $k$-wise generalizations of oddtowns and eventowns"* (`odd_even_town.tex`, `arXiv:2606.11139`, staged `2026-06-09`).

### 1. Statement Discrepancy in Theorem 3 ($k = 1$)

- **Source location**: `odd_even_town.tex`, lines 234–244 (Theorem 3) and line 276 (`arXiv:2606.11139v1`, staged `2026-06-09`).
- **Note**: Theorem 3 quantifies over every positive integer $k \in \mathbb{N}_+$ (`1 ≤ k`) and every $\boldsymbol{\alpha} \in \mathbb{F}_2^k$, and asserts that in the level-$0$ cases ($\mathrm{lv}(\boldsymbol{\alpha}) = 0$),
  $$f_{\boldsymbol{\alpha}}(n) = \begin{cases} 2^{\lfloor n/2 \rfloor} & \text{if } \boldsymbol{\alpha} = (0, \dots, 0), \\ 2^{\lfloor (n-1)/2 \rfloor} & \text{if } \boldsymbol{\alpha} = (1, \dots, 1). \end{cases}$$
  When $k = 1$, however, an $\boldsymbol{\alpha}$-town only constrains $1$-wise intersections (the sizes of the individual sets) and imposes no pairwise intersection constraint. Both vectors $\boldsymbol{\alpha} = (0)$ and $\boldsymbol{\alpha} = (1)$ in $\mathbb{F}_2^1$ have level $0$, and for every $n \ge 1$, the full families of even-sized subsets and odd-sized subsets of $[n]$ achieve $f_{(0)}(n) = f_{(1)}(n) = 2^{n-1}$, strictly exceeding $2^{\lfloor n/2 \rfloor}$ and $2^{\lfloor (n-1)/2 \rfloor}$ for all $n \ge 3$ and failing the stated asymptotic equivalences.
- **Counterexamples**: Formalized on `Papers.arxiv_2606_11139.IsAlphaTown`, `Papers.arxiv_2606_11139.townMax`, and `Papers.arxiv_2606_11139.canonicalLevel` in [Errata.lean](Papers/arxiv_2606_11139/Errata.lean) (using `Papers.arxiv_2606_11139.evenSubsetsFin` and `Papers.arxiv_2606_11139.oddSubsetsFin` from [ClassicalTowns.lean](Papers/arxiv_2606_11139/ClassicalTowns.lean)):
  - `Papers.arxiv_2606_11139.exists_isAlphaTown_fin_one_counterexample_families`
  - `Papers.arxiv_2606_11139.thm_main_k_one_zero_concrete_counterexample` (`townMax (0 : Fin 1 → ZMod 2) 3 = 4 ≠ 2`, `townMax (0 : Fin 1 → ZMod 2) 4 = 8 ≠ 4`)
  - `Papers.arxiv_2606_11139.thm_main_k_one_zero_forall_ge_three`, `Papers.arxiv_2606_11139.tendsto_townMax_fin_one_zero_div_atTop`, and `Papers.arxiv_2606_11139.thm_main_k_one_zero_not_isEquivalent`
  - `Papers.arxiv_2606_11139.thm_main_k_one_one_concrete_counterexample` (`townMax (fun _ : Fin 1 ↦ 1) 3 = 4 ≠ 2`)
  - `Papers.arxiv_2606_11139.thm_main_k_one_one_forall_ge_three`, `Papers.arxiv_2606_11139.tendsto_townMax_fin_one_one_div_atTop`, and `Papers.arxiv_2606_11139.thm_main_k_one_one_not_isEquivalent`
  - `Papers.arxiv_2606_11139.not_thm_main_without_two_le_k`
- **Formalized statement**: Restricting the level-$0$ clauses to $k \ge 2$ (and adding the $k = 1$ branch $f_{\boldsymbol{\alpha}}(n) = 2^{n-1}$ for $n \ge 1$) yields an exact and sharp theorem, formalized in `Papers.arxiv_2606_11139.thm_main_level_zero_repaired`, `Papers.arxiv_2606_11139.thm_main_level_zero_iff_two_le` ([Errata.lean](Papers/arxiv_2606_11139/Errata.lean)), `Papers.arxiv_2606_11139.thm_main_repaired`, and `Papers.arxiv_2606_11139.thm_main_all_k` ([MainTheorem.lean](Papers/arxiv_2606_11139/MainTheorem.lean)).

## Source & Attribution

- **Title**: *Sharp bounds on $k$-wise generalizations of oddtowns and eventowns*
- **Author(s)**: Zichao Dong, Minghui Ouyang, and Lan Wei
- **Source**: https://arxiv.org/abs/2606.11139 (`arXiv:2606.11139v1`, staged `2026-06-09` from `odd_even_town.tex`)
- **Copyright**: Copyright © 2026 Zichao Dong, Minghui Ouyang, and Lan Wei (retained under the Creative Commons license; no explicit copyright notice was embedded in the LaTeX source).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: The Lean 4 modules in `Papers/arxiv-2606.11139/` (plus `Papers/arxiv-2606.11139.lean`, and `README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement by the original authors is implied.

## Mathematical Scope

- **Full compiled-source coverage**: Covers all definitions, lemmas, propositions, corollaries, main theorems, the $k = 3$ illustration table, the optimal constant $C = 2^5 = 32$ for Wei–Zhang–Ge Problem VI.1, and the Section 6 modular generalizations (including proved $\Omega(n)$ and $O(n^2)$ bounds for the Johnston–O'Neill mod-$3$ target alongside formal `Prop` formulations of the three open asymptotic problems).
- **Formalization notes**: One statement discrepancy at $k = 1$ in Theorem 3 is documented with compiling counterexamples and amended statements in `## Formalization Notes` and [Errata.lean](Papers/arxiv_2606_11139/Errata.lean).

## Canonical Mathematical Carriers Reused

- Finite set families, intersections, unions, and powerset slices: `Mathlib.Data.Finset.Lattice.Fold`, `Mathlib.Data.Finset.Powerset`
- Binary and modular scalars ($\mathbb{F}_2 = \mathrm{ZMod}\ 2$, $\mathrm{ZMod}\ m$) and extended binomials (`Ring.choose` on $\mathbb{Z}$): `Mathlib.Algebra.Field.ZMod`, `Mathlib.RingTheory.Binomial`
- Linear independence, Euclidean duals, and self-orthogonal subspaces (`Submodule.IsSelfOrthogonal.two_mul_finrank_le_card`, `TauCeti.linearIndependent_of_dotProduct_diagonal`): `TauCeti.InformationTheory.Coding.EuclideanDual`
- Multicolor uniform hypergraph Ramsey theory (`Finset.exists_isHypergraphRamsey`, `Finset.isHypergraphRamsey_hypergraphRamsey`): `PaperLib.Combinatorics.Ramsey.HypergraphRamsey`
- Modular intersection polynomial bounds (`Finset.card_le_sum_choose_of_isModIntersectingOf`): `PaperLib.Combinatorics.SetFamily.LinearAlgebra`
- Asymptotic equivalence and Bachmann–Landau notation (`Asymptotics.IsEquivalent`, `=O[Filter.atTop]`): `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`

All paper-specific declarations live under `namespace Papers.arxiv_2606_11139`.

## Module Architecture & Source Correspondence

| Module | Source items (`odd_even_town.tex`) | Main Lean declarations (`namespace Papers.arxiv_2606_11139`) |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2606_11139/Basic.lean) | $\alpha$-towns, $f_\alpha(n)$, $\alpha$-villes, $g_\alpha(n)$, Partition–Sum Lemma (Lemma 7, Corollary 8), Section 6 $(m, \mathbf{I})$-families | `IsAlphaTown`, `townMax`, `IsAlphaTown.disjointSum`, `min_townMax_le_townMax_add`, `inf'_townMax_le_townMax_sum`, `IsAlphaVille`, `villeMax`, `villeMask`, `card_inter_union_compl_mod_two`, `IsModTown`, `modTownMax`, `IsModVille`, `modVilleMax` |
| [CanonicalVectors.lean](Papers/arxiv_2606_11139/CanonicalVectors.lean) | Canonical vectors $\gamma^i$, shift $\sigma$, Lemma 2, Corollary 5, Lemma 6, level, grade, $k = 3$ table | `extendedBinom`, `canonicalVec`, `truncVec`, `shiftSeq`, `shiftVec`, `linearIndependent_canonicalVec`, `canonicalBasis`, `canonicalBasis_repr_canonicalVec_two_mul`, `span_canonicalVec_top_even`, `shiftSeq_canonicalVec_two_mul`, `shiftSeq_canonicalVec_two_mul_add_one`, `canonicalCoeff`, `canonicalLevel`, `canonicalGrade`, `canonicalTable_finThree`, `card_filter_canonicalLevel_le` |
| [ClassicalTowns.lean](Papers/arxiv_2606_11139/ClassicalTowns.lean) | Classical oddtown (`Berlekamp`), eventown (`Berlekamp`–`Graver`), all-ones-town ($\mathcal{F}_1(m)$), exact $k = 1$ formulas | `indicatorZMod2`, `card_le_of_isOddtown`, `townMax_one_zero`, `card_le_two_pow_half_of_isEventown`, `evenPairFamily`, `townMax_zero_eq_two_pow_half`, `card_le_two_pow_pred_half_of_isAllOnesTown`, `allOnesFamily`, `townMax_one_eq_two_pow_pred_half`, `evenSubsetsFin`, `oddSubsetsFin`, `townMax_fin_one_zero`, `townMax_fin_one_one` |
| [LowerBounds.lean](Papers/arxiv_2606_11139/LowerBounds.lean) | Section 3: star families $\mathcal{F}_{2t}(m), \mathcal{F}_{2t+1}(m)$, Proposition 10, Theorem 9 | `SizedSubsets`, `starSet`, `canonicalStarFamily`, `canonicalComplStarFamily`, `padicValNat_factorial_lt`, `choose_sub_mod_two_of_pow_two_dvd`, `isAlphaTown_canonicalStarFamily`, `isAlphaTown_canonicalComplStarFamily`, `eventually_canonicalVec_lower_bound`, `townMax_lower_bound_grade_one`, `townMax_lower_bound_grade_two`, `townMax_lower_bound` |
| [UpperBounds.lean](Papers/arxiv_2606_11139/UpperBounds.lean) | Section 4: Replacement Lemma (Lemma 12), Case 1 & Case 2, Theorem 11 | `replacement_lemma`, `choose_card_le_of_special_one_zero`, `eventually_townMax_le_of_special_one_zero`, `townMax_upper_bound_grade_one`, `townMax_upper_bound_grade_two`, `townMax_upper_bound` |
| [AlphaVille.lean](Papers/arxiv_2606_11139/AlphaVille.lean) | Theorem 4 & Section 5: non-power-of-$2$ unboundedness & power-of-$2$ Ramsey boundedness | `exists_odd_choose_sub_of_not_pow_two`, `isAlphaVille_canonicalStarFamily_of_not_pow_two`, `eventually_villeMax_rpow_le_of_not_pow_two`, `villeMax_not_bddAbove_of_not_pow_two`, `card_sup_mod_two_eq_sum_inf'`, `vennCell`, `vennDepthCount`, `card_vennCell_mod_two_eq_vennDepthCount`, `fillerEmb`, `card_lt_hypergraphRamsey_of_isAlphaVille`, `villeMax_bddAbove_iff`, `villeMax_pnat_bddAbove_iff` |
| [Errata.lean](Papers/arxiv_2606_11139/Errata.lean) | $k = 1$ counterexamples and sharp $2 \le k$ repair for Theorem 3 | `exists_isAlphaTown_fin_one_counterexample_families`, `thm_main_k_one_zero_concrete_counterexample`, `thm_main_k_one_zero_not_isEquivalent`, `thm_main_k_one_one_concrete_counterexample`, `thm_main_k_one_one_not_isEquivalent`, `not_thm_main_without_two_le_k`, `thm_main_level_zero_repaired`, `thm_main_level_zero_iff_two_le` |
| [MainTheorem.lean](Papers/arxiv_2606_11139/MainTheorem.lean) | Theorem 3, optimal constant $C = 2^5 = 32$, Section 6 bounds & open problems | `townMax_isEquivalent_grade_one`, `townMax_isEquivalent_grade_two`, `townMax_isEquivalent_of_pos_level`, `thm_main_repaired`, `thm_main_all_k`, `isBigO_sqrt_iff_canonicalLevel_le_two`, `card_isBigO_sqrt_eq`, `card_isBigO_sqrt_le_thirtyTwo`, `card_isBigO_sqrt_eq_thirtyTwo`, `johnstonOneillMod3Target`, `modTownMax_johnstonOneill_le`, `modTownMax_johnstonOneill_linear_lower`, `PartialAlphaTownAsymptoticsProblem`, `UnboundedAlphaVilleAsymptoticsProblem`, `JohnstonOneillMod3AsymptoticsProblem` |

## Joint Intended-Domain Non-Vacuity & Sharpness Witnesses

- **$\alpha$-town & $\alpha$-ville realizations**: `exists_isAlphaTown_oddtown_fin_three` / `exists_not_isAlphaTown_oddtown_fin_three`, `exists_isAlphaVille_villeMask_fin_four` / `exists_not_isAlphaVille_villeMask_fin_four` (`Basic.lean`), and `isAlphaTown_canonicalStarFamily_four_two` / `not_isAlphaTown_canonicalStarFamily_five_two` (`LowerBounds.lean`, demonstrating sharpness of $2^t \mid m$).
- **Level-`2` main-theorem witnesses**: `thm_main_repaired_grade_one_witness` ($k = 4$, $\mathrm{lv} = 2$, $\mathrm{grd} = 1$, $f_\alpha(n) \sim \sqrt{2n}$) and `thm_main_repaired_grade_two_witness` ($k = 5$, $\mathrm{lv} = 2$, $\mathrm{grd} = 2$, $f_\alpha(n) \sim \sqrt{n}$) (`MainTheorem.lean`).
- **Truncation & $\alpha$-ville sharpness**: `canonicalLevel_trunc_sharp` (`CanonicalVectors.lean`, grade-2 truncation from `Fin 3` to `Fin 2`), `villeMax_villeMask_two_eq_two` vs. `isAlphaVille_canonicalStarFamily_three` (`AlphaVille.lean`), and `villeMax_bddAbove_fin_four_witnesses` (`MainTheorem.lean`).

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system PaperLib Papers`
- `lake exe axioms --module 'Papers.arxiv_2606_11139'`
