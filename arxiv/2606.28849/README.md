# On the Monotonicity of Higher-Fold Representation Functions (`arXiv:2606.28849`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Csaba Sándor and Quan-Hui Yang, *On the Monotonicity of Higher-Fold Representation Functions* (`arXiv:2606.28849`, submitted 2026-06-27, updated 2026-06-30).

## Source & Attribution

- **Title**: On the Monotonicity of Higher-Fold Representation Functions
- **Authors**: Csaba Sándor, Quan-Hui Yang
- **Source**: `arXiv:2606.28849v1` ([https://arxiv.org/abs/2606.28849](https://arxiv.org/abs/2606.28849)), `arXiv math.NT (2026)`, submitted `2026-06-27`, updated `2026-06-30`, staged LaTeX source `CsabaYang-FinalVersion.tex`
- **Copyright**: Copyright © 2026 Csaba Sándor, Quan-Hui Yang (retained by the authors under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2606_28849.lean`, `Papers/arxiv_2606_28849/*.lean`, and `README.md`) is an AI-generated adaptation derived from `CsabaYang-FinalVersion.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Csaba Sándor, Quan-Hui Yang, or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every formalized declaration in both `PaperLib.Combinatorics.Additive.OrderedRep` and `Papers.arxiv_2606_28849` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external pillars, and no unproven conjectures.
- **Formalized mathematical content**: All definitions, recurrences, density bounds, asymptotic estimates, and main theorems proved in `CsabaYang-FinalVersion.tex` (`thm:main`, `thm:main2`, `lem:beta-rec`, `lem:alpha-rec`, `lem:beta-bound`, `lem:alpha-lower`, `lem:alpha-upper`, `lem:density`, `lem:convolution`, `lem:upper-elementary`, `eq:c-recurrence`, `eq:C`, `eq:beta-special`, `eq:diff-convolution`), together with the density bounds $\liminf_{n \to \infty} \mathcal{B}(n)/n = 2/3$ and $\limsup_{n \to \infty} \mathcal{B}(n)/n = 8/9$, the full-$\mathbb{N}$ natural-scale remark, and the paper's resolutions of Shallit's `Theorem C`, `Dombi's Conjecture`, and `Dombi's Problem`.
- **Reusable representation-function infrastructure**: General ordered $h$-fold representation counts `Set.orderedRep`, indicator generating series `Set.genSeries`, convolution and difference-convolution identities, complement cubic difference bounds, stars-and-bars formulas for $\mathbb{N}$, universal binomial/counting bounds, and cofinite two-fold monotonicity are developed in `PaperLib.Combinatorics.Additive.OrderedRep`.
- **Unformalized cited background and open research problems**: Historical background theorems cited from prior literature (`Theorem A` of Erdős–Sárközy–Sós on two-fold representation functions and `Theorem B` of Dombi via Rudin–Shapiro sequences, together with the numerical note $R_{A,3}(22)=78$, $R_{A,3}(23)=75$ on Dombi's set) and the open questions posed for further research (the question in `Remark 1.3` on $\mathbb{N} \setminus \{4^{n+2} : n \ge 0\}$, `Problem 1.4`, and `Problem 1.5`) are outside the scope of this formalization; note that the elementary cofinite sufficiency direction of `Theorem A` (`Set.strictMono_eventually_orderedRep_two_of_cofinite`), the failure of eventual two-fold monotonicity for $\mathcal{B}$ (`not_eventually_mono_orderedRep_baseFourSet_two`), and the explicit construction $\mathcal{C} = \mathbb{N} \setminus \{2^j : j \ge 10\}$ of `Remark 1.3` are proved directly.

## Formalization Notes

All theorems, lemmas, and corollaries proved in `CsabaYang-FinalVersion.tex` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive divergences from the source statements.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2606_28849`, re-exported by [`Papers/arxiv_2606_28849.lean`](Papers/arxiv_2606_28849/).

| Source Section | `CsabaYang-FinalVersion.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2606_28849` | Re-exports `Defs`, `Recurrences`, `ThreeFoldBounds`, `SparseComplement`, `MainTheorem` |
| Reusable ordered representation theory | Secs. 1 & 4 general lemmas | `PaperLib.Combinatorics.Additive.OrderedRep` | `Set.orderedRep`, `Set.orderedRep_add`, `Set.orderedRep_add_succ_sub`, `Set.orderedRep_strictMono_add`, `Set.genSeries`, `Set.coeff_genSeries_pow`, `Set.orderedRep_compl_three_succ_sub_ge`, `Set.orderedRep_univ`, `Set.sum_orderedRep_le_choose`, `Set.orderedRep_succ_le_choose`, `Set.pow_natCount_le_sum_orderedRep`, `Set.strictMono_eventually_orderedRep_two_of_cofinite` |
| Base-4 set $\mathcal{B}$, $\mathbb{Z}$-sequences, `eq:c-recurrence`, `eq:C`, `lem:density`, density limits | Secs. 1–2 & `lem:density` (lines 118–239, 427–441) | [`Defs.lean`](Papers/arxiv_2606_28849/Defs.lean) | `baseFourSet`, `baseFourSet_eq_iUnion`, `baseFourSet_compl_infinite`, `repB`, `diffB`, `cSeq`, `bSeq`, `aSeq`, `betaSeq`, `alphaSeq`, `cSeq_four_mul`–`cSeq_four_mul_add_three`, `polyP`, `genSeries_baseFourSet_eq`, `le_six_mul_baseFourSet_natCount`, `baseFourSet_natCount_ge_div_six`, `liminf_baseFourSet_natCount_div`, `limsup_baseFourSet_natCount_div`, `not_exists_tendsto_baseFourSet_natCount_div` |
| Two- and three-fold recurrences (`lem:beta-rec`, `lem:alpha-rec`) | Sec. 2 (lines 241–315) & Sec. 3 initial values | [`Recurrences.lean`](Papers/arxiv_2606_28849/Recurrences.lean) | `coeff_poly_mul_expand_four`, `genSeries_baseFourSet_sq`, `genSeries_baseFourSet_cube`, `bSeq_four_mul`–`bSeq_four_mul_add_three`, `betaSeq_four_mul`–`betaSeq_four_mul_add_three`, `aSeq_four_mul`–`aSeq_four_mul_add_three`, `alphaSeq_four_mul`–`alphaSeq_four_mul_add_three`, `betaSeq_zero`–`betaSeq_three`, `alphaSeq_zero`–`alphaSeq_seven` |
| Two- and three-fold bounds (`lem:beta-bound`, `lem:alpha-lower`, `lem:alpha-upper`) | Sec. 3 (lines 317–421) | [`ThreeFoldBounds.lean`](Papers/arxiv_2606_28849/ThreeFoldBounds.lean) | `betaSeq_three_mul_four_pow_sub_one`, `betaSeq_four_pow_sub_one`, `betaSeq_bounds`, `alphaSeq_pos_lt_78`, `alphaSeq_lower_initial`, `alphaSeq_lower_propagate`, `alphaSeq_ge_div_five_add_four`, `alphaSeq_pos`, `alphaSeq_le_three_mul_add_two` |
| Co-infinite density-1 construction (`thm:main2`, `Dombi's Problem`) | Sec. 1 (lines 154–184) & Sec. 4 (lines 543–637) | [`SparseComplement.lean`](Papers/arxiv_2606_28849/SparseComplement.lean) | `powTwoSparseSet`, `powTwoSparseCompl`, `powTwoSparseCompl_compl_infinite`, `tendsto_powTwoSparseCompl_natCount_div`, `strictMono_orderedRep_powTwoSparseCompl_three`, `strictMono_orderedRep_powTwoSparseCompl`, `exists_coinfinite_tendsto_density_one_strictMono_orderedRep`, `dombi_problemD_affirmative` |
| Convolution lift, `thm:main`, scale remark, and corollaries | Sec. 1 (lines 106–150) & Sec. 4 (lines 443–540) | [`MainTheorem.lean`](Papers/arxiv_2606_28849/MainTheorem.lean) | `repB_add`, `diffB_add`, `diffB_pos_of_lt`, `sum_repB_le_choose`, `repB_succ_le_choose`, `diffB_pos`, `strictMono_orderedRep_baseFourSet`, `exists_bounds_orderedRep_diff_baseFourSet_three`, `exists_bounds_orderedRep_diff_baseFourSet_ge_four`, `exists_bounds_orderedRep_diff_baseFourSet`, `orderedRep_univ_diff_asymp`, `shallit_theoremC`, `not_dombi_conjectureD`, `not_eventually_mono_orderedRep_baseFourSet_two`, `baseFourSet_separates_two_from_three`, `baseFourSet_and_powTwoSparseCompl_comparison` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Combinatorics.Additive.OrderedRep Papers.arxiv_2606_28849
lake exe runLinter --no-build PaperLib.Combinatorics.Additive.OrderedRep Papers.arxiv_2606_28849
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Combinatorics.Additive.OrderedRep
lake exe axioms --module Papers.arxiv_2606_28849
```
