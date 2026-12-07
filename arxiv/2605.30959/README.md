# An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky, *An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap Problem* (`arXiv:2605.30959v1`, `Stick_Breaking.tex`).

## Source & Attribution

- **Title**: *An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap Problem*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30959 (`arXiv:2605.30959v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `Stick_Breaking.tex` are formalized unconditionally in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Canonical circle carrier**: Distinct sequence points live on Mathlib's `UnitAddCircle = ℝ ⧸ ℤ`, with cyclic separation in the epoch-counting argument reusing `ZMod.cyclicDist` and `ZMod.cyclicSpan` from `PaperLib.Data.ZMod.CyclicMetric`.
- **Main theorem (`thm:main`)**: Formalized in `EReal` (`limsup_ereal_blockRatio_ge`, handling both bounded and unbounded ratio sequences without real-valued `sInf ∅ = 0` truncation), in frequent-exceedance form (`frequently_lt_blockRatio`), and as a bounded real-valued `limsup` corollary (`limsup_real_blockRatio_ge`).
- **Concluding conjecture (`conj:r2`)**: Recorded as a `Prop` definition (`consecutiveGapTwoConjecture`) with a consistency check (`consecutiveGapTwoConjecture_implies_main_two`) rather than being assumed in any unconditional theorem.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_30959/Defs.lean` | Section 1 (`Stick_Breaking.tex:43–85`) | `icoRep`, `circleGap`, `blockSum`, `maxBlockSum`, `minBlockSum`, `blockRatio`, `maxBlockSum_add_const`, `minBlockSum_add_const`, `blockRatio_add_const` |
| `Papers/arxiv_2605_30959/IntervalRefinement.lean` | Section 2 (`Stick_Breaking.tex:119–152`) | `shiftedEndpoint`, `shiftedInterval`, `splitIdx`, `ancestorIdx`, `maxBlockSum_succ_le`, `merged_window_sum_le_maxBlockSum`, `minBlockSum_le_div`, `div_le_maxBlockSum`, `maxBlockSum_le_of_blockRatio_le` |
| `Papers/arxiv_2605_30959/ProtectedBlock.lean` | Section 3 (`Stick_Breaking.tex:154–281`) | `lowerBlockFactor`, `gapBoundFactor`, `releaseFactor`, `markedGapIdx`, `markedGap`, `markedInterval`, `marked_rblock_ge`, `marked_merged_window_le`, `markedGap_le`, `minBlockSum_le_of_first_marked_split`, `maxBlockSum_le_releaseFactor_of_first_marked_split` |
| `Papers/arxiv_2605_30959/EpochCounting.lean` | Section 4 (`Stick_Breaking.tex:282–389`) | `epochFastBound`, `epochConst`, `epochEnd`, `lt_epochEnd`, `maxBlockSum_epochEnd_le`, `lt_maxBlockSum_of_lt_epochEnd`, `epochEnd_le` |
| `Papers/arxiv_2605_30959/MainTheorem.lean` | Sections 1, 5, 6 (`Stick_Breaking.tex:90–114, 391–485`) | `frequently_lt_blockRatio`, `limsup_ereal_blockRatio_ge`, `limsup_real_blockRatio_ge`, `improved_lower_bound_eq`, `deBruijnErdos_lt_improved_bound`, `limsup_ereal_blockRatio_two_ge`, `consecutiveGapTwoConjecture`, `irrationalRotationSeq`, `reciprocalSeq` |
| `Papers/arxiv_2605_30959.lean` | Umbrella export | Re-exports all five modules above |

## Result Correspondence

- **Theorem 1.1 (`thm:main`)**: `limsup_ereal_blockRatio_ge`, `frequently_lt_blockRatio`, `limsup_real_blockRatio_ge`; strict improvement over de Bruijn–Erdős: `improved_lower_bound_eq`, `deBruijnErdos_lt_improved_bound`; `r = 2` bound `5 / 3`: `limsup_ereal_blockRatio_two_ge`, `frequently_lt_blockRatio_two`.
- **Lemma 2.1 (`lem:M-monotone`)**: `maxBlockSum_succ_le`, `maxBlockSum_le_of_le`, `maxBlockSum_antitoneOn`.
- **Equation `(2.1)` (`eq:M-upper-under-ratio`)**: `minBlockSum_le_div`, `div_le_maxBlockSum`, `maxBlockSum_le_of_blockRatio_le`, `tendsto_maxBlockSum_zero_of_eventually_blockRatio_le`.
- **Lemma 3.1 (`lem:protected-block`, `(3.1)`–`(3.4)`)**: `markedGap_le` (`(3.1)`), `maxBlockSum_le_releaseFactor_of_first_marked_split` (`(3.2)`), `marked_rblock_ge` (`(3.3)`), `marked_merged_window_le` (`(3.4)`).
- **Proposition 4.1 (`prop:epoch`)**: `epochEnd`, `epochConst`, `epochEnd_le`.
- **Conjecture 6.1 (`conj:r2`)**: `consecutiveGapTwoConjecture`, `consecutiveGapTwoConjecture_implies_main_two`.
- **Intended-domain witnesses**: `limsup_ereal_blockRatio_sqrtTwo` (Kronecker rotation by `√2`) and `limsup_ereal_blockRatio_reciprocalSeq` (convergent rational sequence `1 / (n + 2)`).
