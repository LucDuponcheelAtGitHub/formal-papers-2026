# `arxiv-2609.24373` — How to Construct High Barrycades

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
formalization of:

> Jakub Binięda, Michał Dębski, Grzegorz Gutowski, and Mateusz Milewski, *How to Construct High
> Barrycades*, `arXiv:2609.24373` (dated 2026-09-21).

All paper-specific constructions, examples, simulated-annealing definitions, and main theorems reside
in `namespace Papers.arxiv_2609_24373` and build on the general barrycade, corral, brick-fence,
and balanced-partition library in `PaperLib.Combinatorics.Barrycade` (`namespace Combinatorics`).

## Formalization Notes

Source file: `main.tex` (Jakub Binięda, Michał Dębski, Grzegorz Gutowski, and Mateusz Milewski, *How to Construct High Barrycades*, `arXiv:2609.24373`, dated 2026-09-21).

None.

## Source & Attribution

- **Title**: *How to Construct High Barrycades*
- **Author(s)**: Jakub Binięda, Michał Dębski, Grzegorz Gutowski, Mateusz Milewski
- **Copyright**: \Copyright{Jakub Binięda, Michał Dębski, Grzegorz Gutowski, and Mateusz Milewski}
  (Copyright © 2026 the authors)
- **Source**: https://arxiv.org/abs/2609.24373 (`arXiv:2609.24373v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, counting lower bound, fence calculus invariant, explicit
construction, main theorem (`\label{thm:corral}` and `\label{thm:barrycade}`), open conjecture
statement (`CorralConjecture`, `BarrycadeConjecture`, `BalancedBarrycadeConjecture`,
`NakamigawaCorralConjecture`), concrete figure witness, simulated-annealing objective and move
characterization, height-`3` balanced-corral nonexistence theorem, and final-remarks order summary in
`main.tex` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Notes on non-TeX heuristic artifacts and external citations:
- The external GitHub dataset of simulated-annealing certificate tables for optimal orders
  $4 \le h \le 50$ and balanced orders $4 \le h \le 20$ (referenced via `[repo]` in Sections 4–5 and
  absent from the staged arXiv LaTeX archive) is not part of the staged source, while the
  simulated-annealing state space, fixed corral schedule, collision/balance objectives, and
  permutation-preserving local moves are formalized in full (`ExamplesAndHeuristic.lean`).
- Cited background theorems from earlier external papers (Nakamigawa 2015, Theorem 5; Dębski et
  al. 2026) are referenced only as motivation in Section 1; the optimal-to-general corral extension
  (`forall_order_hasBreakfreeCorral_of_optimal`) and height-`3` balanced-corral nonexistence
  (`not_hasBalancedBreakfreeCorral_three`) are proved directly under standard Lean axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Combinatorics.CorralConjecture` (`PaperLib.Combinatorics.Barrycade.Basic`),
  `Combinatorics.BarrycadeConjecture` (`PaperLib.Combinatorics.Barrycade.Basic`),
  `Combinatorics.BalancedBarrycadeConjecture` (`PaperLib.Combinatorics.Barrycade.Balanced`),
  `Combinatorics.NakamigawaCorralConjecture` (`PaperLib.Combinatorics.Barrycade.Balanced`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_24373.lean` | Public re-export umbrella for `Papers.arxiv_2609_24373`. |
| `PaperLib.Combinatorics.Barrycade.Basic` | Triangular width `barrycadeWidth`, `barrycadePartialSum`, `IsBreakfreeBarrycade`, `corralPartialSum`, `IsBreakfreeCorral`, counting lower bounds, small witnesses, `CorralConjecture`, `BarrycadeConjecture`. |
| `PaperLib.Combinatorics.Barrycade.Fence` | `BrickFence`, `intScanl`, `IsProperFence`, `IsBreakfree`, `IsSkewed`, `monoFence`, `shiftBy`, `rotate`, `safeShift`, `safeConcat`, `monoRangeFence`. |
| `PaperLib.Combinatorics.Barrycade.Completion` | `cyclicConcat`, `mergeAdjacentList`, `BrickFence.mergeAdjacent`, `listToPerm`, `BrickFence.toBreakfreeCorral`, `BrickFence.toBreakfreeBarrycade_of_sublist`. |
| `PaperLib.Combinatorics.Barrycade.Balanced` | Balanced barrycade sections `barrycadeSection`, `IsBalancedPerm`, `IsBalancedBarrycade`, `BalancedBarrycadeConjecture`, `corralBlock`, `IsWellDispersedCorralAt`, `IsBalancedCorral`, `NakamigawaCorralConjecture`, small balanced witnesses, and `not_hasBalancedBreakfreeCorral_three`. |
| `Papers.arxiv_2609_24373.CorralConstruction` | Section 2 base, rotating, order-`2 * h`, and padded corral fences, `thm_corral`, and optimal-order extension. |
| `Papers.arxiv_2609_24373.BarrycadeConstruction` | Section 3 raw base, removed row, base, rotating, order-`(2 * h + 2)`, merged, padded, and final barrycade fences, and `thm_barrycade`. |
| `Papers.arxiv_2609_24373.ExamplesAndHeuristic` | Figures 1–3, Figure 6, and Figure 8 concrete evaluations, Section 4 simulated annealing objectives and involutive moves, and Section 5 summary bounds. |

## Source Correspondence Table

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, width & breakfree barrycades (`lines 99–105`) | `Combinatorics.barrycadeWidth`, `Combinatorics.barrycadePartialSum`, `Combinatorics.IsBreakfreeBarrycade`, `Combinatorics.HasBreakfreeBarrycade`, `Combinatorics.mul_pred_le_barrycadeWidth_pred_of_isBreakfreeBarrycade`, `Combinatorics.mul_pred_le_barrycadeWidth_pred_iff`, `Combinatorics.two_mul_sub_two_le_of_isBreakfreeBarrycade` | Proper partial sums in $\{1, \ldots, w - 1\}$ and lower bound $n \ge 2h - 2$ for $n \ge 2$. |
| Section 1, `\label{fig:barrycade}` (`lines 114–126`) | `Papers.arxiv_2609_24373.exampleBarrycadeFour`, `Papers.arxiv_2609_24373.isBreakfreeBarrycade_exampleBarrycadeFour`, `Papers.arxiv_2609_24373.exampleBarrycadeFour_partialSums_surj`, `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_three_four`, `Combinatorics.not_hasBreakfreeBarrycade_three_three` | Optimal $h = 3, n = 4$ barrycade hitting all of $1\ldots 9$, and $h = 3, n = 3$ impossibility. |
| Section 1, breakfree corrals & bound (`lines 128–135`) | `Combinatorics.corralPartialSum`, `Combinatorics.IsBreakfreeCorral`, `Combinatorics.HasBreakfreeCorral`, `Combinatorics.mul_le_barrycadeWidth_of_isBreakfreeCorral`, `Combinatorics.mul_le_barrycadeWidth_iff`, `Combinatorics.two_mul_sub_one_le_of_isBreakfreeCorral`, `Combinatorics.not_hasBreakfreeCorral_two_two`, `Combinatorics.hasBreakfreeCorral_two_three` | Cyclic partial sums in `ZMod (barrycadeWidth n)` and lower bound $n \ge 2h - 1$ for $n \ge 1$. |
| Section 1, `\label{fig:corral}` (`lines 136–147`) | `Papers.arxiv_2609_24373.exampleCorralSix`, `Papers.arxiv_2609_24373.exampleCorralSixShifts`, `Papers.arxiv_2609_24373.isBreakfreeCorral_exampleCorralSix`, `Papers.arxiv_2609_24373.exampleCorralSix_partialSums_range`, `Papers.arxiv_2609_24373.hasBreakfreeCorral_three_six` | Explicit $h = 3, n = 6$ corral covering `ZMod 21 \ {4, 11, 18}`. |
| Section 1, `\label{cnj:barrycade}` (`lines 149–155`) | `Combinatorics.CorralConjecture`, `Combinatorics.BarrycadeConjecture` | Open existence conjectures formulated as `Prop` definitions. |
| Section 1, balanced barrycades & corrals (`lines 157–175`, `193–194`) | `Combinatorics.barrycadeSection`, `Combinatorics.IsBalancedPerm`, `Combinatorics.isBalancedPerm_iff_forall_mem`, `Combinatorics.IsBalancedBarrycade`, `Combinatorics.BalancedBarrycadeConjecture`, `Combinatorics.corralBlock`, `Combinatorics.IsWellDispersedCorralAt`, `Combinatorics.IsBalancedCorral`, `Combinatorics.HasBalancedBreakfreeCorral`, `Combinatorics.NakamigawaCorralConjecture`, `Papers.arxiv_2609_24373.forall_order_hasBreakfreeCorral_of_optimal` | Sections $I_j$, well-dispersed cyclic blocks of size $h$, and optimal-to-general corral extension. |
| Section 1.1, `\label{fig:mono_fence}` (`lines 197–264`) | `Combinatorics.BrickFence`, `Combinatorics.BrickFence.IsBreakfree`, `Combinatorics.BrickFence.IsLeftSkewed`, `Combinatorics.BrickFence.IsRightSkewed`, `Combinatorics.BrickFence.IsSkewed`, `Combinatorics.BrickFence.monoFence`, `Combinatorics.BrickFence.shiftBy`, `Combinatorics.BrickFence.rotate`, `Combinatorics.BrickFence.concat`, `Combinatorics.BrickFence.safeShift`, `Combinatorics.BrickFence.safeShift_unique`, `Combinatorics.BrickFence.safeConcat`, `Combinatorics.BrickFence.isBreakfree_monoFence`, `Combinatorics.BrickFence.isBreakfree_safeConcat`, `Papers.arxiv_2609_24373.isBreakfree_monoFence_seven_eight` | Brick fences, skewed boundaries, mono fences (`7`-height `8`-mono witness), and uniqueness/preservation of safe concatenation. |
| Section 2, `\label{fig:corral_final}` (`lines 265–376`) | `Papers.arxiv_2609_24373.corralBaseFence`, `Papers.arxiv_2609_24373.rowSum_corralBaseFence`, `Papers.arxiv_2609_24373.isProperFence_corralBaseFence`, `Papers.arxiv_2609_24373.isSkewed_corralBaseFence`, `Papers.arxiv_2609_24373.isBreakfree_corralBaseFence`, `Papers.arxiv_2609_24373.corralRotatingFence`, `Papers.arxiv_2609_24373.isRightSkewed_rotate_corralRotatingFence`, `Papers.arxiv_2609_24373.isBreakfree_corralRotatingFence`, `Papers.arxiv_2609_24373.corralOrderFence`, `Papers.arxiv_2609_24373.corralPaddedFence`, `Papers.arxiv_2609_24373.corralOrderFence_four_bricks` | Base fence, rotating fence, cyclic concatenation (`cyclicConcat`), padding fence, and Fig. 6 ($h = 4, n = 8$) bricks. |
| Sections 1 & 2, `\label{thm:corral}` (`lines 185–187`, `331–374`) | `Papers.arxiv_2609_24373.thm_corral`, `Papers.arxiv_2609_24373.hasBreakfreeCorral_two_mul` | Breakfree corral existence for all $h \ge 1$ and $n \ge 2h$. |
| Section 3, `\label{fig:barrycade_final}` (`lines 378–454`) | `Papers.arxiv_2609_24373.barrycadeRawBaseFence`, `Papers.arxiv_2609_24373.barrycadeRemovedRow`, `Papers.arxiv_2609_24373.barrycadeBaseFence`, `Papers.arxiv_2609_24373.rowSum_barrycadeBaseFence`, `Papers.arxiv_2609_24373.isProperFence_barrycadeBaseFence`, `Papers.arxiv_2609_24373.isSkewed_barrycadeBaseFence`, `Papers.arxiv_2609_24373.isBreakfree_barrycadeBaseFence`, `Papers.arxiv_2609_24373.barrycadeRotatingFence`, `Papers.arxiv_2609_24373.barrycadeFullOrderFence`, `Papers.arxiv_2609_24373.infix_barrycadeFullOrderFence`, `Papers.arxiv_2609_24373.barrycadeMergedFence`, `Papers.arxiv_2609_24373.barrycadePaddedFence`, `Papers.arxiv_2609_24373.barrycadeFinalFence`, `Papers.arxiv_2609_24373.barrycadeFinalFence_three_nine_bricks` | Raw $(h + 1)$-row fence, removal of $\{h, h + 3\}$, cyclic concatenation with $(h + 3)$-mono fence, adjacent merging of $\{r, 2h + 3 - r\}$, padding, aligned completion, and Fig. 8 ($h = 3, n = 9$) bricks. |
| Sections 1 & 3, `\label{thm:barrycade}` (`lines 189–191`, `423–452`) | `Papers.arxiv_2609_24373.thm_barrycade`, `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_two_mul_add_three` | Breakfree barrycade existence for all $h \ge 1$ and $n \ge 2h + 3$. |
| Sections 4 & 5, `\label{sec:final}` (`lines 456–488`) | `Papers.arxiv_2609_24373.saCorralShifts`, `Papers.arxiv_2609_24373.barrycadeCollisions`, `Papers.arxiv_2609_24373.barrycadeCollisions_eq_zero_iff`, `Papers.arxiv_2609_24373.corralCollisions`, `Papers.arxiv_2609_24373.corralCollisions_eq_zero_iff`, `Papers.arxiv_2609_24373.barrycadeBalanceDeficit`, `Papers.arxiv_2609_24373.barrycadeBalancedObjective_eq_zero_iff`, `Papers.arxiv_2609_24373.corralBalanceDeficit`, `Papers.arxiv_2609_24373.corralBalancedObjective_eq_zero_iff`, `Papers.arxiv_2609_24373.swapBrickMove`, `Papers.arxiv_2609_24373.reverseSegmentEquiv`, `Papers.arxiv_2609_24373.reverseSegmentMove`, `Combinatorics.hasBalancedBreakfreeBarrycade_two`, `Combinatorics.hasBalancedBreakfreeBarrycade_three`, `Combinatorics.hasBalancedBreakfreeCorral_one`, `Combinatorics.hasBalancedBreakfreeCorral_two`, `Combinatorics.not_hasBalancedBreakfreeCorral_three`, `Papers.arxiv_2609_24373.hasBreakfreeCorral_optimal_le_three`, `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_optimal_le_three` | Simulated-annealing collision and balance objectives, involutive swap/reversal moves, small optimal/balanced witnesses, and $h = 3$ balanced-corral impossibility. |
