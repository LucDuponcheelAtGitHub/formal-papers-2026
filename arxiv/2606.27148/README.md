# Hypercups: Flipping Cups With More Than Two Sides

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Micah Dykhuis, Lauren Keough, and Sydney Lipton
- **Source**: `arXiv:2606.27148v1` (*Hypercups: Flipping Cups With More Than Two Sides*)
- **Umbrella module**: `Papers.arxiv_2606_27148` (`Papers/arxiv_2606_27148.lean`)

## Formalization Notes

### 1. Typographical Inequality Direction in Table 1

- **Source location**: `arXiv:2606.27148v1` (`arXiv.tex`, lines 94–95, Table 1
  `\label{tab:minmoves2cups}`, Row 2 `$2m > n$`, Columns 1–2 `$n$ even, $m$ even` and
  `$n$ odd, $m$ odd`; referenced at line 150).
- **Note**: In the `$2m > n$` row of Table 1, both same-parity columns (`$n$ even,
  $m$ even` and `$n$ odd, $m$ odd`) list:
  - `$1$ if $m = n$`, and
  - `$3$ if $m > n$`.

  Under the paper's standing assumption $m \le n$ (`arXiv.tex`, line 110; see also $1 \le m \le n$
  on line 210), the condition $m > n$ is empty, leaving the solvable regime $\frac{n}{2} < m < n$
  with $n \equiv m \pmod{2}$ uncovered by the printed side-condition. For example, on the paper's
  own benchmark $(n, m, k) = (8, 6, 2)$ (`arXiv.tex`, lines 228–241), one has $1 \le 6 \le 8$,
  $2 \cdot 6 > 8$, and $8, 6$ both even, with minimum move count $M(8, 6, 2) = 3$, whereas neither
  $6 = 8$ nor $6 > 8$ holds. The intended condition matching Siu and Stewart (*Mathematics Today*,
  2010) and Theorem 2 is `$3$ if $m < n$`.
- **Lean witness**: `Hypercup.siuStewart_table_sign_discrepancy_8_6` in
  `Papers/arxiv_2606_27148/MainTheorems.lean` verifies on $(n, m, k) = (8, 6, 2)$ that
  $1 \le 6 \le 8$, $8 < 2 \cdot 6$, `Even 8`, `Even 6`, `IsSolvable 8 6 2`, and
  `minMoves 8 6 2 = 3`, while `¬ (6 = 8 ∨ 6 > 8)`.
- **Formalized statement**: `Hypercup.minMoves_two_same_parity_of_lt_two_mul` proves
  `minMoves n m 2 = 3` for all $1 \le m < n < 2m$ with $(n, m)$ both even or both odd, and
  `Hypercup.minMoves_two_eq_siuStewartMinMoves` proves that `minMoves n m 2` agrees with the
  complete six-case formula `Hypercup.siuStewartMinMoves n m` across all solvable parameters
  $1 \le m \le n$.

## Source & Attribution

- **Title**: *Hypercups: Flipping Cups With More Than Two Sides*
- **Author(s)**: Micah Dykhuis, Lauren Keough, Sydney Lipton
- **Copyright**: Copyright © 2026 Micah Dykhuis, Lauren Keough, Sydney Lipton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27148 (`arXiv:2606.27148v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete formalization of `arXiv:2606.27148v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or unproven
conjecture hypotheses are used, and all sections, lemmas, propositions, main theorems, worked
examples, and specializations to the $2$-hypercup table of Siu and Stewart are formalized.

Following standard conventions in the source text (which writes $n, m, k \in \mathbb{N}$ with
$m \le n$ and $k \ge 2$ while using "nonnegative integer" whenever $0$ is permitted, and explicitly
notes $1 \le m \le n$), positivity of the move size $1 \le m$ is made explicit alongside $m \le n$
and $2 \le k$ on main statements.

## Mathematical Overview

A $k$-hypercup ($k \ge 2$) has states in `ZMod k` (with canonical values $0, 1, \dots, k - 1$), and
rotating a hypercup increments its state by $1$ modulo $k$. In the $(n, m, k)$ hypercup problem,
$n$ hypercups start in state $0$ and each move rotates a subset `S : Finset (Fin n)` of cardinality
$m$, aiming to reach the target configuration `Hypercup.targetConfig n k` in which every hypercup
has state $k - 1$ (equivalently, `Hypercup.stateSum x = n * (k - 1)`).

The formalization establishes:

1. **Necessary and sufficient solvability condition** (`Hypercup.isSolvable_iff_gcd_dvd`):
   for $1 \le m \le n$ and $2 \le k$, the $(n, m, k)$ hypercup problem is solvable if and only if
   $\gcd(m, k) \mid n$.
2. **Exact minimum number of moves** (`Hypercup.minMoves_eq` and
   `Hypercup.isLeast_solvesIn_of_isLeast_divisibility_and_reset`): when solvable, the minimum move
   count is
   $$M(n, m, k) = \frac{n(k - 1) + j_\sigma k}{m},$$
   where $j_\sigma = \mathrm{optimalResets}\; n\; m\; k$ is the least natural number satisfying both
   `Hypercup.DivisibilityCondition` ($m \mid (n(k - 1) + j_\sigma k)$) and
   `Hypercup.ResetCondition` ($(k - 1) + k \lceil j_\sigma / n \rceil \le (n(k - 1) + j_\sigma k)/m$).
3. **Greedy synthesis via The Thirsty Algorithm** (`Hypercup.IsGreedyMoveSeq.solves_of_balanced`
   and `Hypercup.solves_thirstyMoves`): assigning balanced initial thirsts summing to
   $n(k - 1) + j_\sigma k$ and repeatedly rotating any $m$ hypercups of largest remaining thirst
   terminates in $(n(k - 1) + j_\sigma k) / m$ moves with all hypercups in state $k - 1$.
4. **Recovery of Siu and Stewart's $2$-hypercup results**
   (`Hypercup.isSolvable_two_iff_even_or_odd` and `Hypercup.minMoves_two_eq_siuStewartMinMoves`):
   specializing $k = 2$ yields both the parity solvability criterion ($n$ even or $m$ odd) and all
   six solvable branches of Siu and Stewart's minimum-move table.

## Module Structure and Source Mapping

| Module | Paper Section / Label | Key Lean Declarations |
|:--- |:--- |:--- |
| `Basic.lean` | Introductory 3-cup trick, definitions, divisibility/reset predicates, equal-block construction ($m \mid n$) | `Hypercup.rotateCup`, `Hypercup.targetConfig`, `Hypercup.applyMove`, `Hypercup.applyMoves`, `Hypercup.IsValidMoveSeq`, `Hypercup.stateSum`, `Hypercup.IsSolved`, `Hypercup.Solves`, `Hypercup.SolvesIn`, `Hypercup.IsSolvable`, `Hypercup.DivisibilityCondition`, `Hypercup.ResetCondition`, `Hypercup.applyMoves_losingCombo3_ne_zero`, `Hypercup.solves_groupSplitMoves` |
| `Necessity.lean` | State-sum invariant, forward solvability proposition, reset equations | `Hypercup.moveResets`, `Hypercup.seqMoveResets`, `Hypercup.totalResets`, `Hypercup.stateSum_applyMove_int`, `Hypercup.exists_stateSum_applyMove_sub`, `Hypercup.stateSum_applyMoves_zero_eq_sum`, `Hypercup.gcd_dvd_of_isSolvable`, `Hypercup.cupResets`, `Hypercup.exists_divisibility_and_reset_of_solvesIn`, `Hypercup.not_solvesIn_8_6_2_2` |
| `ThirstyAlgorithm.lean` | The Thirsty Algorithm and $(5, 3, 2)$ trace, algorithm correctness, Bézout existence of $j_\sigma$ | `Hypercup.IsBalancedThirst`, `Hypercup.initialResets`, `Hypercup.initialThirst`, `Hypercup.IsTopThirstySet`, `Hypercup.IsGreedyMoveSeq`, `Hypercup.IsThirstyRun`, `Hypercup.thirstyMoves`, `Hypercup.IsGreedyMoveSeq.solves_of_balanced`, `Hypercup.solves_thirstyMoves`, `Hypercup.solves_thirstyMoves_5_3_2`, `Hypercup.exists_divisibility_and_reset_of_gcd_dvd` |
| `MainTheorems.lean` | Main theorems, benchmarks $(12, 5, 2)$, $(8, 6, 2)$, $(5, 4, 7)$, $(5, 3, 2)$, and six-case $2$-hypercup table | `Hypercup.isSolvable_iff_gcd_dvd`, `Hypercup.isSolvable_two_iff_even_or_odd`, `Hypercup.optimalResets`, `Hypercup.minMoves`, `Hypercup.minMoves_eq`, `Hypercup.minMoves_eq_div_of_dvd`, `Hypercup.cupResets_eq_two_of_solves_5_4_7`, `Hypercup.siuStewartMinMoves`, `Hypercup.minMoves_two_eq_siuStewartMinMoves` |

## Source Notes

One typographical inequality reversal in Table 1 of
`arXiv:2606.27148v1` is documented in `## Formalization Notes`.
