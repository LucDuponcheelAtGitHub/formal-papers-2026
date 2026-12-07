# Formalization of *A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the weak solution of Inverse Treblecross, reduction lemmas, parity classification, open conjectures, and circular-board extension from Kai Liang and Muxi Li, *A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`). All definitions, theorems, refinements, and proofs in this directory sit inside `namespace Papers.arxiv_2604_16759` and compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero conjecture axioms.

## Source & Attribution

- **Title**: *A Weak Solution of Inverse Treblecross*
- **Author(s)**: Kai Liang, Muxi Li
- **Copyright**: Copyright © 2026 Kai Liang, Muxi Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16759 (`arXiv:2604.16759v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalization of Kai Liang and Muxi Li, *A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`, updated 2026-10-20) surfaced three repairable boundary clarifications in the compiled LaTeX source (note that `v2` resolved the `v1` boundary gaps in Proposition `prop:chi` and Lemma `lem:Rs_reduce`). In each case below, the Lean 4 formalization commits an explicit counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp amended statement, and proves all downstream theorems of the paper.

### 1. Section 3 Remark on Single Positions (`reduce.tex:30-32`, `arXiv:2604.16759v2`)

- **Compiled statement**: Asserts that a board position is single (matches none of the reduction patterns of Lemma `redrule`, `reduce.tex:7-16`) if and only if it contains no contiguous subsequence $XX$ or $X1X$.
- **Note**: On the valid two-cell terminal board `[X X]` (`[true, true]`), the subsequence $XX$ occurs, yet none of the six reduction templates (`[X 1 X w]`, `[w X 1 X]`, `[w X 1 X v]`, `[X X 1 w]`, `[w 1 X X]`, `[w 1 X X 1 v]`) match because all six require length at least $3$.
- **Formalized counterexample**: `Papers.arxiv_2604_16759.single_remark_XX_counterexample` in `Papers/arxiv_2604_16759/SingleAndExtraReductions.lean`.
- **Formalization**: `Papers.arxiv_2604_16759.isSingle_iff_not_containsXXOrX1X` proves the characterization for every valid board `w ≠ [true, true]`.

### 2. Theorem `thm:reduction_mechanism` (`mainthm.tex:361-369`, `arXiv:2604.16759v2`)

- **Compiled statement**: Item (1) asserts that for any non-terminal regular position $[w] \in R_s$ and any legal move $[w] \mapsto [w']$, the responding player has a legal reply $[w'] \mapsto \bigoplus_j [v_j]$ decomposing into a disjunctive sum of regular positions with $\prod_j s_j = s$.
- **Note**: Near-terminal non-terminal positions in $R_{-1}$ can step directly to terminal positions with no legal replies: for instance, $[1] \in R_{-1}^{(0)}$ has the legal move $[1] \mapsto [X]$, leaving `IsEmpty (LegalMove [true])` (similarly $[X 1] \in R_{-1}^*$ steps to terminal $[X X]$, and $[X 2] \in R_{-1}^{(1)}$ steps to terminal $[X X 1]$ or $[X 1 X]$). In the proof (`mainthm.tex:374-377`), applying proactive reduction (2) to a reduced component of sign $-s$ requires a non-terminal component, which is guaranteed when $s = 1$ (since $\prod_j s_j = -1$ forces a component of sign $-1$) but can fail when $s = -1$ and every reduced component is terminal (`[0]` or `[X]`).
- **Formalized counterexample**: `Papers.arxiv_2604_16759.thm_reduction_mechanism_counterexample` in `Papers/arxiv_2604_16759/MainTheorem.lean`.
- **Formalization**: `Papers.arxiv_2604_16759.thm_reduction_mechanism_reactive` and `Papers.arxiv_2604_16759.thm_reduction_mechanism` prove the sharp dichotomy: every legal move $[w] \mapsto [w']$ from $w \in R_s$ either directly reduces $w'$ to a sum of strictly smaller regular positions with product parity $-s$, or admits a legal reply $[w'] \mapsto [v]$ reducing $v$ to a sum of strictly smaller regular positions with product parity $s$. This dichotomy yields `thm:main_SG` and `thm:intro` directly by strong induction.

### 3. Conjecture `conj:preperiod` (`openprob_new.tex:63-70`, `arXiv:2604.16759v2`)

- **Compiled statement**: Asserts that for any fixed $a$, the Sprague–Grundy sequence of $[a X b]$ in $b$ is eventually periodic with period $10$, and that there is a minimal preperiod $b_a$ such that for all $b > b_a$, $\mathcal{G}([a X (b+5)]) = \mathcal{G}([a X b]) \oplus 1$, conjecturing $b_a = 5$ for $a \in \{1, 4\}$ and $b_a = 0$ otherwise.
- **Note**: Under the strict condition $b > b_a$, the value $b_a = 5$ at $a = 1$ (and likewise at $a = 4$) cannot be minimal: $\mathcal{G}([1 X 5]) = 2$ and $\mathcal{G}([1 X 10]) = 3 = 2 \oplus 1$ already satisfy the half-period shift law at $b = 5$, so any shift law holding for all $b > 5$ already holds for all $b > 4$. Meanwhile, $\mathcal{G}([1 X 4]) = 1$ and $\mathcal{G}([1 X 9]) = 3 \neq 1 \oplus 1$, so $4$ is a sharp lower bound for $a = 1$ under strict $>$. Conversely, weakening $b > b_a$ to $b \ge b_a$ would fail at $a = 6, b = 0$, since $b_6 = 0$ yet $\mathcal{G}([6 X 0]) = 0$ and $\mathcal{G}([6 X 5]) = 3 \neq 0 \oplus 1$.
- **Formalized counterexample**: `Papers.arxiv_2604_16759.conjPreperiod_literal_minimality_counterexample` (supported by `sgValue_singleX_1_5`, `sgValue_singleX_1_9`, `sgValue_singleX_1_10`, `sgValue_singleX_6_0`, `sgValue_singleX_6_5`, `conjPreperiod_four_fails`, `conjPreperiod_six_zero_fails`, and `conjPreperiod_one_lower_bound`) in `Papers/arxiv_2604_16759/OpenProblems.lean`.
- **Formalization**: `Papers.arxiv_2604_16759.conjPreperiodMinBound` (`4` for $a \in \{1, 4\}$ and `0` otherwise) and `Papers.arxiv_2604_16759.ConjPreperiodSharp` formalize the sharp minimal-preperiod conjecture via `IsLeast`, while `ConjPreperiod` retains the compiled bound `conjPreperiodBound` (`5` for $a \in \{1, 4\}$ and `0` otherwise) without the conflicting minimality assertion; `conjPreperiodSharp_implies_conjPreperiod` and `conjPreperiodSharp_period_ten` derive `ConjPreperiod` and eventual period $10$ from `ConjPreperiodSharp`.

## Conditional Hypotheses

All open conjectures from Section 5 (`openprob_new.tex`) are formalized strictly as named `Prop` predicates (with zero conjecture axioms):
- `ConjCover`, `ConjCoverGeTwo`: single-piece completeness of regular positions (`conj:cover`); `conjCover_implies_geTwo` and `conjCover_iff_inclusion` take `ConjCover` as an explicit hypothesis.
- `ConjPreperiod`, `ConjPreperiodSharp`: asymptotic half-period shift and sharp minimal preperiod (`conj:preperiod`); `conjPreperiod_period_ten`, `conjPreperiodSharp_implies_conjPreperiod`, and `conjPreperiodSharp_period_ten` take them as explicit hypotheses.
- `ConjKOdd`: generalized odd $k$-cross empty-board recurrence (`conj:k_odd`), unconditionally verified at $m = 1$ (`conjKOdd_one`).

## Scope & Summary

- **Main Theorem (`intro.tex`, `mainthm.tex`)**: Formalizes both `thm_main_SG` ($\mathcal{G}([w]) = (1 - s)/2$ for all regular positions $w \in R_s$, $s \in \{1, -1\}$) and Theorem `thm:intro` (`thm_main_SG_emptyBoard`, `intro_main_theorem`): $\mathcal{G}([n]) = 0$ (second-player win) iff $n \equiv 0, 2, 3, 6, 9 \pmod{10}$, and $\mathcal{G}([n]) = 1$ iff $n \equiv 1, 4, 5, 7, 8 \pmod{10}$.
- **Canonical Combinatorial Game Model**: Built directly on `SetTheory.PGame`, `PGame.IsImpartial`, `PGame.IsShort`, `PGame.grundy`, `PGame.Relabelling`, and `PGame.Equiv` (`PaperLib.SetTheory.Game.Impartial`), plus `ZMod 10` (`Mathlib.Data.ZMod.Basic`).
- **Formalization notes**: Three boundary clarifications in `arXiv:2604.16759v2` are documented in [Formalization Notes](#formalization-notes), accompanied by explicit standard-Lean-axiom counterexample theorems and sharp amended statements establishing every downstream result of the paper.
- **Open Conjectures (`openprob_new.tex`)**: Stated cleanly as named `Prop` predicates (`ConjCover`, `ConjCoverGeTwo`, `ConjPreperiod`, `ConjPreperiodSharp`, `ConjKOdd`) alongside verified evaluations and consequences (`not_isRegular_cover_exceptions`, `inRegular_singleX_1_0`, `sgValue_singleX_1_1`, `sgValue_singleX_1_4`, `sgValue_singleX_4_1`, `sgValue_singleX_4_4`, `sgValue_singleX_1_5`, `sgValue_singleX_1_9`, `sgValue_singleX_1_10`, `sgValue_singleX_6_0`, `sgValue_singleX_6_5`, `cover_exceptions_backward`, `conjCover_iff_inclusion`, `conjCover_implies_geTwo`, `conjPreperiod_literal_minimality_counterexample`, `conjPreperiod_period_ten`, `conjPreperiodSharp_implies_conjPreperiod`, `conjPreperiodSharp_period_ten`, `conjKOdd_one`, `kCrossSgValue_emptyBoard_lt`).
- **Circular Boards (`openprob_new.tex`)**: Defines cyclic Inverse Treblecross (`CircHasThreeInARow`, `treblecrossCircGame`, `circSgValue`), proves rotation/reflection invariances, circular-to-linear reductions (`circRelabelling1XX1`, `circRelabellingX1XX1`), even-length antipodal mirroring (`circSgValue_emptyBoard_even`), and Proposition `prop:circle` (`circular_chessboards_proposition`).
- **Diagrams**: `figure_chi.tex` and `figure_lemma.tex` are pure visual TikZ illustrations of $\chi_1, \chi_2$ and Lemma 4.1 (`lem:alpha`) with no additional mathematical claims.

## Module Layout

- [`Defs.lean`](Papers/arxiv_2604_16759/Defs.lean): Linear boards (`Board`, `emptyBoard`, `singleX`, `betweenX`), `HasKInARow`, `HasThreeInARow`, `LegalKMove`/`LegalMove`, `Step`, well-founded impartial short pre-games `inverseKCrossGame`/`treblecrossGame`, `sgValue`/`kCrossSgValue`, spatial reflection invariance, $\chi_1, \chi_2$, Proposition 2.1 (`proposition_2_1`, items (1)–(8), and `chi1_exceptional_values`), Lemma 4.1 (`chi1_add_add_four_cases`), and regular position classes (`InR0`, `InR1`, `InRStar`, `InRegular`, `IsRegular`).
- [`GameUtils.lean`](Papers/arxiv_2604_16759/GameUtils.lean): Sprague–Grundy transfer (`sgValue_eq_of_equiv`, `sgValue_eq_xor_of_equiv_add`, `equiv_of_sgValue_eq`), finite disjunctive sums (`sumGame`, `grundy_sumGame_of_parity`), option matching, `PGame.Relabelling` builders, and three-in-a-row separation lemmas.
- [`Reductions.lean`](Papers/arxiv_2604_16759/Reductions.lean): Lemma 3.1 (`redrule`, all four rules and two mirror equalities `[X1X w]`, `[w X1X]`, `[w X1X v]`, `[XX1 w]`, `[w 1XX]`, `[w 1XX1 v]`).
- [`SingleAndExtraReductions.lean`](Papers/arxiv_2604_16759/SingleAndExtraReductions.lean): Section 3 Remark on single positions (`IsReducible`, `IsSingle`, `isSingle_iff_not_containsXXOrX1X`, `single_remark_XX_counterexample`) and Lemma `redrule3` (`[X2X w]`, `[w X2X]`, `[w X4X v]`).
- [`FenHelpers.lean`](Papers/arxiv_2604_16759/FenHelpers.lean): FEN `Step` characterizations (`step_emptyBoard_iff`, `step_singleX_iff`, `step_betweenX_ends_iff`) and specialization shortcuts of Lemmas `redrule` and `redrule3`.
- [`R0R1Lemmas.lean`](Papers/arxiv_2604_16759/R0R1Lemmas.lean): Subsections 4.3–4.4 lemmas (`lem_R0_normal`, `lem_R0_border`, `lem_R0_border_right`, `lem_R0_reduce`, `lem_R1_reduce`, `lem_R1_reduce_left`, `lem_R1_dist2`, `lem_R1_dist2_left`, `lem_R1_normal`, `lem_R1_normal_left`, `lem_R1_border`, `lem_R1_border_left`).
- [`RStarLemmas.lean`](Papers/arxiv_2604_16759/RStarLemmas.lean): Subsection 4.5 lemmas for $R_s^*$ (`IsAdjacentMove`, unified `lem_Rs_reduce` for adjacent moves, unified `lem_Rs_normal` for interior moves at distance $\ge 2$, specialized `lem_Rs_reduce_dist1_*`, `lem_Rs_reduce_dist2_*`, `lem_Rs_normal_*`, `lem_Rs_proactive`, `lem_Rs_reactive`).
- [`MainTheorem.lean`](Papers/arxiv_2604_16759/MainTheorem.lean): Subsection 4.6 and Section 1 main theorems (`thm_reduction_mechanism_counterexample`, `thm_reduction_mechanism_reactive`, `thm_reduction_mechanism_proactive`, `thm_reduction_mechanism`, `nonempty_legalMove_of_inRegular_neg_one`, `thm_main_SG`, `thm_main_SG_chi1`, `thm_main_SG_emptyBoard`, `intro_main_theorem`).
- [`CircularBoards.lean`](Papers/arxiv_2604_16759/CircularBoards.lean): Circular Inverse Treblecross carrier (`CircHasThreeInARow`, `CircLegalMove`, `treblecrossCircGame`, `circSgValue`), rotation/reflection invariances, `circRelabelling1XX1`, `circRelabellingX1XX1`, and `circSgValue_emptyBoard_even`.
- [`OpenProblems.lean`](Papers/arxiv_2604_16759/OpenProblems.lean): Section 5 open conjectures and results (`ConjCover`, `ConjCoverGeTwo`, `conjCover_implies_geTwo`, `inRegular_singleX_1_0`, `not_isRegular_cover_exceptions`, `sgValue_singleX_1_1`, `sgValue_singleX_1_4`, `sgValue_singleX_4_1`, `sgValue_singleX_4_4`, `sgValue_singleX_1_5`, `sgValue_singleX_1_9`, `sgValue_singleX_1_10`, `sgValue_singleX_6_0`, `sgValue_singleX_6_5`, `cover_exceptions_backward`, `conjCover_iff_inclusion`, `conjPreperiodMinBound`, `ConjPreperiod`, `ConjPreperiodSharp`, `conjPreperiod_literal_minimality_counterexample`, `conjPreperiod_period_ten`, `conjPreperiodSharp_implies_conjPreperiod`, `conjPreperiodSharp_period_ten`, `ConjKOdd`, `conjKOdd_one`, `kCrossSgValue_emptyBoard_lt`, `circular_chessboards_proposition`).

## Source-to-Lean Correspondence

| Source item (`file.tex:line`) | Lean 4 declaration(s) | Notes |
|:--- |:--- |:--- |
| Theorem `thm:intro` (`intro.tex:38-41`) | `intro_main_theorem`, `thm_main_SG_emptyBoard` | Exact mod-10 characterization and `Equiv 0` equivalence |
| Characteristic $\chi_1, \chi_2$ (`note.tex:26-48`) | `chi1`, `chi2` | Defined over `ZMod 10` |
| Proposition `prop:chi` (`note.tex:57-70`) | `proposition_2_1`, `chi1_exceptional_values` | All 8 items including $a \not\equiv 0, 5$ guards, $\chi_1(a-4)=\chi_2(a)$, and $\chi_1(b-a-4)=\chi_2(a)\chi_2(b)$ |
| Lemma `redrule` (`reduce.tex:7-16`) | `lemma_3_1`, `relabelling*` | All four rules and two mirrors via structural `PGame.Relabelling` |
| Section 3 Remark (`reduce.tex:30-32`) | `isSingle_iff_not_containsXXOrX1X`, `single_remark_XX_counterexample` | Guarded with `w ≠ [true, true]` (`## Formalization Notes` #1) |
| Lemma `redrule3` (`reduce.tex:37-44`) | `lemma_3_3`, `relabellingX2XAppend`, `relabellingAppendX2X`, `equiv_append_X4X_append` | Verified for all valid boards |
| Lemma `lem:alpha` (`mainthm.tex:38-44`) | `chi1_add_add_four_cases`, `sigmaSign`, `chi1_eq_sigmaSign` | Exact `ZMod 10` two-case identity |
| Definition `def:regular_states` (`mainthm.tex:89-107`) | `InR0`, `InR1`, `InRStar`, `InRegular`, `IsRegular` | Reflection invariance via `inRegular_reverse` |
| `lem:R0_border`, `lem:R0_normal`, `lem:R0_reduce` (`mainthm.tex:119-166`) | `lem_R0_border`, `lem_R0_border_right`, `lem_R0_normal`, `lem_R0_reduce` | Exact parity reductions on $R_s^{(0)}$ |
| `lem:R1_reduce`, `lem:R1_dist2`, `lem:R1_normal`, `lem:R1_border` (`mainthm.tex:196-253`) | `lem_R1_reduce*`, `lem_R1_dist2*`, `lem_R1_normal*`, `lem_R1_border*` | Exact split of adjacent (`b₁ = 0`), distance-2 (`b₁ = 1`), interior, and boundary moves on $R_s^{(1)}$ |
| `lem:Rs_reduce`, `lem:Rs_normal` (`mainthm.tex:277-299`) | `IsAdjacentMove`, `lem_Rs_reduce`, `lem_Rs_normal`, `lem_Rs_reduce_dist1_*`, `lem_Rs_reduce_dist2_*`, `lem_Rs_normal_*`, `lem_Rs_proactive`, `lem_Rs_reactive` | Exact adjacent vs. interior (distance $\ge 2$) split on $R_s^*$ |
| `thm:reduction_mechanism` (`mainthm.tex:361-369`) | `thm_reduction_mechanism_counterexample`, `thm_reduction_mechanism_reactive`, `thm_reduction_mechanism_proactive`, `thm_reduction_mechanism` | Sharp reactive dichotomy + proactive move (`## Formalization Notes` #2) |
| `thm:main_SG` (`mainthm.tex:381-384`) | `thm_main_SG`, `thm_main_SG_chi1`, `thm_main_SG_emptyBoard` | Strong induction on `emptyCount w` (rather than `w.length`, since `[1 X 1]` and `[X 4]` can preserve length while shrinking `emptyCount`) |
| Conjecture `conj:cover` & Remark (`openprob_new.tex:14-27`) | `ConjCover`, `ConjCoverGeTwo`, `conjCover_implies_geTwo`, `inRegular_singleX_1_0`, `not_isRegular_cover_exceptions`, `sgValue_singleX_1_1`, `sgValue_singleX_1_4`, `sgValue_singleX_4_1`, `sgValue_singleX_4_4`, `cover_exceptions_backward`, `conjCover_iff_inclusion` | Full coverage conjecture, `a, b ≥ 2` restriction, verified exception checks, and Remark clarification (`[1 X 0] ∈ R_{-1}^* \ R_{-1}^{(1)}`) |
| Conjecture `conj:preperiod` (`openprob_new.tex:63-70`) | `conjPreperiodBound`, `conjPreperiodMinBound`, `ConjPreperiod`, `ConjPreperiodSharp`, `conjPreperiod_literal_minimality_counterexample`, `conjPreperiod_period_ten`, `conjPreperiodSharp_implies_conjPreperiod`, `conjPreperiodSharp_period_ten` | Sharp minimal preperiod (`4` for `a ∈ {1, 4}`, `0` otherwise) + literal minimality counterexample (`## Formalization Notes` #3) |
| Conjecture `conj:k_odd` (`openprob_new.tex:150-158`) | `ConjKOdd`, `conjKOdd_one`, `kCrossSgValue_emptyBoard_lt` | Natural-number domain guard `a ≤ 2 + 5 * m` on `2 + 5 * m - a`; $m = 1$ and $a < k$ cases proved |
| Proposition `prop:circle` (`openprob_new.tex:170-179`) | `circular_chessboards_proposition`, `circSgValue_emptyBoard_even` | Cyclic 3-in-a-row requires `3 ≤ w.length` (matching $\mathcal{G}((2)) = 0$) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2604_16759'
```
