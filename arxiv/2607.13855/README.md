# Inferentialist Game Semantics (Extended Abstract) (arXiv:2607.13855)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Inferentialist Game Semantics (Extended Abstract)*
- **Author(s)**: Joaquim T. Waddington, Alexander V. Gheorghiu, David J. Pym
- **Source**: arXiv:2607.13855v2 (`https://arxiv.org/abs/2607.13855`, submitted 2026-07-22)
- **Copyright**: Copyright (c) 2026 the author(s)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0,
  `https://creativecommons.org/licenses/by/4.0/`), provided without warranties (see
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Adaptation & Modifications**: Adapted work — mathematical definitions, examples, lemmas,
  theorems, and corollaries from the source paper have been translated and formalized in Lean 4
  (`Papers/arxiv_2607_13855.lean` and `Papers/arxiv_2607_13855/*.lean`, licensed under Apache-2.0).
  No endorsement by the original authors is implied.

## Overview

This directory contains a complete Lean 4 formalization of Waddington, Gheorghiu, and Pym,
*Inferentialist Game Semantics (Extended Abstract)* (`arXiv:2607.13855v2`). The paper develops an
inferentialist Hyland–Ong-style dialogue game semantics grounded in atomic arenas (sets of finite
atomic trees) rather than proof-theoretic bases of atomic rules, proves its exact adequacy with
respect to Sandqvist's base-extension semantics (B-eS), illustrates the framework on a `4 × 4`
Sudoku arena, and lifts winning strategies to Game-extension Semantics (G-eS), establishing
soundness and completeness for Gentzen–Prawitz intuitionistic propositional natural deduction `NJ`.

All definitions and theorems are formalized over a universe-polymorphic propositional atom carrier
`At : Type u`, using `IntFormula At` from `PaperLib.Logic.Intuitionistic.Lindenbaum` for
intuitionistic propositional formulas.

## Module Structure

| Module | Lines | Contents |
| :--- | ---: | :--- |
| `Papers/arxiv_2607_13855.lean` | 42 | Root umbrella module re-exporting all submodules |
| `Papers/arxiv_2607_13855/BaseRule.lean` | 705 | Natural deduction `NJ` (Figure 3), quotient construction of hereditary finite-set base rules `BaseRule` (Definition 2.1), rule levels, and bases `Base` (Definition 2.2) |
| `Papers/arxiv_2607_13855/BaseExtension.lean` | 622 | Atomic derivability in a base `BaseDerivable` (Definition 2.3), level-2 restriction (Remark 2.4), Sandqvist support `BaseSupportsFormula` / `BaseSupports` / `BaseEntails` (Figure 1 & Definition 2.5), and `NJ` soundness for B-eS |
| `Papers/arxiv_2607_13855/Arena.lean` | 584 | Quotient construction of finite-set-branching atomic trees `AtomicTree`, atomic arenas `AtomicArena` (Definition 3.1), descending paths `ValidPath`, and polarized arena nodes `ArenaNode` |
| `Papers/arxiv_2607_13855/Games.lean` | 1,028 | Justified moves `Move` / `Step` (Definition 3.2), legal plays `IsPlay` (Definition 3.3), winning strategies `Strategy.IsWinningForInit` / `HasWinningStrategy` (Definition 3.4), monotonicity (Lemma 3.5), and stalling witness `exists_literal_stalling_counterexample` |
| `Papers/arxiv_2607_13855/Sudoku.lean` | 1,025 | General linear-chain plays and strategies, the `4 × 4` Sudoku state space `SudokuState` and arena `sudokuArena` (`𝕊`), and Worked Examples 1 and 2 (Section 4) |
| `Papers/arxiv_2607_13855/Translation.lean` | 232 | Structural translations `toBaseTree`, `toArenaRule`, `toBase`, `toArena` (Definition 5.1) and mutual-inverse identities (Lemma 5.2 & Appendix B) |
| `Papers/arxiv_2607_13855/GameSoundnessSim.lean` | 1,276 | Node relocation, top-level step classification `TopTag`, subgame projection `subProj`, spliced strategy `appStrategy`, and simulation invariant `SimInv` for Rule Application |
| `Papers/arxiv_2607_13855/GameSoundness.lean` | 1,433 | Even/odd step preservation, responsive Opponent progress, well-founded termination, and soundness of the game interpretation `hasWinningStrategy_toArena_of_baseDerivable` (Theorem 5.3) |
| `Papers/arxiv_2607_13855/Adequacy.lean` | 755 | Counter-strategy invariant `CounterInv`, completeness of the game interpretation `baseDerivable_toBase_of_hasWinningStrategy` (Theorem 5.4), adequacy biconditionals (Corollary 5.5), and `exists_literal_stalling_not_baseDerivable` |
| `Papers/arxiv_2607_13855/SandqvistCompleteness.lean` | 619 | Subformula closure, flattening `Flattening`, sharpening `Flattening.sharp`, Sandqvist's simulation base `Flattening.simBase` (Figure 4), properties `(†)` and `(‡)`, and Theorem 2.6 |
| `Papers/arxiv_2607_13855/Metatheory.lean` | 937 | Support in an arena `ArenaSupportsFormula` / `ArenaSupports` / `ArenaEntails` (Definition 6.1 & Figure 2), equivalence with B-eS (Corollary 6.2), disjunction separation, direct `NJ` soundness (Theorem C.1), simulation arena `Flattening.simArena` (Definition C.2), properties `(†*)` and `(‡*)`, direct completeness (Theorem C.3), and Corollary 6.3 |

## Paper-to-Lean Mapping

The paper uses LIPIcs section-scoped numbering (`2.1`..`C.3`) sharing a single counter per section
across definitions, remarks, lemmas, theorems, and corollaries:

| Source Item (`arXiv:2607.13855v2`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.1 — Base rule & level | `BaseRule`, `BaseRule.mk`, `BaseRule.premisses`, `BaseRule.conclusion`, `BaseRule.atom`, `BaseRule.level` | `BaseRule.lean` |
| Definition 2.2 — Base & extension | `Base`, `Base.Extends`, `Base.IsAtMostLevel`, `Base.atoms` | `BaseRule.lean` |
| Definition 2.3 — Derivability in a base | `BaseDerivable`, `BaseDerivable.mono`, `BaseDerivable.trans`, `baseDerivable_iff_union_atom_image` | `BaseExtension.lean` |
| Figure 1 — Sandqvist support clauses | `BaseSupportsFormula`, `baseSupportsFormula_var`, `baseSupportsFormula_bot`, `baseSupportsFormula_and`, `baseSupportsFormula_imp`, `baseSupportsFormula_or`, `baseSupports_of_nonempty` | `BaseExtension.lean` |
| Remark 2.4 — Level-2 base restriction | `exists_atMostSecondLevel_base_iff`, `Flattening.simBase_isAtMostLevel_two` | `BaseExtension.lean`, `SandqvistCompleteness.lean` |
| Definition 2.5 — Support in B-eS (`Γ ⊩ φ`) | `BaseSupports`, `BaseEntails`, `baseEntails_iff` | `BaseExtension.lean` |
| Theorem 2.6 — Soundness & completeness of B-eS | `baseEntails_of_njFinDeriv`, `njFinDeriv_of_baseEntails`, `njFinDeriv_iff_baseEntails` | `BaseExtension.lean`, `SandqvistCompleteness.lean` |
| Definition 3.1 — Atomic tree, arena, node polarity | `AtomicTree`, `AtomicArena`, `AtomicArena.Extends`, `ArenaNode`, `ArenaNode.isPNode`, `ArenaNode.isONode` | `Arena.lean` |
| Definition 3.2 — Moves (`P`/`O`, `?`/`!`) | `Player`, `MoveKind`, `MoveDatum`, `Move`, `Move.label` | `Games.lean` |
| Definition 3.3 — Justified plays | `Step`, `IsLegalStep`, `IsPlay` | `Games.lean` |
| Definition 3.4 — Strategies & winning strategies (`Q ▶_A p`) | `Strategy`, `IsSigmaStep`, `SigmaReachable`, `IsMaximalSigmaPlay`, `Strategy.IsWinningForInit`, `HasWinningStrategy` | `Games.lean` |
| Lemma 3.5 & Appendix A — Monotonicity of `▶` | `IsLegalStep.mono`, `IsPlay.mono`, `HasWinningStrategy.mono` | `Games.lean` |
| Section 4 — `4 × 4` Sudoku arena `𝕊` & Worked Examples 1–2 | `SudokuState`, `SudokuState.IsLegal`, `SudokuState.IsComplete`, `SudokuState.Accessible`, `sudokuArena`, `sudokuEx1Play_isPlay`, `sudokuEx1_hasWinningStrategy`, `sudokuEx2Play_isPlay`, `sudokuEx2_hasWinningStrategy` | `Sudoku.lean` |
| Definition 5.1 — Base/arena translations | `toBaseTree`, `toArenaRule`, `toBase`, `toArena` | `Translation.lean` |
| Lemma 5.2 & Appendix B — Mutual inverses | `toArenaRule_toBaseTree`, `toBaseTree_toArenaRule`, `toArena_toBase`, `toBase_toArena` | `Translation.lean` |
| Theorem 5.3 — Soundness for game interpretation | `hasWinningStrategy_toArena_of_baseDerivable` | `GameSoundness.lean` |
| Theorem 5.4 — Completeness for game interpretation | `baseDerivable_toBase_of_hasWinningStrategy` | `Adequacy.lean` |
| Corollary 5.5 — Adequacy (`S ⊢_B p ↔ S ▶_{Arena(B)} p`, `S ▶_A p ↔ S ⊢_{Base(A)} p`) | `baseDerivable_iff_hasWinningStrategy_toArena`, `hasWinningStrategy_iff_baseDerivable_toBase` | `Adequacy.lean` |
| Definition 6.1 & Figure 2 — Support in an arena (`Γ ⊩'_A φ`, `Γ ⊩' φ`) | `ArenaSupportsFormula`, `ArenaSupports`, `ArenaEntails`, `arenaSupportsFormula_var`, `arenaSupportsFormula_bot`, `arenaSupportsFormula_and`, `arenaSupportsFormula_imp`, `arenaSupportsFormula_or`, `arenaSupports_of_nonempty` | `Metatheory.lean` |
| Section 6 disjunction discussion | `ArenaSupportsFormula.or_of_left`, `ArenaSupportsFormula.or_of_right`, `exists_arenaSupportsFormula_or_not_disjuncts` | `Metatheory.lean` |
| Corollary 6.2 — Equivalence of G-eS and B-eS support | `arenaSupportsFormula_iff_baseSupportsFormula_toBase`, `arenaSupportsFormula_toArena_iff_baseSupportsFormula`, `arenaSupports_iff_baseSupports_toBase`, `arenaSupports_toArena_iff_baseSupports`, `arenaEntails_iff_baseEntails` | `Metatheory.lean` |
| Corollary 6.3 — `Γ ⊢_NJ φ ↔ Γ ⊩' φ` | `njFinDeriv_iff_arenaEntails` | `Metatheory.lean` |
| Figure 3 — Natural deduction system `NJ` | `NJDeriv`, `NJFinDeriv`, `njDeriv_iff_intProvable`, `njFinDeriv_iff_intProvable` | `BaseRule.lean` |
| Theorem C.1 — Direct soundness of `NJ` for G-eS | `arenaEntails_of_njFinDeriv` | `Metatheory.lean` |
| Definition C.2 — Simulation arena `ℕ` | `Flattening.InSimArena`, `Flattening.simArena`, `Flattening.mem_simArena_*` | `Metatheory.lean` |
| Figure 4 — Sandqvist's simulation base `𝒩` | `Flattening.InSimBase`, `Flattening.simBase`, `Flattening.mem_simBase_*` | `SandqvistCompleteness.lean` |
| Theorem C.3 — `Base(ℕ) = 𝒩`, `(†*)`, `(‡*)`, & direct completeness of `NJ` for G-eS | `Flattening.toBase_simArena`, `Flattening.toArena_simBase`, `arenaSupportsFormula_flat_iff`, `njDeriv_sharp_of_hasWinningStrategy_simArena`, `njFinDeriv_sharp_of_hasWinningStrategy_simArena`, `njFinDeriv_of_arenaEntails` | `Metatheory.lean` |

## Formalization Notes

### Universe-Polymorphic Atom Carrier and Infinite Supply for Flattening

Whereas Section 2 fixes a countably infinite set `At` of propositional atoms globally, all core
definitions, translations, adequacy theorems, and soundness proofs in this formalization are
parametric over an arbitrary universe-polymorphic type `At : Type u` with no cardinality
assumption. Countability of `BaseRule At` is proved when `[Countable At]` holds
(`BaseRule.instCountable`), and the completeness theorems (`njFinDeriv_of_baseEntails`,
`njFinDeriv_of_arenaEntails`, `njFinDeriv_iff_baseEntails`, `njFinDeriv_iff_arenaEntails`, and
`exists_atMostSecondLevel_base_iff`) assume `[Infinite At]` (together with `[Countable At]` for the
countably-infinite level-2 restriction remark) so that fresh flattening atoms exist outside the
finite set of atoms occurring in `Ξ ∪ {ζ}`. We also establish equivalence between the paper's
Gentzen–Prawitz natural deduction `NJDeriv` / `NJFinDeriv` and Hilbert-style `IntProvable` from
`PaperLib.Logic.Intuitionistic.Lindenbaum` (`njDeriv_iff_intProvable`,
`njFinDeriv_iff_intProvable`).

### Occurrence-Justified Plays and Well-Founded Winning Strategies

In the extended abstract's compressed presentation of Definitions 3.3 and 3.4
(`arxiv__2_.tex`, lines 396–444), plays are written as sequences of
moves with implicit Hyland–Ong justification pointers, and winning strategies require Proponent to
answer the initial question in every maximal play while always having a response when no unanswered
`P`-question remains. If maximal plays are read purely as finite unextendable plays without
well-foundedness (and without tracking individual question occurrences and non-duplicate Opponent
challenges under a single `P`-question occurrence), Proponent can stall indefinitely on the
single-tree arena `A = {[true [false]]}` by repeatedly opening fresh root copies `P?true` and
receiving `O!true` while never challenging `false` or answering the initial question; every finite
prefix extends, so vacuously every finite maximal `σ`-play would win even though `∅ ⊬_{Base(A)}
true`. This phenomenon is witnessed by the compiled counterexamples
`Papers.arxiv_2607_13855.exists_literal_stalling_counterexample` (`Games.lean`) and
`Papers.arxiv_2607_13855.exists_literal_stalling_not_baseDerivable` (`Adequacy.lean`).

Following the standard Hyland–Ong innocent/well-bracketed game conventions that the paper invokes
explicitly in the proofs of Theorems 5.3 and 5.4 (`arxiv__2_.tex`, lines 771–991 — e.g., tracking
pending questions per copy, requiring sub-questions to be answered before their parent question,
preventing duplicate Opponent child questions on the same `P`-question occurrence, and bounding
plays to finite length in Theorem 5.4), `Step`, `IsLegalStep`, and `Strategy.IsWinningForInit`
include explicit step-index justification pointers (`ptr : Option ℕ`), unanswered-justifier and
well-bracketing conditions, non-duplicate Opponent child challenges per `P`-question occurrence,
and strategy well-foundedness (`Acc (fun b' b ↦ IsSigmaStep A r initAssumps σ b b') []`). Under
these standard Hyland–Ong conditions, Lemma 3.5, Theorem 5.3, Theorem 5.4, Corollary 5.5, and all
worked Sudoku and metatheoretic results hold unconditionally.

### Continuation Atom Quantification in the Simulation Base and Simulation Arena

In Definition C.2 (`arxiv__2_.tex`, lines 1464–1488) and Figure 4 (lines 1508–1531), the `(∨E)` and
`(⊥E)` clauses are written using schematic flattened atoms `χ^♭` and `φ^♭` alongside the finite
subformula-closed set `Θ`, whereas the semantic clauses for `(⊥)` and `(∨)` in Figures 1 and 2
(`arxiv__2_.tex`, lines 287–313 and 1147–1173) quantify over every atom `p ∈ At` (not merely atoms
in `Θ^♭`). Accordingly, `Flattening.InSimBase` (`SandqvistCompleteness.lean`) and
`Flattening.InSimArena` (`Metatheory.lean`) quantify `(∨E)` and `(⊥E)` over all `p : At`, ensuring
both `Base(ℕ) = 𝒩` (`Flattening.toBase_simArena`) and the bridge equivalences `(†)`
(`baseSupportsFormula_flat_iff`) and `(†*)` (`arenaSupportsFormula_flat_iff`).

### Discussion of Derivation-Level Faithfulness (Remark 5.6)

Remark 5.6 (`arxiv__2_.tex`, lines 1010–1025) is an informal conceptual discussion contrasting
adequacy at the level of atomic derivability and winning-strategy existence (established formally in
Theorems 5.3–5.4 and Corollary 5.5) with proof-search-style faithfulness at the level of individual
derivations and strategies, noting why base-rule reuse and subarena inheritance permit strategies
that reorganize or repeat subgame plays.
