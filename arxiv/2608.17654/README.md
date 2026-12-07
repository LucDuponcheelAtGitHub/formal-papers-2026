# Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values (`arXiv:2608.17654`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Kai Liang's preprint *Infinite Subtraction Games
with Periodic Outcomes and Aperiodic SG Values*, proved entirely in Lean under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms.

## Formalization Notes

The notes below record two minor discrepancies identified in the compiled LaTeX source
`main_preprint.tex` of Kai Liang, *Infinite Subtraction Games with
Periodic Outcomes and Aperiodic SG Values* (`arXiv:2608.17654`, revised August 2026 preprint, dated
2026-09-01). None of the main mathematical results (Proposition 4.1 / `\label{main_prop}` and
Corollary 4.1 Parts (1)–(2)) are affected.

---

### 1. Section 3 Table of the First 120 Sprague–Grundy Values (`main_preprint.tex`, lines 190–193)

- **Source location**: `main_preprint.tex`, Section 3
  (`An Example`), tabular display on lines 185–196 (specifically rows `0+`, `30+`, `60+`, `90+` on
  lines 190–193) following Example 3.1 (`\label{S_e1}`, $S = \{5\} \cup \{3 \cdot 2^p - 2 \mid p \in
  \mathbb{N}\}$), in `arXiv:2608.17654` (revised August 2026 preprint).
- **Note**: For heap sizes $10 < u < 120$, the printed table marks Sprague–Grundy value `3`
  (typeset as `\E`) at $u \in \{13, 16, 31, 43, 64, 94\}$ and prints `2` at $u \in \{28, 52, 100\}$.
  However, both direct evaluation of the definition $\mathcal{G}(u) = \mathrm{mex}\{\mathcal{G}(u')
  \mid u' \in \mathrm{next}(u)\}$ and the paper's own equations on lines 209 and 213 (as well as
  Proposition `\label{main_prop}`) show that for $10 < u < 120$, the positions with $\mathcal{G}(u)
  = 3$ are precisely
  $$(S^{\ge 10} + 6) \cap [11, 119] = \{10 + 6,\, 22 + 6,\, 46 + 6,\, 94 + 6\} = \{16, 28, 52, 100\}.$$
  Consequently, the printed table differs from $\mathcal{G}_S(u)$ at exactly eight indices in
  $\{0, \dots, 119\}$:
  - At $u \in \{13, 31, 43, 64, 94\}$, the printed table gives `3`, whereas $\mathcal{G}_S(u) = 2$
    (since $u - 6 \in \{7, 25, 37, 58, 88\}$ is outside $S$, so the only successor in $\mathcal{H}_2$
    would be $6$, which is unreachable).
  - At $u \in \{28, 52, 100\}$, the printed table gives `2`, whereas $\mathcal{G}_S(u) = 3$ (since
    $u - 6 \in \{22, 46, 94\} \subseteq S$ makes $6 \in \mathcal{H}_2$ a legal successor alongside
    successors in $\mathcal{H}_0$ and $\mathcal{H}_1$).
- **Lean counterexample**: `Papers.arxiv_2608_17654.finset_discrepant_printedExampleSGTable`
  and `Papers.arxiv_2608_17654.subtractionSG_exSubSet_table_counterexamples` in
  `Papers/arxiv_2608_17654/Example.lean` evaluate `subtractionSG exSubSet` on the exact subtraction
  set `exSubSet` of Example `\label{S_e1}` and prove that `{u: Fin 120 | subtractionSG exSubSet u.1
  ≠ printedExampleSGTable u} = {13, 28, 31, 43, 52, 64, 94, 100}`.
- **Formalized statement**: `Papers.arxiv_2608_17654.subtractionSG_exSubSet_fin120` proves
  `∀ u : Fin 120, subtractionSG exSubSet u.1 = correctedExampleSGTable u`, matching all `112`
  undisputed entries of the table and placing `3` at `{5, 7, 16, 28, 52, 100}` on `0 ≤ u < 120`.

---

### 2. Typographical Variable in Proof Display of Proposition 4.1 (`main_preprint.tex`, line 283)

- **Source location**: `main_preprint.tex`, Section 4
  (`Conclusion and Proof`), Step (2) of the proof of Proposition 4.1, lines
  281–290 (specifically line 283), in `arXiv:2608.17654` (revised August 2026 preprint).
- **Note**: The surrounding sentence states that the elements $u$ of each upper level set
  $\mathcal{H}_g^{>10}$ ($g < 4$) all share a fixed residue $m$ modulo `3` ($m = 2$ for $g = 0$,
  $m = 0$ for $g = 1$, and $m = 1$ for $g = 2, 3$), and the subsequent line (line 292) uses this
  residue for $u \in \mathcal{H}_g^{>10}$. In the displayed equation on line 283, however, the
  left-hand variable is written as $g \equiv m \pmod{3}$ rather than $u \equiv m \pmod{3}$; taken
  literally, $g \not\equiv m \pmod{3}$ for each $g \in \{0, 1, 2, 3\}$.
- **Lean counterexample**: `Papers.arxiv_2608_17654.not_modEq_self_specialTargetResidue`
  in `Papers/arxiv_2608_17654/MainProposition.lean` verifies `∀ {g: ℕ}, g < 4 → ¬ (g ≡
  specialTargetResidue g [MOD 3])`.
- **Formalized statement**: `Papers.arxiv_2608_17654.mod_three_eq_specialTargetResidue` in
  `Papers/arxiv_2608_17654/MainProposition.lean` proves `u % 3 = specialTargetResidue g` for every
  `Sgt ⊆ modOneGtTen`, every `g < 4`, and every `u ∈ targetLevelSetGtTen Sgt g`.

## Source & Attribution

- **Title**: *Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values*
- **Author**: Kai Liang (School of Mathematics and Statistics, Xidian University)
- **Copyright**: Copyright © 2026 Kai Liang (retained under the Creative Commons Attribution 4.0
  International license)
- **Source**: https://arxiv.org/abs/2608.17654 (`arXiv:2608.17654v2`, revised August 2026 preprint,
  dated 2026-09-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without
  warranties or conditions of any kind; see Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2608_17654.lean` and
  `Papers/arxiv_2608_17654/*.lean`), and `README.md` constitute an AI-generated Lean 4
  formalization adapted from the source preprint, translating and formalizing its mathematical
  definitions, examples, propositions, corollaries, and proofs in Lean 4 (together with formal
  verification and repair of the eight-entry table discrepancy noted in `## Formalization Notes`). No
  endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Overview & Scope

Every definition, example, background claim, proposition, and corollary in the compiled LaTeX
source (`main_preprint.tex`) is formalized unconditionally in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported
megatheorems and zero open-conjecture hypotheses:

1. **Subtraction Games, Sprague–Grundy Theory, and Eventual Periodicity
   (`PaperLib.Combinatorics.SubtractionGame.{Basic,Periodicity,Finite}`)**:
   - Models one-heap normal-play subtraction games on the canonical directed-graph carrier
     `Digraph ℕ` (`Combinatorics.subtractionDigraph S`), proving reverse-move well-foundedness,
     out-local finiteness, acyclicity, faithfulness on positive subtraction sets
     (`subtractionDigraph_eq_iff`), guarded `ℕ`- and `ℤ`-subtraction option characterizations,
     recursive Sprague–Grundy values (`Combinatorics.subtractionSG`) via `Nat.mexGap 1`, the
     Sprague–Grundy P/N zero theorem (`subtractionOutcome_eq_P_iff_subtractionSG_eq_zero`), and a
     short impartial Conway `SetTheory.PGame` embedding (`subtractionPGame`,
     `grundy_subtractionPGame`, `grundy_subtractionPGame_add`).
   - Develops canonical minimal eventual periods (`Function.minimalEventualPeriod`) and minimal
     eventual preperiods (`Function.minimalEventualPreperiod`) on `Function.IsEventuallyPeriodicSeq`,
     proving Euclidean period-GCD closure, preperiod transfer, universal divisibility
     (`isEventuallyPeriodicFrom_iff_dvd_and_le`), countability over countable alphabets, and
     unbounded-avoidance aperiodicity criteria.
   - Formalizes Section 2's finite subtraction game shift recurrences above `max S` and proves that
     both the Sprague–Grundy sequence and the outcome sequence are eventually periodic for every
     finite subtraction set $S \subseteq \mathbb{N}$.
2. **Main Level-Set Classification (`Papers.arxiv_2608_17654.Defs`,
   `Papers.arxiv_2608_17654.MainProposition`)**:
   - For any arbitrary subset $S^{>10} \subseteq (3\mathbb{N} + 1)^{>10}$ and subtraction set
     $S = \{1, 4, 5, 10\} \cup S^{>10}$, proves Proposition `\label{main_prop}`
     (`sgLevelSet_specialSubSet`), determining all Sprague–Grundy level sets $\mathcal{H}_0,
     \mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3, \mathcal{H}_4 = \{10\}$, and $\mathcal{H}_g =
     \varnothing$ for $g \ge 5$ (so $\mathcal{G}_S(u) \le 4$ for all $u \in \mathbb{N}$).
   - Proves that the outcome sequence $o_S$ is always eventually periodic with minimal period `3`
     and minimal preperiod `6`, whereas $\mathcal{G}_S$ is eventually periodic if and only if the
     Boolean indicator of $S^{>10}$ (equivalently of $S$) is eventually periodic.
3. **Exponential Example & 120-Entry Table Audit (`Papers.arxiv_2608_17654.Example`)**:
   - Specializes to Example `\label{S_e1}`, $S = \{5\} \cup \{3 \cdot 2^p - 2 \mid p \in
     \mathbb{N}\}$, proving $\mathcal{H}_3 = \{5, 7\} \cup (S^{\ge 10} + 6)$, outcome periodicity
     with minimal period `3`, and Sprague–Grundy boundedness (`≤ 4`) and aperiodicity
     (`not_isEventuallyPeriodicSeq_subtractionSG_exSubSet`).
   - Computes the exact first `120` Sprague–Grundy values (`subtractionSG_exSubSet_fin120`) and
     identifies the exact eight-position discrepancy set `{13, 28, 31, 43, 52, 64, 94, 100}` in the
     printed Section 3 table (documented in `## Formalization Notes`).
4. **Period-Ratio & Aperiodic Families (`Papers.arxiv_2608_17654.Corollaries`)**:
   - **Corollary (1)**: For every $k \ge 1$, proves that varying $p \in (3\mathbb{N} + 1)^{>10}$ in
     $S = \{1, 4, 5, 10\} \cup (3k\mathbb{N} + 1)^{>p}$ yields infinitely many distinct infinite
     subtraction games whose outcome and Sprague–Grundy sequences are both eventually periodic with
     minimal periods `3` and `3 * k` (`corollary_part_one`, `corollary_part_one_digraph`).
   - **Corollary (2)**: Proves both constructively (via an injective countable dyadic-tail family)
     and cardinally (via Cantor diagonalization on an injective family `Set ℕ → Set ℕ`) that there
     exist uncountably—and hence infinitely—many infinite subtraction games with period-`3` outcome
     sequences and bounded (`≤ 4`) aperiodic Sprague–Grundy sequences
     (`corollary_part_two_uncountable`, `corollary_part_two_bounded`, `corollary_part_two`,
     `corollary_part_two_digraph`).

## Section-to-Module Mapping

| Paper Section | Module(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| §1 Definitions and Notation | `PaperLib.Combinatorics.SubtractionGame.Basic`, `PaperLib.Combinatorics.SubtractionGame.Periodicity`, `Papers.arxiv_2608_17654.Defs` | `subtractionDigraph`, `subtractionNext`, `subtractionOutcome`, `subtractionSG`, `subtractionOutcome_eq_P_iff_subtractionSG_eq_zero`, `minimalEventualPeriod`, `minimalEventualPreperiod`, `intSetGe_sub_eq_image_subtractionNext` |
| §2 Problem Background | `PaperLib.Combinatorics.SubtractionGame.Finite` | `subtractionSG_eq_mexGap_image_of_max_le`, `subtractionOutcome_eq_P_iff_forall_of_max_le`, `isEventuallyPeriodicSeq_subtractionSG_of_finite`, `isEventuallyPeriodicSeq_subtractionOutcome_of_finite` |
| §3 An Example | `Papers.arxiv_2608_17654.Example` | `exSubSet`, `sgLevelSet_exSubSet_three`, `minimalEventualPeriod_subtractionOutcome_exSubSet`, `not_isEventuallyPeriodicSeq_subtractionSG_exSubSet`, `subtractionSG_exSubSet_fin120`, `finset_discrepant_printedExampleSGTable` |
| §4 Proposition | `Papers.arxiv_2608_17654.Defs`, `Papers.arxiv_2608_17654.MainProposition` | `specialSubSet`, `targetLevelSet`, `sgLevelSet_specialSubSet`, `subtractionSG_specialSubSet_of_ten_lt`, `subtractionSG_specialSubSet_le_four`, `minimalEventualPeriod_subtractionOutcome_specialSubSet`, `isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff` |
| §4 Corollary (1) & (2) | `Papers.arxiv_2608_17654.Corollaries` | `periodicFamilySubSet`, `minimalEventualPeriod_subtractionSG_periodicFamilySubSet`, `corollary_part_one`, `corollary_part_one_digraph`, `corollary_part_two_uncountable`, `corollary_part_two_bounded`, `corollary_part_two`, `corollary_part_two_digraph` |
