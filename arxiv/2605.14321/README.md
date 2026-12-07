# A Subtraction Nim with a Pass (`arXiv:2605.14321`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Urban Larsson, Hikaru Manabe, and Ryohei Miyadera, *A Subtraction Nim with a Pass* (`arXiv:2605.14321`), in `namespace Papers.arxiv_2605_14321`, built on `Digraph.subtraction`, `Digraph.withPass`, and `Digraph.IsReverseMex` from `PaperLib.Combinatorics.ImpartialGame.Subtraction` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below compare `subtraction.tex` (`arXiv:2605.14321`) against Lean 4 proofs in `namespace Papers.arxiv_2605_14321` under standard Lean axioms.

### 1. Statement Discrepancies and Repairs (Sections 1–3)

1. **One-time pass eligibility at `x = 1` (`subtraction.tex:103, 498` vs. `subtraction.tex:511, 539, 641–642`)**
   - **Note**: The Abstract (`L103`) and Section 3 (`L498`) describe the one-time pass as "unavailable from terminal positions". For the subtraction set `{2, 4n, 4n+2}` (`n ≥ 3`), the heap `x = 1` has no subtraction moves (`move(1) = ∅`) and is therefore a terminal sink of the underlying game. Under the literal sink-forbidden rule (`subtractionNimPassSink`), passing from `(1, 1)` is forbidden, giving `G(1, 1) = 0` (`grundyWithPassSink_one_one`, `grundyWithPassSink_one_one_ne`). By contrast, Equation (16) (`L511`), Table 1 (`L539`), and the proof at `L642` evaluate `G(1, 1) = mex({G(1, 0)}) = mex({0}) = 1`, which corresponds to allowing passes from every nonempty heap `0 < x`.
   - **Resolution**: Formalized using the `0 < x` pass-eligibility convention (`subtractionNimPass`, `grundyWithPass`, `grundyWithPass_one_one`), while preserving `subtractionNimPassSink` and `grundyWithPassSink_one_one_ne` as explicit witnesses of the distinction.

2. **Index range of Theorem 4 (`subtraction.tex:624`)**
   - **Note**: Equation (19) in Theorem 4 states `{G(k, 1) : k = 1, 2, ..., 12n+8} = A B^{n-1} C D E^{n-2} F B^{n-2} G`. The right-hand pattern word (`initialPatternWord n`) has length `12n + 9` and starts with `A[0] = 0 = G(0, 1)` (as used in the proof at `L641`), whereas `k = 1, 2, ..., 12n+8` has length `12n + 8` and starts with `G(1, 1) = 1 ≠ 0`.
   - **Witness and repair**: `initialPattern_one_start_ne` and `initialPattern_range'_one_start_ne` prove length inequality for `k = 1 .. 12n+8`, `grundyWithPass_one_ne_head_initialPattern` witnesses `G(1, 1) ≠ (initialPatternWord n)[0]`, and `initialPattern_eq` proves the amended equality for `0 ≤ k ≤ 12n + 8`.

3. **Boundary behavior of Tables 6 and 9 at `n = 3` (`subtraction.tex:814–826, 862–874`)**
   - **Note**: Under the standing assumption `3 ≤ n` (Definition 1), Table 6 covers `x = 12n+9 .. 16n-4`, which is empty at `n = 3` (`45 .. 44`), and Table 9 covers `x = 20n-7 .. 20n` listing `G(20n-6, 1) = 0`, whereas at `n = 3` one has `20n - 6 = 54 = 16n + 6` and `G(54, 1) = 2 ≠ 0`.
   - **Witness and resolution**: `grundyWithPass_three_table9_mismatch` proves `grundyWithPass 3 (20 * 3 - 6) 1 = 2 ≠ 0`. Tables 6 and 9 are proved under the sharpened condition `4 ≤ n` (`grundyWithPass_one_table6`, `grundyWithPass_one_table9`), while Theorem 5, Theorem 6, Equation (17), and Theorem 7 hold universally for all `3 ≤ n`.

### 2. Counterexamples to Section 4 Conjectures

Although stated as open conjectures rather than proved theorems, two families of conjectures in Section 4 admit small counterexamples:

1. **Conjecture 1 (Section 4.1, `subtraction.tex:1301–1308`)**: For `S = {2, 4, 7}`, `p = 3`, `q = 7`, `grundySubNoPass {2, 4, 7}` satisfies all order, positivity, and eventual-periodicity hypotheses (`subtraction_2_4_7_preconditions`, period `3` from `8 = q + 1`) and has `subtractionDist ≤ 3` everywhere (`subtractionDist_2_4_7_le_three`), so `SubtractionConditionA` holds vacuously (`subtractionConditionA_2_4_7`), while `Digraph.IsReverseMex` fails at `x = 3` (`not_isReverseMex_2_4_7`, `not_conjectureOne_2_4_7`, `not_forall_conjectureOne`).
2. **Conjecture 3 (`subtraction.tex:1331–1346`)**: All three parts fail because Equation (36) (`HasPassDirectMexFrom`, omitting the pass value `G(x, 0)`) fails at concrete parameters satisfying `1 ≤ a, 1 ≤ n`:
   - Part `(a)` (`{a, 2an, 2an+a}`) fails at `(a, n) = (1, 2)` (`x = 18 ≥ 17`, `not_conjectureThreeA_1_2`, `not_forall_conjectureThreeA`).
   - Part `(b)` (`{a, (2n+1)a, (2n+3)a}`) fails at `(a, n) = (1, 1)` (`x = 6 ≥ 6`, `not_conjectureThreeB_1_1`, `not_forall_conjectureThreeB`).
   - Part `(iii)` (`{a, (2n+1)a, (2n+5)a}`) fails at `(a, n) = (1, 2)` (`x = 10 ≥ 10`, `not_conjectureThreeIII_1_2`, `not_forall_conjectureThreeIII`).

### 3. Minor Editorial and Proof Notes

- **Duplicated definition (`subtraction.tex:189–201`)**: Definitions 6 and 7 are verbatim duplicates of the definition of position `(x)` and Grundy number `G(x)`.
- **Proof typos**: `subtraction.tex:290` prints `pt+t` for `ph+t`; `L413` prints `p ∈ ℤ_{≥ 0}` for `k ∈ ℤ_{≥ 0}`; `L431, 435` print `x+n+2` for `x+4n+2`; `L1327` prints `G(x)` for `G(x, 1)`; and at `n = 3`, the edge values in `subtraction.tex:854, 917–918, 940–941, 996–997, 1030–1031` are `G(12n+12, 0) = G(16n, 0) = 0` (not `2`), `G(16n-4, 1) = G(12n+8, 1) = 4` (not `3`), and `G(16n+12, 0) = G(20n, 0) = 2` (not `0`), leaving Table 8's `G(x, 1)` row and each `mex` value (`3`, `2`, `1`, `0`) unchanged.

## Source & Attribution

- **Title**: *A Subtraction Nim with a Pass*
- **Author(s)**: Urban Larsson, Hikaru Manabe, Ryohei Miyadera
- **Copyright**: Copyright © 2026 Urban Larsson, Hikaru Manabe, Ryohei Miyadera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14321 (`arXiv:2605.14321v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.
- **Main theorems and amended statements**: All definitions, tables, figure block decompositions, and theorems in Sections 1–3 of `subtraction.tex` are proved in full, incorporating the local statement repairs documented in `## Formalization Notes` (specifically: `0 < x` pass eligibility matching Equation (16) and Table 1; `0 ≤ k ≤ 12 * n + 8` indexing in Theorem 4 / Equation (19); and `4 ≤ n` on Tables 6 and 9, with all downstream results—Theorem 5, Theorem 6, Equation (17), and Theorem 7—proved for all `3 ≤ n`).
- **Conjectures (Section 4)**: Open Conjecture 2 (`ConjectureTwo`) and the three-term conjectures (`ConjectureOne`, `ConjectureThreeA`, `ConjectureThreeB`, `ConjectureThreeIII`) are defined as Lean `Prop` predicates, accompanied by counterexamples (under standard Lean axioms) refuting Conjecture 1 (`S = {2, 4, 7}`) and all three parts of Conjecture 3 (`(1, 2)`, `(1, 1)`, `(1, 2)`).

## Module Map

- `PaperLib/Combinatorics/ImpartialGame/Subtraction.lean`: Reusable impartial subtraction-game digraphs (`Digraph.subtraction`), general one-time pass extensions (`Digraph.withPass`), and reverse-mex predicates (`Digraph.IsReverseMexAt`, `Digraph.IsReverseMexFrom`, `Digraph.IsReverseMex`).
- `Papers/arxiv_2605_14321.lean`: Top-level umbrella module exporting all paper formalization submodules.
- `Papers/arxiv_2605_14321/Defs.lean`: Subtraction set `{2, 4 * n, 4 * n + 2}`, `subtractionNim`, `grundyNoPass`, Sprague–Grundy zero characterization (Theorem 1), `subtractionNimPass`, `grundyWithPass`, `subtractionNimPassSink`, `grundyWithPassSink`, and pattern words `wordA`–`wordG`, `wordP`–`wordS`, `initialPatternWord`, `periodicPatternWord`.
- `Papers/arxiv_2605_14321/NoPass.lean`: Modular closed form, `8 * n`-periodicity (Theorem 2), P/N-position characterizations, Figure 1 block structure, and global reverse-mex (Theorem 3) for all `1 ≤ n`.
- `Papers/arxiv_2605_14321/PassInitial.lean`: Tables 1–5, repaired prefix pattern theorem (Theorem 4, Equation (19)), and counterexample witnesses for literal sink-forbidden passing and 1-based prefix indexing.
- `Papers/arxiv_2605_14321/PassPeriodicBlocks.lean`: Tables 6–10, `P^{n-2}` and `Q^{n-2}` periodic block lemmas, and the `n = 3` Table 9 boundary witness.
- `Papers/arxiv_2605_14321/PassPeriodic.lean`: First periodic block (Theorem 5, Equation (24)), overlap agreement, and `8 * n`-periodicity for `12 * n + 9 ≤ x` (Theorem 6, Equation (28)).
- `Papers/arxiv_2605_14321/PassReverseMex.lean`: Pass-free three-term recurrence (Equation (17)), tail reverse-mex (Theorem 7, Equations (18) and (33)), and joint non-vacuity witness at `n = 3`.
- `Papers/arxiv_2605_14321/Conjectures.lean`: Loop-modular shift (`loopShift`), P-position distance (`subtractionDist`), Conjectures 1–3, and counterexamples (under standard Lean axioms) to Conjecture 1 and Conjecture 3.

## Key Declarations

| Source item (`subtraction.tex`) | Lean declaration (`Papers.arxiv_2605_14321.`) | Status |
|:--- |:--- |:--- |
| Definitions 1, 3, 5 | `subtractionSet`, `subtractionNim`, `subtractionNim_adj_iff` | Proved |
| Definition 2, Theorem 1 | `grundy_eq_zero_iff_isPPosition_general`, `grundyNoPass_eq_zero_iff_isPPosition`, `grundyNoPass_ne_zero_iff_isNPosition` | Proved |
| Definition 8 | `hasReverseMex`, `Digraph.IsReverseMex` | Proved |
| Figure 1 | `grundyNoPass_map_range_first_four_n`, `grundyNoPass_map_range_second_four_n`, `grundyNoPass_map_range_eight_n`, `grundyNoPass_map_range_period_block` | Proved |
| Theorem 2 (Equations (1)–(4)) | `grundyNoPass_period_block0`–`grundyNoPass_period_block3`, `grundyNoPass_eq_mod` | Proved (`1 ≤ n`) |
| Theorem 3 | `grundyNoPass_reverseMex`, `hasReverseMex_subtractionNim` | Proved (`1 ≤ n`) |
| Definition 9, Equation (16) | `subtractionNimPass`, `grundyWithPass`, `grundyWithPass_one_eq_mex` | Proved (see `## Formalization Notes`) |
| Tables 1–5 | `grundyWithPass_one_table1`–`grundyWithPass_one_table5` | Proved |
| Definition 10, Theorem 4 (Equation (19)) | `initialPatternWord`, `initialPattern_eq`, `initialPattern_one_start_ne` | Repaired (`0 ≤ k ≤ 12n+8`) |
| Tables 6–10 | `grundyWithPass_one_table6`–`grundyWithPass_one_table10`, `grundyWithPass_three_table9_mismatch` | Proved (`4 ≤ n` on Tables 6, 9) |
| Definition 11, Theorem 5 (Equation (24)) | `periodicPatternWord`, `periodicPattern_first`, `grundyWithPass_eq_getElem_periodicPatternWord` | Proved (`3 ≤ n`) |
| Theorem 6 (Equation (28)) | `grundyWithPass_periodic`, `grundyWithPass_add_eight_n_mul`, `periodicPattern_shift` | Proved (`3 ≤ n`) |
| Equation (17) | `grundyWithPass_tail_eq_three_mex` | Proved (`3 ≤ n`) |
| Theorem 7 (Equations (18), (33)) | `grundyWithPass_reverseMexFrom`, `isReverseMexFrom_grundyWithPass` | Proved (`3 ≤ n`) |
| Definitions 12–13, Conjectures 1–3 (Section 4) | `loopShift`, `subtractionDist`, `ConjectureOne`, `ConjectureTwo`, `ConjectureThreeA`/`B`/`III`, `not_forall_conjectureOne`, `not_forall_conjectureThreeA`/`B`/`III` | Formalized + disproved (`Conj. 1, 3`) |
