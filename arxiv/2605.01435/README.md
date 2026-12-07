# Formalization of `arXiv:2605.01435v1`: Variants of Wythoff's Games with Different Terminal Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma, and
theorem in **Kahori Komaki, Ryohei Miyadera, and Aoi Murakami**, *"Variants of Wythoff's Games with
Different Terminal Sets"* (`arXiv:2605.01435v1`, `variant_of_Wythoff.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2605_01435` and are built directly on the shared
impartial-game digraph, Fibonacci word, and Beatty/golden-ratio infrastructure in `PaperLib` and
`Mathlib`.

## Module Overview

- [`Papers/arxiv_2605_01435.lean`](Papers/arxiv_2605_01435/) — root export module importing the four
  submodules below.
- [`Game.lean`](Papers/arxiv_2605_01435/Game.lean) — Sections 1–2 and coordinate lemmas:
  - Horizontal/vertical/diagonal moves (`wythoffM1`, `wythoffM2`, `wythoffM3`, `wythoffMove`),
    triangular terminal set (`wythoffTerminalSet`), and game digraphs (`wythoffDigraph`,
    `wythoffVariantDigraph`), matching Definitions 1, 2, 3, and Remark 1.
  - Well-foundedness (`wythoffVariantDigraph_wellFounded_flip`), out-local finiteness
    (`wythoffVariantDigraph_isOutLocallyFinite`), coordinate swap isomorphism
    (`wythoffVariantSwapIso`), and Sprague–Grundy characterization
    (`wythoffVariant_grundy_eq_zero_iff_isPPosition`, `wythoffDigraph_grundy_eq_zero_iff_isPPosition`)
    corresponding to Definitions 4–6 and Theorem 1.
  - Coordinate uniqueness outside pairs of terminal positions
    (`wythoffVariant_isPPosition_eq_snd_of_eq_fst`, `wythoffVariant_isPPosition_eq_fst_of_eq_snd`),
    refutation of unconstrained coordinate uniqueness on `(0, 0)` and `(0, 1)`
    (`wythoffVariant_isPPosition_not_unique_on_terminal`), and row/column P-position existence
    (`wythoffVariant_exists_isPPosition_fst`, `wythoffVariant_exists_isPPosition_snd`),
    corresponding to Lemma 5.
- [`FibonacciWord.lean`](Papers/arxiv_2605_01435/FibonacciWord.lean) — Section 3 and sequence
  foundations:
  - Binary Fibonacci words `S_n` (`fibWordS`), substitutions `σ` and `ρ` (`substSigma`,
    `substRho`), single-copy blocks `C_{i,1}` (`blockOne`, `prefixOne`), and Knuth's
    floor-difference formula (`floor_div_goldenRatio_diff_eq_fibonacciWord`,
    `floor_mul_goldenRatio_diff_eq_fibonacciWord`, `blockOne_getElem_eq_floor_mul_goldenRatio`,
    `sum_take_blockOne_eq_floor_sub`) bridged to `List.fibonacciWord` and `List.fibonacciWordIter`.
  - General `k`-copy blocks `C_i^(k)`, `D_i^(k)` (`blockC`, `blockD`, `substRho_blockD`,
    `length_blockC`, `length_blockD`, `sum_blockC`, `sum_blockD`), cumulative sequences `c_n^(k)`,
    `d_n^(k)`, `a_n^(k)`, `b_n^(k)` (`seqC`, `seqD`, `seqA`, `seqB`) with monotonicity and `b_n = a_n + n + k`
    identities, plus `blockC_five_three_ne_append` disproving the intermediate list equality Eq. (5).
- [`Sequences.lean`](Papers/arxiv_2605_01435/Sequences.lean) — Block endpoints, closed-form formulas, step patterns, and
  partitions (Sections 4–5):
  - `k = 5` specializations of Lemma 1 (`length_blockC_five`, `length_blockD_five`,
    `sum_blockC_five`, `sum_blockD_five`).
  - Lemma 2 (`seqB_eq_seqA_add_five`, `seqA_block_endpoint`,
    `seqB_block_endpoint`, `seqA_five_block_endpoint`, `seqB_five_block_endpoint`).
  - Non-recursive closed-form formulas `seqA_formula`, `seqB_formula` (Theorem 4),
    and `seqA_five_formula`, `seqB_five_formula` (Theorem 2), together with
    `seqA_formula_counterexample_k1` and `seqA_formula_counterexample_k2` refuting the literal
    `0 ≤ h ≤ 4` copy-paste bound in Theorem 4 (i) while proving the sharp bound
    `0 ≤ h ≤ k - 1`.
  - Sharp step-difference characterization (`seqA_succ_sub_eq_one_or_two`,
    `seqA_sub_prev_eq_one_or_two`, `seqB_succ_sub_of_seqA_succ_sub_eq_one`,
    `seqB_succ_sub_of_seqA_succ_sub_eq_two`) and counterexample `seqA_five_sub_counterexample` to the
    reversed subtraction order in Lemma 4.
  - Full generalization and `k = 5` specializations of all five parts of Lemma 3
    (`seq_step_three_of_eq`, `seq_step_two_of_eq`,
    `seqA_union_seqB_block`, `seqA_disjoint_seqB_block`, `seqA_disjoint_seqB`,
    `seqA_union_seqB_eq_Ici`, `seq_five_step_three_of_eq`, `seq_five_step_two_of_eq`,
    `seqA_five_union_seqB_five_block`, `seqA_five_disjoint_seqB_five_block`,
    `seqA_five_disjoint_seqB_five`, `seqA_five_union_seqB_five`).
- [`Main.lean`](Papers/arxiv_2605_01435/Main.lean) — Candidate P-position sets and main characterization theorems:
  - `wythoffVariantP0`, `wythoffVariantP1`, `wythoffVariantP2`, `wythoffVariantP` (Definitions 7
    and 8).
  - Diagonal non-reachability (`not_mem_wythoffVariantP_of_mem_wythoffM3_left`,
    `not_mem_wythoffVariantP_of_mem_wythoffM3_right`, and `k = 5` specializations, Lemma 6).
  - Main characterization theorems for every `k ≥ 1` and `k = 5` (Theorems 3 and 5):
    `wythoffVariant_isPPosition_iff_mem_wythoffVariantP`,
    `wythoffVariant_grundy_eq_zero_iff_mem_wythoffVariantP`, and
    `wythoffVariant_five_isPPosition_iff` (`variant_of_Wythoff.tex:542-544, 851-853`).
  - Concrete Tables 1–2 and diagram verification (`seqA_seqB_five_small`,
    `wythoffVariant_five_small_witnesses`), plus inductive strip reachability `wythoffQ`,
    `wythoffQ_reach_wythoffVariantP`, `wythoffQ_five_base_reach_wythoffVariantP`,
    `wythoffQ_step_case1`, and `wythoffQ_step_case2`.

## Formalization Notes

The notes below record all mathematical discrepancies found while formalizing Kahori Komaki, Ryohei
Miyadera, and Aoi Murakami, *"Variants of Wythoff's Games with Different Terminal Sets"*
(`arXiv:2605.01435v1`, `variant_of_Wythoff.tex`), together with the
corresponding Lean 4 counterexamples and amended statements. All four substantive items are local,
repairable discrepancies; every main theorem in the paper holds as stated for all `k ≥ 1` (and
`k = 5`) and is proved under standard Lean axioms.

### 1. Reversed Subtraction Sign in Lemma 4 (`variant_of_Wythoff.tex:491-496`)

- **Preprint statement**: Lemma 4 states:
  - (i) $a_{n-1} - a_n = 1$ or $2$;
  - (ii) if $a_{n-1} - a_n = 1$, then $b_{n-1} - b_n = 2$;
  - (iii) if $a_{n-1} - a_n = 2$, then $b_{n-1} - b_n = 3$ (the source also labels both (ii) and (iii) as `(ii)`).
- **Issue**: Because $\{a_n\}$ and $\{b_n\}$ are strictly increasing (`a_1 < a_2 < ...`, `b_1 < b_2 < ...`),
  the subtraction order is reversed: $a_{n-1} - a_n \in \{-1, -2\}$ and $b_{n-1} - b_n \in \{-2, -3\}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_01435.seqA_five_sub_counterexample` (`Sequences.lean`): proves
    `(seqA 5 1 : ℤ) - seqA 5 2 = -1`.
  - `seqA_succ_sub_eq_one_or_two`, `seqA_sub_prev_eq_one_or_two`,
    `seqB_succ_sub_of_seqA_succ_sub_eq_one`, and `seqB_succ_sub_of_seqA_succ_sub_eq_two`
    (`Sequences.lean`): prove the sharp forward differences `a_{n+1} - a_n ∈ {1, 2}` (and
    `a_n - a_{n-1} ∈ {1, 2}` for `n ≥ 2`) with `b_{n+1} - b_n = 2` or `3`.

### 2. Unconstrained Coordinate Uniqueness in Lemma 5 (i) (`variant_of_Wythoff.tex:504-505`)

- **Preprint statement**: Lemma 5 (i) states that for any two
  $\mathcal{P}$-positions $(x,y)$ and $(z,w)$, if $x = z$ then $y = w$, and if $y = w$ then
  $x = z$.
- **Issue**: Every position $(x,y)$ in the terminal set $\{x + y \le k\}$ is a sink and hence a
  $\mathcal{P}$-position. When $k \ge 1$, two distinct terminal positions can share a coordinate,
  because no legal move goes from one terminal position to another.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_01435.wythoffVariant_isPPosition_not_unique_on_terminal` (`Game.lean`):
    proves that for every `k ≥ 1`, `(0, 0)` and `(0, 1)` are both P-positions of
    `wythoffVariantDigraph k` sharing first coordinate `0` with `0 ≠ 1`.
  - `wythoffVariant_isPPosition_eq_snd_of_eq_fst` and
    `wythoffVariant_isPPosition_eq_fst_of_eq_snd` (`Game.lean`): prove the sharp uniqueness
    condition `k < x + y ∨ k < z + w` (at least one of the two positions is non-terminal), which is
    also all that is needed in the finiteness step of Lemma 5 (ii).

### 3. Copy-Paste Bound $0 \le h \le 4$ in Theorem 4 (i) (`variant_of_Wythoff.tex:823`)

- **Preprint statement**: Theorem 4 (i) writes the formula for
  $a_{k(F_{n+1}-1)+h F_n + t + 1}$ with $0 \le h \le 4$ (copied from the $k = 5$ Theorem 2),
  whereas part (ii) immediately below writes $0 \le h \le k - 1$.
- **Issue**: For $1 \le k \le 4$, letting $h = 4$ (or even $h = k$) exceeds the $k$-copy block
  $C_n^{(k)}$ and shifts the index into $C_{n+1}^{(k)}$, falsifying the right-hand side; for
  $k \ge 6$, $0 \le h \le 4$ omits the blocks $5 \le h \le k - 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_01435.seqA_formula_counterexample_k1` and
    `seqA_formula_counterexample_k2` (`Sequences.lean`): prove that for `(k, n, h, t) = (1, 1, 1, 1)`
    and `(2, 1, 2, 1)` (both satisfying `0 ≤ h ≤ 4` and `1 ≤ t ≤ F_n`), the formula in Theorem 4 (i)
    evaluates to `4 ≠ 5` and `6 ≠ 7` respectively.
  - `seqA_formula` (`Sequences.lean`): proves the sharp formula for all `k ≥ 1` and `h ≤ k - 1`,
    matching part (ii) (`seqB_formula`).

### 4. Ordered Concatenation Identity Eq. (5) in the Proof of Lemma 1 (`variant_of_Wythoff.tex:347`)

- **Preprint proof text**: Eq. (5) in the proof of Lemma 1 states
  $C_{i+2} = C_i \uplus C_{i+1}$ and $D_{i+2} = D_i \uplus D_{i+1}$ for the 5-copy blocks $C_i$
  and $D_i$.
- **Issue**: While the single-copy blocks satisfy the Fibonacci-word recurrence
  $C_{i+2,1} = C_{i+1,1} \uplus C_{i,1}$ (note also the reversed order for $i \ge 2$), the $5$-copy
  blocks $C_i = C_{i,1}^5$ are powers of single-copy blocks and do not equal the ordered
  concatenation $C_i \uplus C_{i+1}$ or $C_{i+1} \uplus C_i$ as lists (for instance, $C_1 = [1,1,1,1,1]$
  and $C_2 = [2,2,2,2,2]$, whereas $C_3 = [2,1,2,1,2,1,2,1,2,1]$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_01435.blockC_five_three_ne_append` (`FibonacciWord.lean`): proves
    `blockC 5 3 ≠ blockC 5 1 ++ blockC 5 2`.
  - `blockOne_add_two` (`FibonacciWord.lean`): proves the exact single-copy concatenation recurrence
    `blockOne (i + 2) = blockOne (i + 1) ++ blockOne i` (`i ≥ 1`), from which all length and sum
    identities in Lemma 1 (`length_blockC`, `length_blockD`, `sum_blockC`, `sum_blockD`) follow
    directly.

### 5. Minor Typographical Notes (Non-Mathematical)

- `variant_of_Wythoff.tex:341`: Lemma 1 (iii) prints `d_k : c_k ∈ D_i` for `d_k : d_k ∈ D_i`
  (line 351 writes the intended `d_k ∈ D_i`).
- `variant_of_Wythoff.tex:525`: Lemma 6 (ii) prints `P_{5,12}` instead of `P_{5,2}`.
- `variant_of_Wythoff.tex:785`: Figure 17 (`inductionlast2.eps`) reuses the LaTeX label
  `inductionlast1` from Figure 12 (`inductionlast1.eps`).

## Source & Attribution

- **Title**: *Variants of Wythoff's Games with Different Terminal Sets*
- **Author(s)**: Kahori Komaki, Ryohei Miyadera, Aoi Murakami
- **Copyright**: Copyright © 2026 Kahori Komaki, Ryohei Miyadera, Aoi Murakami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01435 (`arXiv:2605.01435v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
