# Half-flips are 5-avoidable (`arXiv:2605.18811v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pascal Ochem, *Half-flips are 5-avoidable* (`arXiv:2605.18811v2` /
`arXiv:2605.18811`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Formalization Notes

The notes below record two minor intermediate overstatements in Section 3 of Pascal Ochem,
*Half-flips are 5-avoidable* (`arXiv:2605.18811v2` / `arXiv:2605.18811`,
`main.tex`). Neither affects the validity of Theorem 1 or its
optimality bounds; both are repaired at their sharp thresholds with machine-checked counterexamples
on the paper's actual words and morphisms under standard Lean axioms.

---

### 1. Modulo-`7` synchronization length for $f_2(m^\omega(\mathtt{0}))$ (`main.tex:165–166`)

- **Compiled source statement (`main.tex`, lines 165–166,
  `arXiv:2605.18811v2`)**:
  > *"Also, we can check that for every factor $t$ of $f_2(m^\omega(\texttt{0}))$ of length 6,
  > all the occurrences of $t$ have the same position modulo 7."*

- **Discrepancy and compiling counterexamples**:
  In $f_2(m^\omega(\mathtt{0}))$ (`Papers.arxiv_2605_18811.f2Word`), factors of length $6$ (and
  even up to length $8$) do not determine a unique starting position modulo $7$. Because
  $m(\mathtt{0})$ begins with $\mathtt{024130124\dots}$, we have
  $(m^\omega(\mathtt{0})_0, m^\omega(\mathtt{0})_1) = (\mathtt{0}, \mathtt{2})$ with
  $f_2(\mathtt{0}) f_2(\mathtt{2}) = \mathtt{0000001\,0010011}$ and
  $(m^\omega(\mathtt{0})_6, m^\omega(\mathtt{0})_7) = (\mathtt{1}, \mathtt{2})$ with
  $f_2(\mathtt{1}) f_2(\mathtt{2}) = \mathtt{0101001\,0010011}$. Consequently, the length-$8$
  factor $t_8 = \mathtt{01001001}$ (and its length-$6$ prefix $t_6 = \mathtt{010010}$) occurs in
  $f_2(m^\omega(\mathtt{0}))$ both at index $5 \equiv 5 \pmod{7}$ and at index
  $7 \cdot 6 + 2 = 44 \equiv 2 \pmod{7}$:
  - `Papers.arxiv_2605_18811.counterexample_f2Word_len6_not_sync_mod7`
    (`Papers/arxiv_2605_18811/BinaryTernary.lean`)
  - `Papers.arxiv_2605_18811.counterexample_f2Word_len8_not_sync_mod7`
    (`Papers/arxiv_2605_18811/BinaryTernary.lean`)

- **Formalization**:
  Synchronization modulo $7$ holds for every factor $t$ of $f_2(m^\omega(\mathtt{0}))$ of length
  $|t| \ge 9$, proved in `Papers.arxiv_2605_18811.unique_mod7_of_len9_f2Word`
  (`Papers/arxiv_2605_18811/FiniteChecks.lean`). Since the Section 3 period-descent step applies to
  half-flip periods $p > 500$ (and in our formalization already for all $p \ge 14 \ge 9$), the
  synchronization congruence $7 \mid p$ (`Papers.arxiv_2605_18811.dvd_7_and_mod_eq_of_halfFlip_f2Word`)
  and Theorem 1.3 (`Papers.arxiv_2605_18811.isHalfFlipAvoidable_four_two`) follow unchanged.

---

### 2. Shared length-`4` suffix of $f_3(\mathtt{1})$ and $f_3(\mathtt{4})$ (`main.tex:169–170, 174`)

- **Compiled source statement (`main.tex`, lines 169–170 and 174,
  `arXiv:2605.18811v2`)**:
  > *"Now, if $a$ and $b$ are distinct letters, then $f_3(a)$ and $f_3(b)$ have distinct prefixes
  > (resp. suffixes) of length 4. ... Here there are no identical prefixes or suffixes that need to
  > be handled."*

- **Discrepancy and compiling counterexample**:
  From the definition of $f_3$ (`main.tex:141, 144`),
  $f_3(\mathtt{1}) = \mathtt{0102122}$ and $f_3(\mathtt{4}) = \mathtt{0002122}$ share the same
  length-$4$ suffix $\mathtt{2122}$:
  - `Papers.arxiv_2605_18811.counterexample_f3Block_suffix4_not_injective`
    (`Papers/arxiv_2605_18811/BinaryTernary.lean`)

- **Formalization**:
  Across `Fin 5`, $\{\mathtt{1}, \mathtt{4}\}$ is the unique pair of distinct letters sharing a
  length-$4$ suffix under $f_3$ (`Papers.arxiv_2605_18811.f3Block_suffix4_eq_iff` in
  `Papers/arxiv_2605_18811/FiniteChecks.lean`), while length-$4$ prefixes of $f_3$ and both
  length-$4$ prefixes and suffixes of $f_2$ are strictly injective. Exactly as in Section 2
  (`main.tex:123–126`), $\mathtt{1}$ and $\mathtt{4}$ are non-consecutive modulo $5$, so for any
  nonempty factor $U$, $\mathtt{1}U$ and $\mathtt{4}U$ cannot both occur as factors of
  $m^\omega(\mathtt{0})$ (`Papers.arxiv_2605_18811.not_both_left_ext_one_four_ochemWord`). Thus
  left extensions by length-$4$ suffixes of $f_3$ remain unique on nonempty factors of
  $m^\omega(\mathtt{0})$ (`Papers.arxiv_2605_18811.left_ext_unique_f3Block`), and Theorem 1.2
  (`Papers.arxiv_2605_18811.isHalfFlipAvoidable_two_three`) holds in full.

## Source & Attribution

- **Title**: *Half-flips are 5-avoidable*
- **Author(s)**: Pascal Ochem
- **Copyright**: Copyright © 2026 Pascal Ochem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18811 (`arXiv:2605.18811v2` / `arXiv:2605.18811`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

A finite or right-infinite word contains a **half-flip of period $p \ge 1$** if there exist words
$u, v$ of equal length $|u| = |v| = p$ such that both $u v$ and $v u$ occur as contiguous factors.
A **$k$-half-flip** is a half-flip of period $p \ge k$, and $k$-half-flips are **$q$-avoidable**
(`InfiniteWord.IsHalfFlipAvoidable k q`) if there exists a right-infinite word
$w : \mathbb{N} \to \mathrm{Fin}\,q$ avoiding $k$-half-flips.

Every definition, explicit uniform morphism, synchronization argument, period-descent lemma, main
avoidability theorem, and backtracking optimality bound in `arXiv:2605.18811v2` is formalized and
proved under standard Lean axioms:

1. **Theorem 1.1 — `1`-half-flips are `5`-avoidable**
   (`Papers.arxiv_2605_18811.isHalfFlipAvoidable_one_five`,
   `Papers.arxiv_2605_18811.avoidsHalfFlips_ochemWord`):
   the fixed point $m^\omega(\mathtt{0}) : \mathbb{N} \to \mathrm{Fin}\,5$ (`ochemWord`) of Ochem's
   `95`-uniform prolongable morphism `ochemMorphism` avoids all half-flips (`k = 1`).
2. **Theorem 1.2 — `2`-half-flips are `3`-avoidable**
   (`Papers.arxiv_2605_18811.isHalfFlipAvoidable_two_three`,
   `Papers.arxiv_2605_18811.avoidsHalfFlips_f3Word`):
   the `7`-uniform morphic image $f_3(m^\omega(\mathtt{0})) : \mathbb{N} \to \mathrm{Fin}\,3$
   (`f3Word`) avoids `2`-half-flips (while containing `[0, 0]` of period `1` at index `0`,
   `hasHalfFlipOfPeriod_one_f3Word`).
3. **Theorem 1.3 — `4`-half-flips are `2`-avoidable**
   (`Papers.arxiv_2605_18811.isHalfFlipAvoidable_four_two`,
   `Papers.arxiv_2605_18811.avoidsHalfFlips_f2Word`):
   the `7`-uniform morphic image $f_2(m^\omega(\mathtt{0})) : \mathbb{N} \to \mathrm{Fin}\,2$
   (`f2Word`) avoids `4`-half-flips (while containing `[0, 0, 0, 0, 0, 0]` of period `3` at
   index `0`, `hasHalfFlipOfPeriod_three_f2Word`).
4. **Combined Theorem 1 & Complete `(k, q)` Classification**
   (`Papers.arxiv_2605_18811.thm_main`,
   `Papers.arxiv_2605_18811.isHalfFlipAvoidable_iff_thresholds`):
   combining Theorems 1.1–1.3 with the backtracking unavoidability bounds (`1`-half-flips over
   `≤ 4` letters at length `10`, `2`-half-flips over `≤ 2` letters at length `9`, `3`-half-flips
   over `2` letters at length `65`, and `k ≥ 1` over `≤ 1` letter) yields the exact equivalence for
   all `k, q : ℕ`:
   $$\mathrm{IsHalfFlipAvoidable}(k, q) \iff q \ge 5 \lor (q \ge 3 \land k \ge 2) \lor (q \ge 2 \land k \ge 4).$$

## Module Structure

- `PaperLib/Combinatorics/Words/HalfFlip.lean`: paper-independent definitions and API for finite
  and right-infinite half-flips (`List.HasHalfFlipOfPeriod`, `List.ContainsHalfFlip`,
  `List.AvoidsHalfFlips`, `InfiniteWord.HasHalfFlipOfPeriod`, `InfiniteWord.ContainsHalfFlip`,
  `InfiniteWord.AvoidsHalfFlips`, `InfiniteWord.IsHalfFlipAvoidable`), hetero-alphabet uniform
  block expansions (`List.expandUniform`, `InfiniteWord.applyUniform`), and small-alphabet
  unavoidability base cases.
- `Papers/arxiv_2605_18811/Defs.lean`: explicit morphisms and infinite words (`cWord`,
  `ochemMorphism`, `ochemWord`, `f3Block`, `f3Word`, `f2Block`, `f2Word`), short-factor sets
  (`ochemFactors2`, `ochemFactors3`, `ochemFactors4`), and the mod-`5` transition and
  consecutive-letter extension theorems (`two_letter_factor_ochemWord_step`,
  `right_ext_consecutive_ochemWord`, `left_ext_consecutive_ochemWord`,
  `not_both_right_ext_zero_three_ochemWord`, `not_both_left_ext_one_four_ochemWord`).
- `Papers/arxiv_2605_18811/FiniteChecks.lean`: kernel-verified synchronization lemmas
  (`cWord_sync_ochemBlock`, `unique_mod95_of_len44_ochemWord`, `f3Block_sync_two_zero`,
  `two_zero_infix_of_len8_f3Word`, `unique_mod7_of_len8_f3Word`, `unique_mod7_of_len9_f2Word`),
  prefix/suffix discrimination classifications (`ochemBlock_prefix68_eq_iff`,
  `ochemBlock_suffix20_eq_iff`, `f3Block_prefix4_injective`, `f3Block_suffix4_eq_iff`,
  `f2Block_prefix4_injective`, `f2Block_suffix4_injective`), and base-case half-flip avoidance.
- `Papers/arxiv_2605_18811/UniformDescent.lean`: odd-modulus synchronization congruence
  (`dvd_period_and_mod_eq_of_sync`), uniform-block slice decomposition
  (`infSlice_applyUniform_decomp`), and the $\alpha + \beta \le q + 1$ period-descent theorems
  (`hasHalfFlipOfPeriod_of_applyUniform_prefix`, `hasHalfFlipOfPeriod_of_applyUniform_suffix`,
  `hasHalfFlipOfPeriod_of_applyUniform`).
- `Papers/arxiv_2605_18811/FiveAvoidable.lean`: Section 2 proof (`descent_ochemWord_gt_70`,
  `descent_ochemWord_le_70`, `descent_ochemWord_of_ge_190`,
  `not_hasHalfFlipOfPeriod_ochemWord_le_500`, `avoidsHalfFlips_ochemWord`,
  `isHalfFlipAvoidable_one_five`).
- `Papers/arxiv_2605_18811/Optimality.lean`: kernel-verified backtracking certificates proving
  `not_isHalfFlipAvoidable_one_four`, `not_isHalfFlipAvoidable_one_three`,
  `not_isHalfFlipAvoidable_two_two`, `not_isHalfFlipAvoidable_four_one`, and
  `not_isHalfFlipAvoidable_three_two`.
- `Papers/arxiv_2605_18811/BinaryTernary.lean`: Section 3 proofs (`avoidsHalfFlips_f3Word`,
  `isHalfFlipAvoidable_two_three`, `avoidsHalfFlips_f2Word`, `isHalfFlipAvoidable_four_two`,
  `thm_main`, `isHalfFlipAvoidable_iff_thresholds`), word-level period sharpness, and compiling
  counterexamples documented in `## Formalization Notes`.
- `Papers/arxiv_2605_18811.lean`: top-level umbrella module re-exporting all modules above.
