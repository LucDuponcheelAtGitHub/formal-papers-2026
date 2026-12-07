# Overpartitions with Repeated Smallest Non-Overlined Part

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amita Malik and Rishabh Sarma, *"Overpartitions with repeated smallest non-overlined part"* (`arXiv:2601.15601v2`).

## Formalization Notes

Source file: `paper.tex` (`arXiv:2601.15601v2`, Amita Malik and Rishabh Sarma, *"Overpartitions with repeated smallest non-overlined part"*).

All main theorems (Theorems 1.1–1.3 and 2.1–2.7) and Section 4 corollaries (Corollaries 4.1–4.4) are mathematically sound and are proved as stated. The following minor typographical slips appear in the compiled Section 4 exposition.

### 1. Lower summation index `n = 1` instead of `n = 0` in four Section 4 generating functions

- **Locations**: Section 4 (`paper.tex`, lines 528, 531, 533, and 569):
  1. Line 528: $\sum_{n=1}^{\infty} \overline{p}(n) q^n = \frac{(-q; q)_{\infty}}{(q; q)_{\infty}}$
  2. Line 531: $\sum_{n=1}^{\infty} \overline{p}_e(n) q^n = \frac{(-q^2; q^2)_{\infty}}{(q^2; q^2)_{\infty}}$
  3. Line 533: $\sum_{n=1}^{\infty} \overline{p}_o(n) q^n = \frac{(-q; q^2)_{\infty}}{(q; q^2)_{\infty}}$
  4. Line 569: $\frac{(q; q^2)_{\infty}}{(-q^3; q^2)_{\infty}} = \sum_{n=1}^{\infty} \overline{p}_{ou}'(n) q^n$
- **Issue**: In each of these four overpartition classes, the empty overpartition of $0$ contributes a constant term equal to $1$ ($\overline{p}(0) = \overline{p}_e(0) = \overline{p}_o(0) = \overline{p}_{ou}'(0) = 1$, matching the value $1$ of each infinite product at $q = 0$). Starting the sum at $n = 1$ omits this constant term, so for every $q$ with $\|q\| < 1$ the left-hand sum and right-hand infinite product differ by $1$ and are never equal. (The paper's subsequent coefficient comparisons in Corollaries 4.1–4.4 are unaffected because they extract coefficients of $q^n$ for $n > 1$ or $n > 2$, and the rearranged identities at lines 541, 560, and 573 — as well as Corollary 4.2 at lines 551–555 — implicitly use the $n \ge 0$ series.)
- **Formal counterexamples** (in `Papers/arxiv_2601_15601/Applications.lean`, holding for every `q` with `‖q‖ < 1` in any complete normed field):
  - `Papers.arxiv_2601_15601.counterexample_sec4_overpartition_lower_index`
  - `Papers.arxiv_2601_15601.counterexample_sec4_evenOverpartition_lower_index`
  - `Papers.arxiv_2601_15601.counterexample_sec4_oddOverpartition_lower_index`
  - `Papers.arxiv_2601_15601.counterexample_sec4_oddNoNonOverlinedOneDiff_lower_index`
- **Corrected statements** (proved in `Papers/arxiv_2601_15601/OverpartitionGenFun.lean`): each sum starts at $n = 0$:
  - `Papers.arxiv_2601_15601.tsum_overpartitionCount`
  - `Papers.arxiv_2601_15601.tsum_evenOverpartitionCount`
  - `Papers.arxiv_2601_15601.tsum_oddOverpartitionCount`
  - `Papers.arxiv_2601_15601.tsum_oddNoNonOverlinedOneDiffCount`

### 2. Typographical slip in the Corollary 4.4 numerical illustration (`B_e(1, 3)` vs `B_o(1, 3)`)

- **Location**: Section 4 (`paper.tex`, line 668):
  *"Similarly, the sole overpartition in $B_e(1, 3)$ is $3$ and the ones in $B_e(1, 3)$ are $2 + 1, \overline{2} + 1$."*
- **Issue**: The second occurrence of $B_e(1, 3)$ is a misprint for $B_o(1, 3)$: the overpartitions $2 + 1$ and $\overline{2} + 1$ each have $1$ part strictly greater than their smallest non-overlined part $1$ (an odd count), so they belong to $B_o(1, 3)$, giving $b_e(1, 3) = 1$ and $b_o(1, 3) = 2$ (and hence $\overline{\mathrm{spt}}1_o'(3) = 1 - 2 = -1$, as used in the display at line 669).
- **Formal verification** (in `Papers/arxiv_2601_15601/Applications.lean`):
  - `Papers.arxiv_2601_15601.example_cor_4_4_B_counts` proves `sptOddEvenCount 1 3 = 1 ∧ sptOddOddCount 1 3 = 2` (together with `sptOddEvenCount 1 5 = 3 ∧ sptOddOddCount 1 5 = 4`).

## Source & Attribution

- **Title**: *Overpartitions with repeated smallest non-overlined part*
- **Author(s)**: Amita Malik, Rishabh Sarma
- **Copyright**: Copyright © 2026 Amita Malik, Rishabh Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15601 (`arXiv:2601.15601v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, generating-function identity, main theorem (Theorems 1.1–1.3 and Theorems 2.1–2.7), Section 4 application (Corollaries 4.1–4.4), and tabular/numerical example in `paper.tex` (`arXiv:2601.15601v2`).

- **Canonical carriers**: Overpartition classes are built directly on `Nat.Partition` and `Nat.Partition.overpartitions` / `Nat.Partition.oddOverpartitions`, distinct partitions use `Nat.Partition.distincts`, and finite/infinite $q$-Pochhammer symbols use `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`, with analytic $q$-series evaluations proved via the $q$-binomial theorem (`QCalculus.hasSum_qBinomial`) and the Andrews–Subbarao–Vidyasagar summation formula (`QCalculus.tsum_andrewsSubbaraoVidyasagar`).
- **Formalization notes**: Minor lower-index slips in four Section 4 generating-function displays ($n = 1$ instead of $n = 0$) and a prose notation slip ($B_e(1, 3)$ printed twice instead of $B_e(1, 3)$ and $B_o(1, 3)$) are documented with machine-checked counterexamples and corrected statements in `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2601_15601` and are exported through `Papers/arxiv_2601_15601.lean`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2601_15601/Defs.lean` | Combinatorial overpartition classes (`sptOverpartitions`, `sptOddOverpartitions`, `sptDistincts`, Section 4 subclasses including `noNonOverlinedOneTwoOverpartitions`), signed counting functions, and recursive/closed-form rational coefficient functions (`abPoly`, `pBar`, `vBar`, `wBar`, `tBar`). |
| `Papers/arxiv_2601_15601/OverpartitionGenFun.lean` | Signed generating functions on $\|q\| < 1$ for arithmetic-progression distinct partitions, unrestricted partitions, and overpartitions, specializing to $\overline{p}(n)$, $\overline{p}_e(n)$, $\overline{p}_o(n)$, no-non-overlined-$1$ overpartitions ($\overline{p}_u(n)$), $\overline{p}_{ou}(n)$, and $\overline{p}_{ou}'(n)$. |
| `Papers/arxiv_2601_15601/QSeriesIdentities.lean` | Analytic $q$-series evaluations of Section 3 for Andrews–Bachraoui's series and the four Malik–Sarma generating series on $\|q\| < 1$. |
| `Papers/arxiv_2601_15601/RationalClosedForms.lean` | Closed rational formulas for $P_k(q)$ (Theorem 1.2), $\overline{P}_k(q)$ (Theorem 2.2), $\overline{V}_k(q)$ and $\overline{W}_k(q)$ (Theorem 2.5), and $\overline{T}_k(q)$ (Theorem 2.7), together with concrete rational evaluations at $q = 1/2$. |
| `Papers/arxiv_2601_15601/SptGenFun.lean` | Bijective decompositions by smallest non-overlined part and Section 1 combinatorial generating functions for $\mathrm{spt}k_d$, $\overline{\mathrm{spt}}k$, $\overline{\mathrm{spt}}k'$, $\overline{\mathrm{spt}}k_o$, and $\overline{\mathrm{spt}}k_o'$. |
| `Papers/arxiv_2601_15601/MainTheorems.lean` | Complete statements and proofs of Theorem 1.1 (`theorem_1_1`), Theorem 1.3 (`theorem_1_3`, `theorem_1_3_nat`), Theorem 2.1 (`theorem_2_1`), Theorem 2.2 (`theorem_2_2`), Theorem 2.3 (`theorem_2_3`), Theorem 2.4 (`theorem_2_4`), Theorem 2.5 (`theorem_2_5`), Theorem 2.6 (`theorem_2_6`), and Theorem 2.7 (`theorem_2_7`). |
| `Papers/arxiv_2601_15601/Applications.lean` | Section 4 $\overline{p}_{uu}$ generating function, rearranged $k = 1$ and $k = 2$ generating functions, Corollaries 4.1–4.4 (`corollary_4_1`, `corollary_4_2`, `corollary_4_3`, `corollary_4_4`), Table 1 & Table 2 and Corollary 4.2 & 4.4 concrete numerical verifications, and Section 4 lower-index counterexamples. |
