# Formalization of `arXiv:2609.28650` — *A parking function analog of the Schröder numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper:** Lucy Martinez and Doron Zeilberger, *A parking function analog of the Schröder numbers*
- **Source:** [arXiv:2609.28650](https://arxiv.org/abs/2609.28650) (dated `2026-09-23` in `SOURCE_LICENSE.txt`; compiled TeX: `main.tex`)
- **Umbrella module:** `Papers.arxiv_2609_28650` (`Papers/arxiv_2609_28650.lean`)
- **Dependencies:** `Mathlib`, `PaperLib.Combinatorics.ParkingFunction.Outcome`, and `PaperLib.Combinatorics.PermutationPattern.SchroderOrbit`
- **Status & Scope:** Complete, `sorry`-free formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) covering all definitions, examples, tables, lemmas, claims, propositions, and the Main Theorem in the compiled text of `main.tex`. External Maple scripts and unprinted cases mentioned in Sections 1 and 3 (such as `{123, 132}` and `{123, 231}` in `PWilfCases.txt`) lie outside the compiled paper and are not formalized.

## Formalization Notes

The notes below record statement discrepancies and proof-construction notes identified while formalizing Lucy Martinez and Doron Zeilberger, *A parking function analog of the Schröder numbers* ([arXiv:2609.28650](https://arxiv.org/abs/2609.28650), dated `2026-09-23` in `SOURCE_LICENSE.txt`), from `main.tex`.

Each numbered discrepancy below is witnessed by a compiling Lean counterexample on the paper's actual objects satisfying all standing assumptions, together with the corresponding repaired Lean formalization. Minor proof-construction and typographical notes whose surrounding theorem statements hold as written are summarized separately at the end.

---

### 1. Bi-Suffix Definition Ranges Over Interior Bi-Factors

1. **Source location:** `main.tex` (`arXiv:2609.28650`, 2026-09-23), Section 2.2, Definition 2.4 (`\label{def:suffix}`, lines 155–157):
   > Let $\pi=\pi_1\cdots \pi_n\in \mathfrak{S}_n$ be a parking permutation and $p=p_1p_2\cdots p_n\in[n]^n$ be its parking table. For $1\leq k \leq j \leq n$, we call a pair $(\tau, p')$ a *bi-suffix* of $\pi$ if $\tau=\pi_k\pi_{k+1}\cdots \pi_j \in[n]^{j-k+1}$, and $p'=p_kp_{k+1}\cdots p_j \in [n]^{j-k+1}$.

2. **Discrepancy & counterexamples:**
   Allowing $j \le n$ rather than fixing $j = n$ defines all contiguous *bi-factors* of $(\pi, p)$ rather than suffixes ending at position $n$. Every downstream definition ($B_n^{(m)}(\Pi)$ and $B_n^{(m+1)}(\Pi; (\tau, p'))$, lines 175–200), worked example (`\label{ex:bisuffixlength1}`, `2413` on line 203, Table 1), and lemma in Sections 2–4 assumes $j = n$:
   - For $n = 3$, $\pi = 132 \in \mathrm{Av}_3(123)$ has parking table $p = 121$. Under the literal $1 \le k \le j \le n$ wording, taking $k = j = 2$ yields the interior length-1 bi-factor $(3, 2)$, whereas $B_3^{(1)}(123) = \{(1, 1), (2, 1), (2, 2), (3, 3)\}$ (`\label{ex:bisuffixlength1}`, lines 278–294) does not contain $(3, 2)$.
   - For $n = 4$, $\pi = 3421 \in \mathrm{Av}_4(123)$ has parking table $p = 1211$. Taking $k = 2, j = 3$ yields the interior length-2 bi-factor $((4, 2), (2, 1))$, whose trailing entry is $(2, 1) \in B_4^{(1)}(123)$, whereas $((4, 2), (2, 1)) \notin B_4^{(2)}(123; (2, 1)) = \{((3, 2), (1, 1)), ((3, 2), (2, 1)), ((4, 2), (3, 1))\}$ (Lemma `\label{lem:lengthtwopairssuffixes}` and Table 1).

3. **Compiled Lean counterexamples (`Defs.lean`):**
   - `Papers.arxiv_2609_28650.biFactor` (models the literal $1 \le k \le j \le n$ contiguous factor)
   - `Papers.arxiv_2609_28650.biFactor_perm132_erratum_witness`
   - `Papers.arxiv_2609_28650.biFactor_perm3421_erratum_witness`

4. **Repaired Lean definitions & theorems (`Defs.lean`):**
   - `Papers.arxiv_2609_28650.biSuffix` (fixes $j = n$), with `Papers.arxiv_2609_28650.biFactor_right_eq_biSuffix` proving agreement when $j = n$, and `biSuffix1`, `biSuffix2`, `biSuffixSet`, `biSuffixNext`, `biSuffixSet1`, `biSuffixNext2`.

---

### 2. Summation Lower Bound in the $123$-Avoiding Recurrence Display (Line 236)

1. **Source location:** `main.tex` (`arXiv:2609.28650`, 2026-09-23), Section 3.1, line 236:
   > Therefore, if $i\geq 3$, then
   > $$|A_1(n,i)|=\sum_{h=1}^{n-1} |A_1(n-1,h)| + |A_1(n-1,i-1)|.$$

2. **Discrepancy & counterexample:**
   Line 231 establishes $|A_{21}(n, h, i)| = |A_1(n - 1, h - 1)|$ for $i + 1 \le h \le n$, which re-indexes to $\sum_{h=i}^{n-1} |A_1(n - 1, h)|$ rather than $\sum_{h=1}^{n-1} |A_1(n - 1, h)|$. Proposition `\label{prop:123recurrence}` (line 244) uses the correct lower limit $j = i$.
   - At $n = 3, i = 3$ (satisfying $n \ge 2$, $i \in [n]$, and $i \ge 3$), $A_1(3, 3) = \{213\}$ has cardinality $1$, whereas the line-236 right-hand side evaluates to
     $$\sum_{h=1}^{2} |A_1(2, h)| + |A_1(2, 2)| = (1 + 1) + 1 = 3 \neq 1.$$

3. **Compiled Lean counterexample (`Avoid123Scheme.lean`):**
   - `Papers.arxiv_2609_28650.erratum_line236_a123_counterexample`

4. **Repaired Lean theorem (`Avoid123Scheme.lean`):**
   - `Papers.arxiv_2609_28650.a123Last_rec` (proving the recurrence from Proposition `\label{prop:123recurrence}` with lower limit $j = i$).

---

### 3. Summation Lower Bound in the $\{1234, 2134\}$-Avoiding Recurrence Display (Line 424)

1. **Source location:** `main.tex` (`arXiv:2609.28650`, 2026-09-23), Section 4.1, line 424:
   > Therefore, if $i\geq 3$, then
   > $$|A_1(n,i)|=\sum_{h=1}^{n-1} |A_1(n-1,h)| + 2|A_1(n-1,i-1)|.$$

2. **Discrepancy & counterexample:**
   As in Section 3.1, re-indexing $\bigcup_{h=i+1}^n A_{21}(n, h, i)$ yields $\sum_{h=i}^{n-1} |A_1(n - 1, h)|$ rather than $\sum_{h=1}^{n-1} |A_1(n - 1, h)|$. The Proposition at line 433 uses the intended lower limit $j = i$.
   - At $n = 3, i = 3$ (satisfying $n \ge 2$, $i \in [n]$, and $i \ge 3$), $A_1(3, 3) = \{123, 213\}$ has cardinality $2$, whereas the line-424 right-hand side evaluates to
     $$\sum_{h=1}^{2} |A_1(2, h)| + 2|A_1(2, 2)| = (1 + 1) + 2 \cdot 1 = 4 \neq 2.$$

3. **Compiled Lean counterexample (`SchroderPermScheme.lean`):**
   - `Papers.arxiv_2609_28650.erratum_line424_a1234_counterexample`

4. **Repaired Lean theorem (`SchroderPermScheme.lean`):**
   - `Papers.arxiv_2609_28650.a1234Last_rec` (proving the recurrence from the Proposition at lines 428–437 with lower limit $j = i$).

---

### Proof Construction and Minor Notation Notes

Every remaining theorem, proposition, lemma, claim, and worked table in `main.tex` holds as stated under the suffix convention ($j = n$), including all six recurrence branches and the first ten sequence values $1, 3, 16, 89, 534, 3394, 22447, 152901, 1065508, 7560824$ in Section 4.2. The following points are confined to proof exposition or minor typographical slips:

- **Explicit witness construction in Lemma `\label{lem:lengthtwopairssuffixes}` (lines 323–328):**
  The lemma statement on lines 298–308 is completely valid (`Papers.arxiv_2609_28650.mem_biSuffixNext2_perm123_iff` in `Avoid123Scheme.lean`). However, in the proof's constructive direction (lines 323–328):
  - Line 326 constructs $\pi = n(n-1)\cdots(j+1)(j-1)\cdots(i+1)(i-1)\cdots 1\, j\, i$ without dependence on $s$. Because the $j - 2$ entries immediately to the left of $\pi_{n-1} = j$ are all smaller than $j$ and preceded (when $j < n$) by $j + 1 > j$, this construction always produces $\ell(\pi_{n-1} = j) = j - 1$, omitting witnesses for $1 \le s < j - 1$ (for example, at $n = 4, i = 1, r = 1, j = 3$, line 326 gives $\pi = 4231$ with parking table $1121$ and $s = 2 \neq 1$, whereas $\pi = 2431$ in Table `\ref{tab:bisuffixeslengthtwo}` line 340 realizes $s = 1$).
  - Lines 323–328 also omit an explicit witness construction for the $r > 1$ branch $(j, s) = (1, 1)$.
  In `Avoid123Scheme.lean`, `mem_biSuffixNext2_perm123_iff` instead proves realizability inductively via `biSuffix2_one_insert_step` and `biSuffix2_gt_one_insert_step`.
- **Minor proof and notation slips:**
  - **Line 171** (proof of deletion-multiplication lemma): writes $\prod_{i=1}^{n-1} w_i$ in place of $\prod_{i=1}^{n-1} \ell(w_i)$.
  - **Line 350** (Table `\label{tab:bisuffixeslengthtwo}`): prints an extra opening parenthesis in `$((1,3), ((1,3))$`.
  - **Line 421** (Section 4.1): omits the closing cardinality bar on the LHS and cardinality bars on the RHS in `$|A_{12}(n,j,i)=A_1(n-1,i-1)$` (twice).
  - **Line 449** (proof of Lemma `\label{lemm:item1-r1}`): writes $0 \le r_1 \le n - 1$ (statement line 446 has $2 \le r_1 \le n - 1$), $\pi_{k+2} = r_1 - 2$ instead of $r_1 - 1$, and $\pi_{n-2} = 2$ instead of $3$.
  - **Line 459** (proof of Lemma `\label{lemm:item2-decreasing}`): writes $\pi_a = 1, \pi_a, \pi_b, \pi_n = i$ in place of $\pi_a = 1, \pi_d, \pi_e, \pi_n = i$.
  - **Line 535** (Main Theorem proof, Case 1): cites `Lemma~\ref{ex:suffix1}` (an example label) in place of the unlabelled deletion-multiplication lemma (lines 163–168).
  - **Line 561** (Main Theorem proof, Case 4b): writes index $p_{r_1 - 1}$ in place of $p_{n - r_1 - 1}$ in the displayed vector $p$ (line 562 uses the intended $n - r_1 - 1$).
  - **Line 588** (Main Theorem proof, Case 5(b)(ii)): writes $r_{n-r+1}$ in place of $w_{n-r+1}$ in $\mathrm{red}(w)$.
  - **Line 594** (Main Theorem proof, Case 5(b)(ii)): writes $\mathrm{pk}(n, i, r) = \sum_{r_1=2}^{r-1} \frac{2r}{r-r_1} \mathrm{pk}(n-r_1, i-r_1, r-r_1)$ for the subcase (b)(ii) contribution alone before combining all three terms in lines 598–601.

## Source & Attribution

- **Title**: *A parking function analog of the Schröder numbers*
- **Author(s)**: Lucy Martinez, Doron Zeilberger
- **Source**: [https://arxiv.org/abs/2609.28650](https://arxiv.org/abs/2609.28650) (`arXiv:2609.28650v1`, dated `2026-09-23` in `SOURCE_LICENSE.txt`; no DOI supplied)
- **Copyright**: Copyright © 2026 Lucy Martinez and Doron Zeilberger (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_28650.lean` and `Papers/arxiv_2609_28650/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, examples, lemmas, propositions, and theorem proofs were translated into Lean 4 declarations with machine-checked proofs (and source discrepancies documented in `## Formalization Notes`). Original paper source files are not redistributed outside the source archive. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

1. **Word reduction, parking tables, and bi-suffixes (`Defs.lean`):**
   - Builds on `Combinatorics.parkingRunLength`, `Combinatorics.parkingTable`, `Combinatorics.parkPerm?`, `Combinatorics.parkingPerm`, `Equiv.Perm.ContainsPattern`, and `Equiv.Perm.AvoidsPattern`.
   - Defines word standardization `wordRed` and permutation reduction `redPerm`, subword restriction `subword`, position deletion `deletePos` / `deleteLast`, pattern avoidance preservation (`avoidsPattern_redPerm_subword`), parking-table invariance (`parkingTable_redPerm_eq`), and final-entry factorization (`prod_parkingTable_eq_mul_redPerm_deleteLast`).
   - Defines pattern-avoiding parking counts `pkFunctions` / `pkCount` (with `pkCount_eq_sum_prod_parkingTable`), true length-`m` bi-suffixes (`biSuffix`, `biSuffix1`, `biSuffix2`, `biSuffixSet`, `biSuffixNext`, `biSuffixSet1`, `biSuffixNext2`), the `biFactor` witnesses for Definition 2.4, and all Section 2 worked examples (`example_23154`, `example_reduction_2354`, `example_suffix_2471635`, `example_2413_avoids_123`).
2. **The $123$-avoiding permutation and parking enumeration schemes (`Avoid123Scheme.lean`):**
   - Formalizes the depth-2 suffix scheme for `A123 n = Av_n(123)`: partition into `A123Asc` and `A123Desc`, gap-vector characterization `nonempty_A123Asc_iff`, initial values `a123Last_base`, recurrence `a123Last_rec`, and the line-236 discrepancy counterexample `erratum_line236_a123_counterexample`.
   - Characterizes length-1 and length-2 bi-suffixes (`mem_biSuffixSet1_perm123_iff`, `mem_biSuffixNext2_perm123_iff`), verifies the uncaptioned Example 6 table (`\label{tab:ex1suffix}`, `example_ex1suffix_fin3`) and all 14 rows of Table 1 (`\label{tab:bisuffixeslengthtwo}`, `example_table_bisuffixes_fin4`), and proves the parking-table recurrence `pk123Suffix2_rec_nat` / `pk123Suffix2_rec_rat`.
3. **The $\{1234, 2134\}$-avoiding permutation scheme and preliminary identities (`SchroderPermScheme.lean`):**
   - Formalizes `A1234 n = Av_n(1234, 2134)`, connects `a1234 (n + 1)` to `Nat.largeSchroder n` (`card_A1234_eq_largeSchroder`), proves the penultimate-entry structural lemma `val_penult_eq_zero_or_one_of_lt_last`, gap-vector characterization `nonempty_A1234Asc_iff`, recurrence `a1234Last_rec`, and line-424 counterexample `erratum_line424_a1234_counterexample`.
   - Proves the descending-block lemmas `descending_block_of_penult_two`, `lemma_item1_r1`, and `lemma_item2_decreasing`, and establishes the counting sums `pk`, `pk1`, `pk2`, `pk1_eq_sum_pk2`, `pk_eq_sum_pk1`, and `pk1_last_eq_pk2_self`.
4. **Main bi-suffix recurrence cases (`MainCasesA.lean`, `MainCasesB.lean`):**
   - `MainCasesA.lean` establishes boundary vanishing lemmas, `biSuffixSet1_schroder`, Case 1 (`r = 1`, `pk2_rec_r_one`), Case 2 (`r = 2, i = 2`, `pk2_rec_r_two_i_two`), Case 3 (`r = 2, i ≠ 2`, `pk2_rec_r_two_i_ne_two`), and Case 4 (`i = r < n`, `pk2_rec_i_eq_r_lt_n`).
   - `MainCasesB.lean` develops contiguous block contraction `contractBlock`, handles both the $\pi_{n-1} = 1$ subcase (`bijOn_penult_one`, `penult_one_sum_rat_eq`) and the descending-block $(1, r_1, \dots, 3, 2)$ subcase (`bijOn_desc_block`, `desc_block_sum_rat_eq`), and proves Case 5 (`i = r = n`, `pk2_rec_i_eq_r_eq_n` / `pk2_rec_i_eq_r_eq_n_nat`) and Case 6 (`3 ≤ r < i ≤ n`, `pk2_rec_otherwise` / `pk2_rec_otherwise_nat`) with exact integer divisibility (`dvd_mul_pk2_pred`, `dvd_two_mul_pk2_sub`).
5. **Final theorem assembly, verified DP evaluator, and witnesses (`MainTheorem.lean`):**
   - Proves the initial conditions for `n ∈ {1, 2, 3}` (`pk2_one_eq`, `pk2_two_eq`, `pk2_three_eq`, `pk1_one_eq`..`pk1_three_eq`, `pk_one`..`pk_three`), combines Cases 1–6 into the unified Main Theorem (`pk2_rec_nat`, `pk2_rec_rat`, `pk2_rec_rat_of_mem_biSuffixSet1`, `main_theorem_pk`), constructs the verified polynomial-time dynamic programming evaluator (`pkDPTable`, `pkDP`, `pk1DP`, `pk2DP`, `pkDP_eq_pk`) proving `pk_eval_first_terms` (`[1, 1, 3, 16, 89, 534, 3394, 22447, 152901, 1065508, 7560824]`), and supplies non-vacuity witnesses at `n = 4` and `n = 5` (`witness_pk_fin4_and_fin5`).

## Module Table

| File | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_2609_28650/Defs.lean) | 881 | Word reduction, subword deletion, parking-table invariance, `avPerm`, `pkFunctions`/`pkCount`, `biSuffix`/`biFactor`, Definition 2.4 formalization note witnesses, Section 2 examples |
| [`Avoid123Scheme.lean`](Papers/arxiv_2609_28650/Avoid123Scheme.lean) | 1,260 | Section 3.1 `A123` scheme and line-236 counterexample; Section 3.2 `B_n^{(1)}(123)`, `B_n^{(2)}(123; (i, r))`, Example 6 table & Table 1, `pk123` recurrence |
| [`SchroderPermScheme.lean`](Papers/arxiv_2609_28650/SchroderPermScheme.lean) | 1,000 | Section 4.1 `A1234` scheme, `Nat.largeSchroder` link, and line-424 counterexample; descending-block lemmas and `pk`/`pk1`/`pk2` preliminaries |
| [`MainCasesA.lean`](Papers/arxiv_2609_28650/MainCasesA.lean) | 923 | Boundary vanishing, `biSuffixSet1_schroder`, and Cases 1–4 (`r = 1`, `r = 2`, `i = r < n`) of the Main Theorem recurrence |
| [`MainCasesB.lean`](Papers/arxiv_2609_28650/MainCasesB.lean) | 1,099 | `contractBlock` splicing framework, exact divisibility, Case 5 (`i = r = n`), and Case 6 (`3 ≤ r < i ≤ n`) of the Main Theorem recurrence |
| [`MainTheorem.lean`](Papers/arxiv_2609_28650/MainTheorem.lean) | 926 | Unified Main Theorem (`main_theorem_pk`), $n = 1, 2, 3$ base tables, verified DP evaluator (`pkDP`), `pk_eval_first_terms`, and non-vacuity witnesses |
| [`../arxiv-2609.28650.lean`](Papers/arxiv_2609_28650/) | 154 | Top-level re-export module for `Papers.arxiv_2609_28650` |

## Source-to-Lean Correspondence

| Paper Section / Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Lemma `\label{lem:numberofprefsforeachcar}`, Def. `\label{def:pvector}`, Ex. `\label{ex: count from 23154}` (lines 101–118) | `Defs.lean` (reusing `Outcome.lean`) | `Combinatorics.parkingRunLength`, `Combinatorics.parkingTable`, `Combinatorics.card_filter_parkPerm?_eq_some`, `example_23154` |
| Sec. 2.2, Pattern avoidance, Def. `\label{def:reduction of perm}`, Ex. `\label{ex:reductionex1}`, containment via `red` (lines 121–137, 150–152) | `Defs.lean` | `wordRed`, `redPerm`, `avPerm`, `containsPattern_iff_exists_redPerm_eq`, `example_reduction_2354` |
| Sec. 2.2, Claim `\label{claim:reduavoid}` & Claim `\label{lem:parkingtables}` (lines 140–148) | `Defs.lean` | `avoidsPattern_redPerm_subword`, `redPerm_subword_mem_avPerm`, `parkingTable_redPerm_eq`, `parkingRunLength_wordRed_eq` |
| Sec. 2.2, Def. 2.4 (`\label{def:suffix}`, lines 155–157) | `Defs.lean` | `biSuffix`, `biFactor`, `biFactor_right_eq_biSuffix`, `biFactor_perm132_erratum_witness`, `biFactor_perm3421_erratum_witness` (**Note 1**) |
| Sec. 2.2, Ex. `\label{ex:suffix1}` & deletion-multiplication lemma (lines 159–173) | `Defs.lean` | `perm2471635`, `example_suffix_2471635`, `parkingTable_redPerm_deleteLast`, `prod_parkingTable_eq_mul_redPerm_deleteLast` |
| Sec. 2.2, $B_n^{(m)}(\Pi)$, $B_n^{(m+1)}(\Pi; (\tau, p'))$, and Ex. `2413` (lines 175–204) | `Defs.lean` | `biSuffix1`, `biSuffix2`, `biSuffixSet`, `biSuffixNext`, `biSuffixSet1`, `biSuffixNext2`, `perm2413`, `example_2413_avoids_123` |
| Sec. 3.1, line 236 & Prop. `\label{prop:123recurrence}` (lines 212–248) | `Avoid123Scheme.lean` | `A123`, `A123Last`, `A123Asc`, `A123Desc`, `nonempty_A123Asc_iff`, `a123Last_base`, `a123Last_rec`, `erratum_line236_a123_counterexample` (**Note 2**) |
| Sec. 3.2, $B_n^{(1)}(123)$ Lemma & Ex. 6 (`\label{ex:bisuffixlength1}` / uncaptioned table `\label{tab:ex1suffix}`, lines 254–294) | `Avoid123Scheme.lean` | `mem_biSuffixSet1_perm123_iff`, `example_ex1suffix_fin3` |
| Sec. 3.2, Lemma `\label{lem:lengthtwopairssuffixes}` & Table 1 (`\label{tab:bisuffixeslengthtwo}`, lines 298–356) | `Avoid123Scheme.lean` | `mem_biSuffixNext2_perm123_iff`, `example_table_bisuffixes_fin4` |
| Sec. 3.2, Proposition on $a(n)$, $a(n, S)$, $a(n, S, S')$ (lines 359–390) | `Avoid123Scheme.lean` | `pk123`, `pk123Suffix1`, `pk123Suffix2`, `pk123_eq_sum`, `pk123Suffix1_one_base`, `pk123Suffix1_eq_sum`, `pk123Suffix2_rec_nat`, `pk123Suffix2_rec_rat` |
| Sec. 4.1, line 424 & Prop. (lines 402–437) | `SchroderPermScheme.lean` | `A1234`, `a1234`, `card_A1234_eq_largeSchroder`, `val_penult_eq_zero_or_one_of_lt_last`, `nonempty_A1234Asc_iff`, `a1234Last_base`, `a1234Last_rec`, `erratum_line424_a1234_counterexample` (**Note 3**) |
| Sec. 4.2, Lemmas `\label{lemm:item1-r1}` & `\label{lemm:item2-decreasing}` (lines 442–460) | `SchroderPermScheme.lean` | `descending_block_of_penult_two`, `lemma_item1_r1`, `lemma_item2_decreasing` |
| Sec. 4.2, Def. $\mathrm{Pk}_n$, $\mathrm{pk}_n$, $\mathrm{pk}(n, i)$, $\mathrm{pk}(n, i, r)$ & Claim (lines 464–480) | `Defs.lean`, `SchroderPermScheme.lean` | `pkFunctions`, `pkCount`, `pk`, `pk1`, `pk2`, `pk1_eq_sum_pk2`, `pk_eq_sum_pk1`, `pk_zero`, `pk2_self_eq_zero_of_lt`, `pk1_last_eq_pk2_self` |
| Sec. 4.2, Main Theorem — Cases 1–4 (lines 489–494) | `MainCasesA.lean` | `biSuffixSet1_schroder`, `pk2_rec_r_one`, `pk2_rec_r_two_i_two`, `pk2_rec_r_two_i_ne_two`, `pk2_rec_i_eq_r_lt_n_pk1`, `pk2_rec_i_eq_r_lt_n` |
| Sec. 4.2, Main Theorem — Cases 5–6 (lines 495–498) | `MainCasesB.lean` | `contractBlock`, `bijOn_penult_one`, `bijOn_desc_block`, `bijOn_item2`, `pk2_rec_i_eq_r_eq_n`, `pk2_rec_i_eq_r_eq_n_nat`, `pk2_rec_otherwise`, `pk2_rec_otherwise_nat` |
| Sec. 4.2, Main Theorem — unified statement, $n \le 3$ base conditions, and terms $\mathrm{pk}(1)$–$\mathrm{pk}(10)$ (lines 482–526) | `MainTheorem.lean` | `pk2_one_eq`, `pk2_two_eq`, `pk2_three_eq`, `pk2_rec_nat`, `pk2_rec_rat`, `pk2_rec_rat_of_mem_biSuffixSet1`, `main_theorem_pk`, `pkDP_eq_pk`, `pk_eval_first_terms`, `witness_pk_fin4_and_fin5` |
