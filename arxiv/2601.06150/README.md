# Analysis of the Density of Words under Morphism $\{a,b\}$ (`arXiv:2601.06150v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the sound mathematical definitions, lemmas, propositions, theorems,
figures, and empirical tables of Jasem Hamoud and Duaa Abdullah, *"Analysis of the Density of
Words under Morphism $\{a,b\}$"* (`arXiv:2601.06150v2`), exported via
`Papers/arxiv_2601_06150.lean` inside `namespace Papers.arxiv_2601_06150`.

> **Important (`arXiv:2601.06150v2`):** While Sections 2–3 and the density
> results of Section 4.1–4.5 and 4.6 (Lemma 4.4 recurrences / Theorem 4.5 limit) are verified under
> standard Lean axioms, three compiled key claims in Section 4 — **Theorem 4.2**,
> **Theorem 4.3**, and **Proposition 4.5** (which also depends on Theorem 4.3) — are **false under
> the paper's standing hypotheses** and are formally disproved rather than proved as stated. In
> addition, localized false clauses in Definition 1, Lemma 3.3 / Theorem 3.5(iii), Figure 1 /
> Table 1, and the index shift in Lemma 4.4 / Theorem 4.5 are formally refuted with adjusted
> formulations proved. See [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Analysis of the Density of Words under Morphism $\{a,b\}$*
- **Author(s)**: Jasem Hamoud, Duaa Abdullah
- **Copyright**: Copyright © 2026 Jasem Hamoud, Duaa Abdullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06150 (`arXiv:2601.06150v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All sound mathematical results in Sections 2–4 of `arXiv:2601.06150v2` (including the geometric
staircase construction, Beatty-sequence plot tables, and empirical finite-prefix density tables in
Section 4) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms or unproved assumptions. Section 5 (*Conclusion and Discussion*) consists
of expository background remarks on classical open questions concerning Fibonacci primes, Pisano
periods, and Fibonacci–Wieferich primes without new formal claims.

Besides the three disproved Section 4 claims (Theorem 4.2, Theorem 4.3, and Proposition 4.5), four
localized repairable discrepancies in `arXiv:2601.06150v2` (the equivalence clause of Definition 1,
the length-$3$ factor weight clause of Lemma 3.3 / Theorem 3.5(iii) and schematic Figure 1, the
$q_2$ illustration and Table 1 rows for $7 \le m \le 13$, and the index shift in the closed forms
of Lemma 4.4 / Theorem 4.5) are documented in [Formalization Notes](#formalization-notes), each
paired with a formal Lean counterexample and a sharp amended theorem.

## Section-to-Module Mapping

| Source Section (`Main.tex`, `arXiv:2601.06150v2`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2601_06150/Preliminaries.lean` | Base-$b$ interval partition and coding; partition words (Definition 1) and restricted-growth characterization; indexed subsequences (Definition 2); $k^n$ enumeration of $k$-ary words (Lemma 2.1); formal and analytic Fibonacci generating series (Equation (1)); ultrametric space $(A^{\mathbb{N}}, d)$ and nested open-ball intersection (Lemma 2.2). |
| Section 3 & Sections 4.1–4.4 | `Papers/arxiv_2601_06150/MainResult.lean` | Mechanical Beatty representation of the infinite Fibonacci word (Lemma 3.1); exact symbol densities $\delta_0(F) = 1/\varphi$ and $\delta_1(F) = 1/\varphi^2$ (Theorem 3.2); avoidance of `11`, length-$3$ factor counterexample `101`, and Sturmian classification $\{001, 010, 100, 101\}$ (Lemma 3.3); $O(1)$ prefix discrepancy bounds and repaired summary (Theorems 3.4 and 3.5); weighted binary power-sum identity and finite-word restriction (Proposition 4.1); unique morphic fixed point, ultrametric convergence, staircase ray bound, Figure 1 TikZ comparison, and Figure 2 Beatty table (Proposition 4.2, Figures 1 and 2). |
| Section 4.5 (lines 552–699) | `Papers/arxiv_2601_06150/DerivedWordsAndAlgebra.lean` | Two-letter alphabet $\{a,b\}$; Fibonacci-like words $\mathbb{Y}$ and framed words $\mathbb{Q}$, lengths, golden-ratio asymptotic densities, and Table 1 exact rational / decimal verification (Definitions 4–5, Propositions 4.3–4.4, Theorem 4.1, Table 1). |
| Section 4.5 (lines 700–751) | `Papers/arxiv_2601_06150/FibLucasSeries.lean` | Lucas numbers, Binet and doubling identities, formal refutation of Theorem 4.2 (Equation (6)), and two sharp convergent dyadic telescoping companion series. |
| Section 4.6 (lines 752–893) | `Papers/arxiv_2601_06150/NoncommutativeInvariant.lean` | Noncommutative word algebra $\mathbb{Z}\langle a,b\rangle$, formal refutation of Theorem 4.3 and Proposition 4.5, strict injectivity of $\operatorname{Pow}(F_k)$, Pirillo–Lothaire palindromic near-commutativity and free-group commutator invariant (Equation (10)); letter-count recurrences, shifted closed forms, and asymptotic $a$-density $DF(F_k) \to \varphi - 1$ (Lemma 4.4, Theorem 4.5). |
| Top-level Umbrella | `Papers/arxiv_2601_06150.lean` | Public re-export of all five modules for `arXiv:2601.06150v2`. |

## Highlight Declarations

- `Papers.arxiv_2601_06150.openWordBall_inter_nonempty_iff` — Nested intersection property of open balls in the ultrametric infinite-word space $(A^{\mathbb{N}}, d)$.
- `Papers.arxiv_2601_06150.mechanicalFibonacciWord_eq_fibonacciWord` — Equality of the golden-ratio Beatty mechanical word with the infinite morphic Fibonacci word $\lim_{n \to \infty} \varphi^n(0)$.
- `Papers.arxiv_2601_06150.hasSymbolDensity_false_fibonacciWord` / `Papers.arxiv_2601_06150.hasSymbolDensity_true_fibonacciWord` — Exact asymptotic symbol densities $\delta_0(F) = 1/\varphi$ and $\delta_1(F) = 1/\varphi^2$.
- `Papers.arxiv_2601_06150.exists_prefix_discrepancy_bound_fibonacciWord` — Uniform $O(1)$ discrepancy bound on symbol counts in finite prefixes of the Fibonacci word.
- `Papers.arxiv_2601_06150.isFactorOfInf_length_three_fibonacciWord_iff` — Exact characterization $\{001, 010, 100, 101\}$ of length-$3$ factors of the infinite Fibonacci word.
- `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_framedWordQ_a` / `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_framedWordQ_b` & `Papers.arxiv_2601_06150.framedWordQDensity_eq_tab1Exact` — Asymptotic densities $1/\varphi$ and $1/\varphi^2$ and exact finite-prefix rational ratios for the framed Fibonacci word sequence $\mathbb{Q}$.
- `Papers.arxiv_2601_06150.not_hasSum_paperFibLucasTerm` / `Papers.arxiv_2601_06150.hasSum_repairedFibLucasTerm` / `Papers.arxiv_2601_06150.hasSum_repairedLucasPowTwoTerm` — Formal refutation of Theorem 4.2 and two convergent dyadic Fibonacci–Lucas telescoping series from Binet and doubling identities.
- `Papers.arxiv_2601_06150.not_exists_const_fibWordPow` / `Papers.arxiv_2601_06150.fibWordPow_ne_paperValue` / `Papers.arxiv_2601_06150.injOn_fibWordPow` & `Papers.arxiv_2601_06150.fibWordFG_commutator_zpow_const` — Formal refutation of Theorem 4.3 and Proposition 4.5, strict injectivity of $\operatorname{Pow}(F_k)$ in $\mathbb{Z}\langle a,b\rangle$, and constancy of the alternating Fibonacci commutator defect in the free group on $\{a,b\}$.
- `Papers.arxiv_2601_06150.tendsto_fibWordABDensityA` — Convergence $DF(F_k) = F_k / F_{k+1} \to \varphi - 1$ for finite Fibonacci words over $\{a,b\}$.

## Formalization Notes

This section records six compiled-source discrepancies encountered while formalizing `Main.tex`
of Jasem Hamoud and Duaa Abdullah, *"Analysis of the Density of Words under Morphism $\{a,b\}$"*,
`arXiv:2601.06150v2`. Four localized discrepancies (items 1, 2, 3, and 6) admit adjusted
formulations proved alongside formal counterexamples; two groups of key claims in Section 4 (items
4 and 5: Theorem 4.2, Theorem 4.3, and Proposition 4.5) do not hold as stated under the paper's
standing hypotheses and are formally disproved under standard Lean axioms (with standing-hypothesis
non-vacuity witnesses and related true companion theorems).

### 1. Definition 1 (`Main.tex:139-141`, `arXiv:2601.06150v2`) — Partition Words vs. Pointwise Index Bounds

- **Compiled statement**: For an integer word $w = w_1 \cdots w_n$, Definition 1 defines a
  *partition word* by requiring that for any integers $i < j$, the first occurrence of $i$ in $w$
  precedes the first occurrence of $j$, and adds: *"Equivalently, each letter satisfies $w_k \le k$
  for all $1 \le k \le n$."*
- **Note**: In restricted-growth / set-partition conventions (Heubach and Mansour, 2009), a
  partition word over positive integers whose alphabet is an initial segment $\{1, \dots, m\}$
  satisfies $1 \le w_k \le 1 + \max_{1 \le r < k} w_r$, which implies $w_k \le k$ for every
  $1 \le k \le n$. However, the pointwise bound $w_k \le k$ is strictly weaker than ordered first
  occurrences even on positive words surjective onto $\{1, \dots, m\}$: for $w = (1, 1, 3, 2)$ of
  length $n = 4$, one has $1 \le w_k \le k$ for all $1 \le k \le 4$, yet $3$ first occurs at
  position $3$ before $2$ first occurs at position $4$. Conversely, without surjectivity onto an
  initial segment $\{1, \dots, m\}$, the length-$1$ word $w = (2)$ vacuously satisfies ordered
  first occurrences among its letters while violating $w_1 \le 1$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2601_06150/Preliminaries.lean`):
  - Counterexamples: `partitionWordCounterexample_hasIndexUpperBound`,
    `not_hasOrderedFirstOccurrences_partitionWordCounterexample`,
    `not_isPartitionWord_partitionWordCounterexample`, `hasOrderedFirstOccurrences_singleton`,
    `not_hasIndexUpperBound_singleton_two`,
    `hasOrderedFirstOccurrences_incomparable_hasIndexUpperBound`.
  - Sharp characterizations, positive witness, and forward implication: `isPartitionWord_witness`,
    `isPartitionWord_iff_restrictedGrowth`, `isPartitionWord_iff_le_prefixMax_add_one`, and
    `IsPartitionWord.hasIndexUpperBound`.

### 2. Lemma 3.3 (`Main.tex:311-313`), Theorem 3.5(iii) (`Main.tex:372`), and Schematic Figure 1 (`Main.tex:460-498`, `arXiv:2601.06150v2`) — Length-$3$ Factor Weights and Staircase Illustration

- **Compiled statements**: Lemma 3.3 and Theorem 3.5(iii) state that the infinite Fibonacci word
  $F$ contains no factor `11`, and that *"every factor of length $3$ contains exactly one symbol
  $1$ and two symbols $0$."* In Section 4.2, Figure 1 illustrates a morphic staircase path with
  vertices $(0,0),(1,0),(2,0),(3,1),(4,1),(5,1),(6,2),(7,2),(8,3),(9,3)$ above the bottom labels
  `a, b, a, a, a, b, a, b, a, a`.
- **Note**: Avoidance of `11` holds globally in $F$, and every length-$3$ factor of the
  finite iterate $f_3 = \varphi^3(0) = 01001$ has weight $1$. However, $f_4 = \varphi^4(0) =
  01001010$ (and hence $F$ at indices $4, 5, 6$) contains the length-$3$ factor $F_4 F_5 F_6 =
  101$, which has two symbols $1$ and one symbol $0$. As a Sturmian word of irrational slope
  $1/\varphi^2$, $F$ has length-$3$ factor set $\{001, 010, 100, 101\}$, so every length-$3$ factor
  has weight in $\{1, 2\}$ (note that Theorem 3.4 is proved directly from Lemma 3.1 without using
  this clause). Likewise, in Figure 1's schematic TikZ illustration, the vertex $(2, 0)$ shifts the
  cumulative step height $(2, 1)$ of `wordStaircasePath List.fibonacciWord`, and the label string
  `abaaababaa` contains `aaa` (`000`), which does not occur as a factor of $F$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2601_06150/MainResult.lean`):
  - Counterexamples: `infSlice_fibonacciWord_four_three`, `isFactorOfInf_101_fibonacciWord`,
    `not_forall_length_three_factor_count_true_eq_one` (alongside
    `forall_infix_length_three_fibonacciWordIter_three` on $f_3$),
    `wordStaircasePath_fibonacciWord_two_ne_fig1`, `fig1TikzLabels_not_factor_fibonacciWord`.
  - Sharp classification, Sturmian balancedness, and staircase bound: `fibonacciWord_avoids_11`,
    `isFactorOfInf_length_three_fibonacciWord_iff`, `count_length_three_factor_fibonacciWord`,
    `count_bounds_length_three_factor_fibonacciWord`, `summary_density_fibonacciWord`, and
    `abs_snd_wordStaircasePath_fibonacciWord_sub_le_one`.

### 3. Illustrative Display (`Main.tex:602`) and Table 1 (`Main.tex:677-696`, `arXiv:2601.06150v2`) — Framed Word $q_2$ and Empirical Densities for $7 \le m \le 13$

- **Compiled text & table**: Following Definition 5, `Main.tex:602` writes $q_2 = a\, y_2\, b =
  aababa$, and Table 1 lists six-decimal values of $\mathrm{dens}_a(\mathbb{Q}_m)$,
  $\mathrm{dens}_b(\mathbb{Q}_m)$, $\mathrm{dens}_a(\mathbb{Y}_m)$, and
  $\mathrm{dens}_b(\mathbb{Y}_m)$ for $m = 3, \dots, 13$.
- **Note**:
  1. Since $y_2 = y_1 y_0 = aba$, the framed word $q_2 = a y_2 b$ equals `aabab` of length
     $F_4 + 2 = 5$ (rather than `aababa` of length $6$).
  2. In Table 1, all entries for $m = 3, 4, 5, 6$ and all $\mathbb{Y}_m$ entries match the exact
     rational densities to $6$ decimals (except $\mathrm{dens}_a(\mathbb{Y}_{11}) = 144/233 \approx
     0.61802575$, which is truncated to `0.618025` instead of rounded to `0.618026`). For
     $m = 7, \dots, 13$, however, the printed $\mathbb{Q}_m$ columns (`0.605263` through `0.606195`
     for $a$) differ by more than $0.005$ from the true densities $(F_{m+1}+1)/(F_{m+2}+2)$
     (`11/18 ≈ 0.611111` through `21/34 ≈ 0.617647`), reflecting an unshifted Fibonacci recurrence
     applied directly to the inhomogeneous numerators $F_{m+1}+1$ and denominators $F_{m+2}+2$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2601_06150/DerivedWordsAndAlgebra.lean`):
  - Counterexamples: `framedWordQ_two_ne_aababa`,
    `abs_framedWordQDensity_sub_tab1Printed_gt_of_four_le`,
    `fibLikeWordYDensityA_eleven_truncation`.
  - Exact evaluations and verified rows: `framedWordQ_two`, `framedWordQDensity_eq_tab1Exact`,
    `abs_framedWordQDensity_sub_tab1Printed_lt_of_lt_four`,
    `abs_fibLikeWordYDensityB_sub_tab1Printed_lt`, `abs_fibLikeWordYDensityA_sub_tab1Printed_lt`.

### 4. Theorem 4.2 (`Main.tex:710-720`, `arXiv:2601.06150v2`) — Dyadic Fibonacci–Lucas Telescoping Series

- **Compiled statement**: For a fixed integer $m \ge 1$, Theorem 4.2 (Equation (6)) defines
  $a_k := \frac{2^k F_{2^k m}}{L_{2^k m} + L_{2^k m}^{-1}}$ ($k \ge 1$) and asserts that
  $\sum_{k=1}^\infty a_k$ converges to $\frac{2 F_{2m}}{L_{2m} - L_{2m}^{-1}}$ via $a_k = T_k -
  T_{k+1}$ and $T_{n+1} \to 0$ with $T_k := \frac{2^k F_{2^k m}}{L_{2^k m} - L_{2^k m}^{-1}}$.
- **Note**: Because $F_n / (L_n + L_n^{-1}) \to 1/\sqrt{5} > 0$ as $n = 2^k m \to \infty$,
  multiplying by $2^k$ in the numerator causes $a_k \sim 2^k / \sqrt{5} \to +\infty$, so
  $\sum_{k=1}^\infty a_k$ diverges for every $m \ge 1$; moreover, since $L_{2n} = L_n^2 - 2$ (for
  even $n = 2^k m$), $T_1 - T_2 = 3/4 - 7/4 = -1 \ne 3/5 = a_1$ at $m = 1$. The literal theorem is
  therefore not valid as stated for every $m \ge 1$ and is formally negated under standard Lean
  axioms. Using the paper's doubling identities $F_{2n} = F_n L_n$ and $L_{2n} = L_n^2 - 2$
  (`Main.tex:729`) with $2^k$ in the denominator of the reciprocal ratio $T_k =
  \frac{L_{2^k m}}{2^k F_{2^k m}}$ (or with $V_k = \frac{2^k}{L_{2^k m} - 2}$ and $L_n^2 - 4 = 5
  F_n^2$) yields two sharp convergent doubling-telescoping companion series proved in
  `FibLucasSeries.lean` with $T_{n+1} \to 0$ and $V_{n+1} \to 0$:
  $$\sum_{k=1}^\infty \frac{L_{2^k m} + 2 L_{2^k m}^{-1}}{2^{k+1} F_{2^k m}} = \frac{L_{2m}}{2 F_{2m}}, \qquad \sum_{k=1}^\infty \frac{2^k}{L_{2^k m} - 4 L_{2^k m}^{-1}} = \frac{2}{L_{2m} - 2}.$$
- **Downstream results not formalized (depend on Theorem 4.2)**: None (the paper notes at
  `Main.tex:750` that Theorem 4.2 is not used in the combinatorial density analysis).
- **Lean disproofs, non-vacuity witness & companion theorems** (`Papers/arxiv_2601_06150/FibLucasSeries.lean`):
  - Formal refutation for every $m \ge 1$ and standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2601_06150.paperFibLucasTerm_one_one_ne_sub`,
    `Papers.arxiv_2601_06150.tendsto_paperFibLucasTerm_atTop`,
    `Papers.arxiv_2601_06150.not_summable_paperFibLucasTerm`,
    `Papers.arxiv_2601_06150.not_hasSum_paperFibLucasTerm`,
    `Papers.arxiv_2601_06150.exists_pos_nat_not_hasSum_paperFibLucasTerm`.
  - Sharp convergent doubling-telescoping companion theorems for all $m \ge 1$:
    `repairedFibLucasTerm_eq_sub`, `sum_Icc_repairedFibLucasTerm`,
    `tendsto_repairedFibLucasTele_zero`, `hasSum_repairedFibLucasTerm`,
    `tsum_repairedFibLucasTerm`, `repairedLucasPowTwoTerm_eq_div_fib_sq`,
    `repairedLucasPowTwoTerm_eq_sub`, `hasSum_repairedLucasPowTwoTerm`, and
    `tsum_repairedLucasPowTwoTerm`.

### 5. Theorem 4.3 (`Main.tex:773-779`) and Proposition 4.5 (`Main.tex:803-808`, `arXiv:2601.06150v2`) — Noncommutative Word Polynomial $\mathrm{Pow}(F_k)$ in $\mathbb{Z}\langle a, b \rangle$

- **Compiled statements**: For the finite Fibonacci words $F_1 = a$, $F_2 = ab$, $F_k = F_{k-1}
  F_{k-2}$ ($k \ge 3$) over $\{a, b\}$, Equation (10) defines
  $\mathrm{Pow}(F_k) := a F_k F_{k-1}^2 + ab F_k F_{k+1}^2 \in \mathbb{Z}\langle a, b \rangle$.
  Theorem 4.3 claims $\mathrm{Pow}(F_k) = \mathrm{Pow}(F_{k+1})$ for all $k \ge 2$ (constancy in
  $\mathbb{Z}\langle a, b \rangle$), and Proposition 4.5 uses Theorem 4.3 to evaluate this putative
  constant as $aabaa + abababaabaaba$.
- **Note**: Both terms in $\mathrm{Pow}(F_k)$ carry coefficient $+1$ on words of strictly
  increasing lengths $1 + F_{k+1} + 2 F_k$ and $2 + F_{k+1} + 2 F_{k+2}$, so no cancellation occurs
  in $\mathbb{Z}\langle a, b \rangle$. At $k = 2$, $ab F_2 F_3^2 = ab(ab)(aba)^2 = abababaaba$ has
  length $10$ (rather than $13$), giving $\mathrm{Pow}(F_2) = aabaa + abababaaba \ne aabaa +
  abababaabaaba$, whereas for $k \ge 3$ both support words have length $\ge 8 > 5$. In fact
  $k \mapsto \mathrm{Pow}(F_k)$ is strictly injective on $k \ge 2$ and never equals
  $aabaa + abababaabaaba$ for any $k \ge 2$. Both Theorem 4.3 and Proposition 4.5 therefore do not
  hold as written (and Proposition 4.5 additionally depends on Theorem 4.3) and are formally
  disproved under standard Lean axioms. By contrast, the classical Pirillo–Lothaire
  near-commutativity relation $F_{k+1} F_k = P_k x_k y_k$, $F_k F_{k+1} = P_k y_k x_k$ (with $P_k$
  a palindrome of length $F_{k+3} - 2$) yields a genuine index-independent noncommutative
  invariant in the free group on $\{a, b\}$, proved in `NoncommutativeInvariant.lean`:
  $\bigl((F_k F_{k+1})^{-1}(F_{k+1} F_k)\bigr)^{(-1)^k} = a^{-1} b^{-1} a b$ for all $k \ge 1$.
- **Downstream results not formalized**:
  - *Depend on Theorem 4.3:* Proposition 4.5 (`Main.tex:803-808`, whose proof relies directly on
    Theorem 4.3 and whose conclusion is also directly disproved).
  - *Depend on Proposition 4.5:* None (Lemma 4.4 and Theorem 4.5 on letter counts and $a$-density
    $DF(F_k) \to \varphi - 1$ are independent and formally proved).
- **Lean disproofs, non-vacuity witness & companion theorems** (`Papers/arxiv_2601_06150/NoncommutativeInvariant.lean`):
  - Exact $k = 2$ value, formal refutation of Theorem 4.3 and Proposition 4.5, strict injectivity
    on $\mathbb{Z}\langle a, b \rangle$, and standing-hypothesis non-vacuity witness:
    `paperPowValue`, `Papers.arxiv_2601_06150.fibWordPow_two`,
    `Papers.arxiv_2601_06150.fibWordPowRight_two_ne_thirteen`,
    `Papers.arxiv_2601_06150.fibWordPow_two_ne_paperValue`,
    `Papers.arxiv_2601_06150.fibWordPow_ne_paperValue`,
    `Papers.arxiv_2601_06150.not_forall_fibWordPow_eq_paperValue`,
    `Papers.arxiv_2601_06150.fibWordPow_two_ne_three`,
    `Papers.arxiv_2601_06150.not_forall_fibWordPow_eq_succ`,
    `Papers.arxiv_2601_06150.not_exists_const_fibWordPow`,
    `Papers.arxiv_2601_06150.exists_ge_two_fibWordPow_disproof_witness`, `support_fibWordPow`,
    `Papers.arxiv_2601_06150.injOn_fibWordPow`, `fibWordPow_eq_iff`.
  - Palindromic near-commutativity and index-independent free-group commutator invariant:
    `exists_palindrome_fibWordAB_mul_near_comm`, `fibWordFG_commutator_zpow_eq`, and
    `fibWordFG_commutator_zpow_const`.

### 6. Lemma 4.4 (`Main.tex:845-867`) and Theorem 4.5 (`Main.tex:875-882`, `arXiv:2601.06150v2`) — Index Shift in Closed Forms for $|F_k|_a$, $|F_k|_b$, and $|F_k|$

- **Compiled statement**: For $F_1 = a$, $F_2 = ab$, $F_k = F_{k-1} F_{k-2}$ ($k \ge 3$), Lemma 4.4
  states the recurrences $|F_1|_a = 1$, $|F_2|_a = 1$, $|F_k|_a = |F_{k-1}|_a + |F_{k-2}|_a$ and
  $|F_1|_b = 0$, $|F_2|_b = 1$, $|F_k|_b = |F_{k-1}|_b + |F_{k-2}|_b$ ($k \ge 3$), and then writes
  $|F_k|_a = F_{k-1}$, $|F_k|_b = F_{k-2}$, $|F_k| = F_k$ ($k \ge 2$) for the classical Fibonacci
  sequence $(F_n)_{n \ge 0}$ ($F_0 = 0, F_1 = 1$, `Main.tex:644`), leading to $DF(F_k) =
  F_{k-1}/F_k \to \varphi - 1$ in Theorem 4.5.
- **Note**: The recurrences and initial values in Lemma 4.4 and the asymptotic limit
  $\lim_{k \to \infty} DF(F_k) = \varphi - 1$ in Theorem 4.5 hold as stated, but under the
  classical indexing $F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2$, the closed forms are shifted by $1$: at
  $k = 2$ ($F_2 = ab$), $|F_2|_b = 1 = F_1 \ne 0 = F_0$, $|F_2| = 2 = F_3 \ne 1 = F_2$, and
  $DF(F_2) = 1/2 = F_2/F_3 \ne 1 = F_1/F_2$. For all $k \ge 1$, the exact closed forms are
  $|F_k|_a = F_k$, $|F_k|_b = F_{k-1}$, $|F_k| = F_{k+1}$, and $DF(F_k) = F_k / F_{k+1}$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2601_06150/NoncommutativeInvariant.lean`):
  - Counterexamples at $k = 2, 3$: `count_b_fibWordAB_two_ne_fib_zero`,
    `length_fibWordAB_two_ne_fib_two`, `count_a_fibWordAB_three_ne_fib_two`,
    `fibWordABDensityA_two_ne_fib_one_div_fib_two`.
  - Exact recurrences, shifted closed forms, and asymptotic limit:
    `count_a_fibWordAB_rec`, `count_b_fibWordAB_rec`, `count_a_fibWordAB_eq_fib`,
    `count_b_fibWordAB_eq_fib`, `length_fibWordAB_eq_fib`, `fibWordABDensityA_eq_div_fib`, and
    `tendsto_fibWordABDensityA`.
