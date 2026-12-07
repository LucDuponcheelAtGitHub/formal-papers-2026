# Identities Representing Powers of Positive Integers Using Multinomial Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shoichi Kamada, *"Identities that represent powers of positive integers
using multinomial coefficients"* (`arXiv:2603.17332v1`, `2026-03-18`), developed entirely inside
`namespace Papers.arxiv_2603_17332` and checked strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Shoichi Kamada,
*"Identities that represent powers of positive integers using multinomial coefficients"*
(`arXiv:2603.17332v1`, `main.tex`) under standard Lean axioms,
together with Lean counterexamples on the literal hypotheses and sharp amended formulations.

### 1. Existential alphabet-size constraint in Theorem 2.1

- **Location**: `main.tex:319-327` (`arXiv:2603.17332v1`).
- **Literal claim**: For any positive integers $m, s$ and any nonempty set $K$, there exist $n > 0$
  and an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ such that
  $$s^m = \sum_{[A]_{\mathrm{c}} \in \mathcal{X}/{\overset{\mathrm{c}}{\sim}}}
  \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}.$$
- **Note**: When $|K| = 1$ (so $K$ is nonempty, e.g., $K = \mathrm{Unit}$) and $s \ge 2$,
  $|K^n| = 1$ for every $n > 0$, so no subset $V \subseteq K^n$ can have cardinality $s$.
- **Lean counterexample**: `Papers.arxiv_2603_17332.not_exists_col_identity_unit` ($K = \mathrm{Unit}$,
  $m = 1$, $s = 2$).
- **Formalization**:
  - For any fixed finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$, the
    column identity and class-size formula $|[A]_{\mathrm{c}}| = \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
    hold unconditionally (`Papers.arxiv_2603_17332.pow_eq_finsum_colSetoid`,
    `Papers.arxiv_2603_17332.ncard_colSetoid_class`).
  - Existentially over a nonempty set $K$ and $s > 0$, a witness $(n, V)$ exists if and only if
    $s = 1$ or $|K| \ge 2$ (`Papers.arxiv_2603_17332.exists_col_identity_iff`,
    `Papers.arxiv_2603_17332.exists_col_identity_of_nontrivial`).

### 2. Missing within-row factors and cardinality constraint in Theorem 2.2

- **Location**: `main.tex:355-375` (`arXiv:2603.17332v1`).
- **Literal claim**: For any positive integers $m, s$ and any nonempty set $K$, there exist $n > 0$
  and an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ such that
  $s^m = \sum_{[A]_{\mathrm{r}} \in \mathcal{X}/{\overset{\mathrm{r}}{\sim}}}
  \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$; the proof equates $|[A]_{\mathrm{r}}|$ with the
  count $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$ of row permutations monotone on fibers of
  $i \mapsto f(\mathbf{r}_i)$.
- **Note**:
  1. The fiber-monotone permutation count itself is exact
     (`Papers.arxiv_2603_17332.ncard_rowEntry_isFiberMonoPerm`), but because
     $A \overset{\mathrm{r}}{\sim} B$ only compares the entry multisets $f(\mathbf{r}_i)$ of rows,
     each row may independently range over its $\binom{n}{\mathrm{Mult}(f(\mathbf{r}_i))}$
     coordinate rearrangements in an $\mathcal{S}_n$-invariant set $V$. The exact class
     cardinality is
     $$|[A]_{\mathrm{r}}| = \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}
       \prod_{i = 1}^{m} \binom{n}{\mathrm{Mult}(f(\mathbf{r}_i))}$$
     (`Papers.arxiv_2603_17332.ncard_rowEntrySetoid_class`).
  2. Consequently, for $m \ge 1$ and finite $\mathcal{S}_n$-invariant $V$, the unweighted formula
     holds if and only if every vector in $V$ has constant coordinates
     (`Papers.arxiv_2603_17332.pow_eq_finsum_rowEntrySetoid_iff`), forcing $|V| \le |K|$. Thus
     the existential statement also requires $|K| \ge s$ (i.e., an injection $\mathrm{Fin}\,s \hookrightarrow K$).
- **Lean counterexamples**:
  - `Papers.arxiv_2603_17332.not_ncard_rowEntrySetoid_class_eq_rowClassMultinomial`
    ($V = \{(1, 0), (0, 1)\} \subseteq (\mathrm{Fin}\,2)^2$, $m = 1$: $|[A]_{\mathrm{r}}| = 2 \ne 1$).
  - `Papers.arxiv_2603_17332.not_pow_eq_finsum_rowEntrySetoid_pair`
    (unweighted sum equals $1 \ne 2 = |V|^1$).
  - `Papers.arxiv_2603_17332.not_exists_row_f_identity_fin_two`
    ($K = \mathrm{Fin}\,2$, $m = 1$, $s = 3$: no existential witness $(n, V)$ exists).
- **Formalization**:
  - Weighted row identity for arbitrary finite $\mathcal{S}_n$-invariant $V$:
    `Papers.arxiv_2603_17332.pow_eq_finsum_rowEntrySetoid_weighted`.
  - Unweighted existential characterization: `Papers.arxiv_2603_17332.exists_row_f_identity_iff`
    (witnessed via constant diagonal tuples whenever `Fin s ↪ K`,
    `Papers.arxiv_2603_17332.exists_row_f_identity_of_embedding`).

### 3. Class cardinality and single-orbit condition in Theorem 3.1 and equation (3.3)

- **Location**: `main.tex:383-390, 540-543, 628-633`
  (`arXiv:2603.17332v1`).
- **Literal claim**: For any positive integers $m, s$ and any nonempty set $K$, there exist $n > 0$
  and an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying
  $$s^m = \sum_{[A]_{\mathrm{r,c}} \in \mathcal{X}/{\overset{\mathrm{r,c}}{\sim}}}
  \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \binom{n}{\mathrm{Mult}(\mathrm{col}(A))},$$
  with the proof claiming in equation (3.3) that
  $|[A]_{\mathrm{r,c}}| = \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}
  \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ for every $A \in \mathcal{X}$.
- **Note**:
  1. By Lemma 3.2,
     $A \overset{\mathrm{r,c}}{\sim} B \iff A \overset{\mathrm{c}}{\sim} B$
     (`Papers.arxiv_2603_17332.rowColEquiv_iff_colEquiv`), so
     $|[A]_{\mathrm{r,c}}| = |[A]_{\mathrm{c}}| = \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
     (`Papers.arxiv_2603_17332.ncard_rowColSetoid_class`). Hence the product formula in
     equation (3.3) overcounts every class with $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} > 1$,
     failing on multi-orbit subsets $V$ (including the diagonal set $\{(x, \dots, x)\}$ when
     $m \ge 2$ and $s \ge 2$).
  2. Existentially, as in Theorem 2.1, no witness exists when $|K| = 1$ and $s \ge 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_17332.not_ncard_rowColSetoid_class_eq_rowColClassTerm`
    ($V = \{(-1), (1)\} \subseteq \mathbb{Z}^1$, $m = 2$, $A = (-1; 1)$: $|[A]_{\mathrm{r,c}}| = 1$
    vs. term $2$).
  - `Papers.arxiv_2603_17332.not_pow_eq_finsum_rowColSetoid_int_pair`
    (sum differs from $2^2$).
  - `Papers.arxiv_2603_17332.not_exists_row_col_identity_unit`
    ($K = \mathrm{Unit}$, $m = 1$, $s = 2$).
- **Formalization**:
  - Fixed-$V$ equivalence for $m > 0$: the product sum equals $|V|^m$ if and only if $m = 1$ or
    all vectors in $V$ belong to a single $\mathcal{S}_n$-orbit
    (`Papers.arxiv_2603_17332.pow_eq_finsum_rowColSetoid_iff`,
    `Papers.arxiv_2603_17332.pow_eq_finsum_rowColSetoid_of_singleOrbit`).
  - Existential characterization for nonempty $K$ and $s > 0$: holds if and only if $s = 1$ or
    $|K| \ge 2$ (`Papers.arxiv_2603_17332.exists_row_col_identity_iff`, using a single-orbit
    indicator witness in `Papers.arxiv_2603_17332.exists_row_col_identity_of_nontrivial`).

### 4. Parity and symmetry obstructions in Theorem 4.1

- **Location**: `main.tex:658-666` (`arXiv:2603.17332v1`).
- **Literal claim**: For any positive integers $m, s$ and any group $K$, there exist $n > 0$ and
  an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ such that
  $$s^m = \sum_{[A]_{\mathrm{rs,c}} \in \mathcal{X}/{\overset{\mathrm{rs,c}}{\sim}}}
  2^{t(A)} \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}
  \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}.$$
- **Note**:
  1. Since $A \overset{\mathrm{rs,c}}{\sim} B \iff A \overset{\mathrm{c}}{\sim} B$
     (`Papers.arxiv_2603_17332.rowSymColEquiv_iff_colEquiv`), each class has cardinality
     $|[A]_{\mathrm{rs,c}}| = \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
     (`Papers.arxiv_2603_17332.ncard_rowSymColSetoid_class`). For $m \ge 1$ on finite
     $\mathcal{S}_n$-invariant $V$, the formula holds if and only if every $\mathbf{r} \in V$ has
     inversion-invariant entry multiset $f(\mathbf{r}) = f(\mathbf{r}^{-1})$ (forcing $t(A) = 0$)
     and either $m = 1$ or $V$ is a single $\mathcal{S}_n$-orbit
     (`Papers.arxiv_2603_17332.pow_eq_finsum_rowSymColSetoid_iff`).
  2. Over any group $K$ without elements of order $2$, every inversion-invariant multiset with a
     non-identity element pairs inverse entries and therefore has an even permutation-orbit
     multinomial coefficient (`Papers.arxiv_2603_17332.even_multinomial_multiplicityMultiset_of_no_orderTwo`).
     Hence for every $m \ge 2$ and odd $s \ge 3$, no witness $(n, V)$ exists over $K$
     (`Papers.arxiv_2603_17332.not_exists_row_sym_col_identity_of_no_orderTwo_odd`).
- **Lean counterexample**: `Papers.arxiv_2603_17332.not_exists_row_sym_col_identity_zmod_three`
  ($K = \mathrm{Multiplicative}(\mathrm{ZMod}\,3)$, $m = 2$, $s = 3$).
- **Formalization**:
  - Sufficient fixed-$V$ form:
    `Papers.arxiv_2603_17332.pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit`.
  - Exact existential characterization: `Papers.arxiv_2603_17332.exists_row_sym_col_identity_iff`.
  - Unconditional existential construction whenever $K$ has an element of order $2$:
    `Papers.arxiv_2603_17332.exists_row_sym_col_identity_of_orderTwo`.

### 5. Sign-flipped class union equality in the proof of Theorem 4.1

- **Location**: `main.tex:691-706` (`arXiv:2603.17332v1`).
- **Literal claim**: For $A = {}^t({}^t\mathbf{r}_1, \dots, {}^t\mathbf{r}_m) \in \mathcal{X}$,
  $$[A]_{\mathrm{rs,c}} = \bigcup_{(\varepsilon_1, \dots, \varepsilon_m) \in \{-1, 1\}^m}
  [{}^t({}^t\mathbf{r}_1^{\varepsilon_1}, \dots, {}^t\mathbf{r}_m^{\varepsilon_m})]_{\mathrm{r,c}},$$
  followed by passing to a subset $\mathcal{E} \subseteq \{-1, 1\}^m$ yielding a partition.
- **Note**: For any $\varepsilon \in \{-1, 1\}^m$ with $A^\varepsilon \in \mathcal{X}$,
  $[A^\varepsilon]_{\mathrm{r,c}} \subseteq [A]_{\mathrm{rs,c}}$ holds if and only if
  $A^\varepsilon \overset{\mathrm{c}}{\sim} A$
  (`Papers.arxiv_2603_17332.mem_rowCol_sign_subset_rowSymCol_iff`). Thus the right-hand union
  includes sign-flipped matrices outside $[A]_{\mathrm{rs,c}}$ whenever $\varepsilon$ alters the
  column multiset.
- **Lean counterexample**: `Papers.arxiv_2603_17332.not_rowSymCol_class_eq_biUnion_sign`
  ($K = \mathrm{Multiplicative}(\mathrm{ZMod}\,3)$, $m = n = 1$,
  $V = \{(\zeta), (\zeta^{-1})\}$, $A = (\zeta)$).

### 6. Applicability domains in Section 5 Examples 1--3

- **Location**: `main.tex:727-750` (`arXiv:2603.17332v1`).
- **Example 1 (`main.tex:727-733`, $K = \mathrm{ZMod}\,2$, Hamming weight $h$)**:
  - The column (`pow_choose_eq_finsum_colSetoid`), row-column (`pow_choose_eq_finsum_rowColSetoid`),
    group-symmetric (`pow_choose_eq_finsum_rowSymColSetoid`), and weighted row
    (`pow_choose_eq_finsum_rowEntrySetoid_weighted`) identities hold unconditionally, whereas for
    $m > 0$ the unweighted row identity holds if and only if $n < h$, $h = 0$, or $h = n$
    (`pow_choose_eq_finsum_rowEntrySetoid_iff`).
- **Example 2 (`main.tex:735-742`, $K = \mathrm{ZMod}\,q$, multiplicities $h_a$ summing to $n$)**:
  - The column (`pow_multinomial_eq_finsum_colSetoid`), row-column
    (`pow_multinomial_eq_finsum_rowColSetoid`), and weighted row
    (`pow_multinomial_eq_finsum_rowEntrySetoid_weighted`) identities hold unconditionally.
  - For $m > 0$, the unweighted row identity holds if and only if $n = 0$ or $h_a = n$ for some
    $a \in K$ (`pow_multinomial_eq_finsum_rowEntrySetoid_iff`), and over
    $\mathrm{Multiplicative}(\mathrm{ZMod}\,q)$ the group-symmetric row-column identity holds if
    and only if $h_a = h_{-a}$ for all $a \in \mathrm{ZMod}\,q$
    (`pow_multinomial_eq_finsum_rowSymColSetoid_iff`, failing at $q = 3, n = 1, m = 1, h = (0, 1, 0)$
    in `not_pow_multinomial_eq_finsum_rowSymColSetoid_zmod_three`).
- **Example 3 (`main.tex:744-750`, $K = \mathbb{Z}$, sum of $n$ squares $\sum x_i^2 = h$)**:
  - The column (`pow_sumSqCount_eq_finsum_colSetoid`) and weighted row
    (`pow_sumSqCount_eq_finsum_rowEntrySetoid_weighted`) identities hold unconditionally for all
    $m, n, h \in \mathbb{N}$, and all four identities hold at $h = 0$
    (`pow_sumSqCount_eq_finsum_rowSymColSetoid_zero`).
  - Whenever $m > 0$, $h > 0$, and $r_n(h) > 0$, the group-symmetric identity fails because taking
    nonnegative coordinates yields a row $\mathbf{r} \in V$ with $f(\mathbf{r}) \ne f(-\mathbf{r})$
    (`not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos`, specialized at $n = 2, h = 1, m = 1$ in
    `not_pow_sumSqCount_eq_finsum_rowSymColSetoid_two_one`). At $n = 2, h = 1$, both the unweighted
    row identity (`m = 1`, `not_pow_sumSqCount_eq_finsum_rowEntrySetoid`) and the row-column product
    identity (`m = 2`, `not_pow_sumSqCount_eq_finsum_rowColSetoid`) also fail.

## Source & Attribution

- **Title**: *Identities that represent powers of positive integers using multinomial coefficients*
- **Author(s)**: Shoichi Kamada
- **Copyright**: Copyright © 2026 Shoichi Kamada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17332 (`arXiv:2603.17332v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled sections, definitions, lemmas, theorems, examples, and concluding weighted/rank/expectation
identities from `main.tex` are formalized under standard Lean
axioms, built on the reusable combinatorial foundation in
`PaperLib.Combinatorics.Multinomial.PermutationOrbit`.

For the four main existential theorems (Theorems 2.1, 2.2, 3.1, and 4.1) and Section 5 Examples 1--3,
the literal statements in `arXiv:2603.17332v1` omit cardinality, single-orbit, constant-row, or
inversion/order-2 conditions and within-row rearrangement factors. Each discrepancy is accompanied by
a formal Lean counterexample on the literal assumptions together with exact necessary-and-sufficient
characterizations and weighted/conditional repairs; see `## Formalization Notes` for the complete
item-by-item breakdown.

## Module Map

- **`Papers/arxiv_2603_17332.lean`**: Public umbrella importing all four paper modules below.
- **`PaperLib.Combinatorics.Multinomial.PermutationOrbit`**: Paper-independent library module
  providing `Multiset.multiplicityMultiset`, `Nat.multisetChoose`, `Nat.signedMultinomial`,
  multinomial Chu--Vandermonde convolution, finitely supported `finsum` power expansions, and
  orbit-stabilizer `Set.ncard` formulas for permutation orbits and multiset fibers.
- **`Papers.arxiv_2603_17332.MatrixSpace`** (`Papers/arxiv_2603_17332/MatrixSpace.lean`):
  $\mathcal{S}_n$-invariance (`IsSymmGroupInvariant`), row-constrained matrix carrier `rowMatrixSet`,
  diagonal witness `Function.const (Fin n) '' S`, equivalence relations `ColEquiv`,
  `RowEntryEquiv`, `RowColEquiv`, `RowSymVecEquiv`, `RowSymEquiv`, `RowSymColEquiv`, induced
  `Setoid`s, and equivalence implications (Lemmas 3.2 and 4.2).
- **`Papers.arxiv_2603_17332.ColumnRowIdentities`** (`Papers/arxiv_2603_17332/ColumnRowIdentities.lean`):
  Section 1.1 background multinomial identities (`sum_pow_eq_finsum_ofFn`, `pow_eq_finsum_ofFn`,
  `multisetChoose_add_ofFn_eq_finsum`, `pow_add_eq_finsum_ofFn`),
  Section 2 column multinomial identity (`pow_eq_finsum_colSetoid`, `exists_col_identity_iff`,
  `not_exists_col_identity_unit`), monotone-within-fiber permutation count (`IsFiberMonoPerm`,
  `ncard_rowEntry_isFiberMonoPerm`), exact weighted row-class formula and identity
  (`ncard_rowEntrySetoid_class`, `pow_eq_finsum_rowEntrySetoid_weighted`), unweighted row-identity
  iff characterization (`pow_eq_finsum_rowEntrySetoid_iff`, `exists_row_f_identity_iff`), and
  counterexamples.
- **`Papers.arxiv_2603_17332.ProductGroupIdentities`** (`Papers/arxiv_2603_17332/ProductGroupIdentities.lean`):
  Section 3 combined row-column identity (`ncard_rowColSetoid_class`,
  `pow_eq_finsum_rowColSetoid_of_singleOrbit`, `pow_eq_finsum_rowColSetoid_iff`,
  `exists_row_col_identity_iff`), Section 4 group-symmetric row-column identity
  (`ncard_rowSymColSetoid_class`, `pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit`,
  `pow_eq_finsum_rowSymColSetoid_iff`, `even_multinomial_multiplicityMultiset_of_no_orderTwo`,
  `not_exists_row_sym_col_identity_of_no_orderTwo_odd`, `exists_row_sym_col_identity_of_orderTwo`),
  proof union counterexample (`not_rowSymCol_class_eq_biUnion_sign`), and group counterexamples.
- **`Papers.arxiv_2603_17332.Examples`** (`Papers/arxiv_2603_17332/Examples.lean`):
  Section 5 Examples 1--3 (`binomWeightSet` / `binomWeightMulSet`, `multinomialFiberSet` /
  `multinomialFiberMulSet`, `sumSqSet` / `sumSqMulSet`) with full applicability characterizations and
  counterexamples, plus Section 6 weighted quotient sums (`weighted_finsum_quotient_ncard`),
  prescribed-rank counting (`ncard_rowMatrixSet_rank_eq`), normalized class weights
  (`finsum_quotient_ncard_div_pow_eq_one`), and expectation (`expectation_finsum_quotient_ncard`).

## Verification

Checked on a single frozen commit under Lean `v4.36.0` (`module` system) with:
- `lake build PaperLib.Combinatorics.Multinomial.PermutationOrbit`
- `lake exe runLinter --no-build PaperLib.Combinatorics.Multinomial.PermutationOrbit`
- `lake exe module-system Papers.arxiv_2603_17332 PaperLib.Combinatorics.Multinomial.PermutationOrbit`
- `lake exe axioms --module Papers.arxiv_2603_17332` and `--module PaperLib.Combinatorics.Multinomial.PermutationOrbit`
