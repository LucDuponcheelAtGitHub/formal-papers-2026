# $\{\pm 1\}$-Weighted Zero-Sum Constants (`arXiv:2603.07251v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Krishnendu Paul and Shameek Paul,
*$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`,
`Plus_minus_1.tex`).

## Source & Attribution

- **Title**: *$\{\pm 1\}$-weighted zero-sum constants*
- **Author(s)**: Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2026 Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07251 (`arXiv:2603.07251v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited background proved directly**: Every external result cited in the paper—the lower bound
  $2^{D_{\{\pm 1\}}(n)} > n$ (`[ACFKP]`), the evaluations on $(\mathbb{Z}/2\mathbb{Z})^r$
  (`C`, `D`, `E` from `[SKS2]`), $C_{\{\pm 1\}}(2^k) = 2^k$ (`[SKS1]`), and both the general
  comparison bounds (`D_{A,B}(M) \le E_{A,B}(M) \le 2|M| - 1`, `C_{A,B}(M) \le |M|^2`) and the
  cyclic evaluations (`D_{\1,\1}(n) = E_{\1,\1}(n) = 2n - 1`, `C_{\1,\1}(n) = n^2`) from `[KS]`—is
  proved directly from Mathlib and existing finite-abelian/zero-sum library modules under standard
  Lean axioms.
- **Standing assumptions & repaired hypotheses**:
  - In Theorem 3.2, `doublyWeightedConsecZeroSum_pmOne_one_eq` carries
    `[Nontrivial R]`, which is implied by the paper's standing assumption that $A = \{\pm 1\}
    \subseteq R \setminus \{0\}$ is nonempty.
  - Four missing side conditions in `arXiv:2603.07251v1` (`0 < ringChar R` / positivity in
    Sections 1–2, `2 ≤ k` in Lemma 3.3 and Theorem 3.4, `|M| ≤ m` in Theorem 3.6, and
    `[Nontrivial M]` / `1 ≤ r` for $E_{\1,\1}(M)$ in Theorem 4.2 and Section 4) are documented with
    compiling counterexample witnesses and sharp repaired theorems in
    [Formalization Notes](#formalization-notes).
  - Informal open questions in Section 6 (line 225, asking whether $D_{\{\pm 1\},\{1\}}(n) \ge
    D_{\{\pm 1\}}(n) + 3$ can occur, whether $D_{\{\pm 1\},\{1\}}(2^k) = D_{\{\pm 1\}}(2^k) + 1$,
    and whether $E_{\{\pm 1\},\{1\}}(n) = E_{\{\pm 1\}}(n)$ for all even $n$) are noted as open
    questions in the paper rather than claimed theorems.

## Module Map

| File | Mathematical content | Source correspondence |
| :--- | :--- | :--- |
| [`../arxiv-2603.07251.lean`](Papers/arxiv_2603_07251/) | Public umbrella exporting all paper modules | Complete paper |
| [`Defs.lean`](Papers/arxiv_2603_07251/Defs.lean) | $(A,B)$-weighted sequence predicates, specializations, permutation & finset APIs | Section 1 (, lines 55–66) |
| [`Transfer.lean`](Papers/arxiv_2603_07251/Transfer.lean) | Semilinear/linear/ring transfer & sequence translation invariance | Section 1 (, lines 67–74) |
| [`Constants.lean`](Papers/arxiv_2603_07251/Constants.lean) | $D_{A,B}(M)$, $C_{A,B}(M)$, $E_{A,B}(M)$, $E_A(M)$, thresholds, unweighted bridges, finiteness | Section 1 (lines 59–66) & line 179 |
| [`LowerBounds.lean`](Papers/arxiv_2603_07251/LowerBounds.lean) | Positive-char pigeonhole, Section 2 lower bounds & char-0 counterexamples | Section 2 & line 227 |
| [`UpperBounds.lean`](Papers/arxiv_2603_07251/UpperBounds.lean) | Equal-sum subseqs, $C_{A,\1} = 2C_A$, $\binom{2k}{k} > 2^k$, $D_{A,\1} \le 2k$, parity, $E_{A,\1}$ | Section 3 (–) |
| [`ElementaryTwoModules.lean`](Papers/arxiv_2603_07251/ElementaryTwoModules.lean) | $R = \mathbb{Z}/2\mathbb{Z}$, $C,D,E$ on $(\mathbb{Z}/2\mathbb{Z})^r$ and finite modules, trivial-module erratum | Section 4 (, , line 204) |
| [`CyclicModules.lean`](Papers/arxiv_2603_07251/CyclicModules.lean) | $\mathbb{Z}/n\mathbb{Z}$ theorems, $n \in \{4,6,8\}$ remark, `[ACFKP]`/`[SKS1]`/`[KS]`, non-vacuity | Sections 5–6 (lines 208–228) |

## Formalization Notes

This document records the four statement discrepancies identified while formalizing Krishnendu Paul
and Shameek Paul, *$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`,
`Plus_minus_1.tex`) in Lean 4 under standard Lean axioms. For each
item, every standing assumption from the paper (Section 1: $R$ is a ring, $M$ is a finite
$R$-module, $A, B \subseteq R \setminus \{0\}$ are nonempty) and every stated local hypothesis is
verified on the counterexample witness.

### 1. Positive Characteristic Needed for Finiteness in Sections 1 and 2

- **Source location (`arXiv:2603.07251v1`)**: Section 1 (, lines 57–60) defines
  $D_{A,B}(M)$, $C_{A,B}(M)$, and $E_{A,B}(M)$ as the smallest positive integer $k$ with the
  corresponding subsequence property over an arbitrary ring $R$. Section 2 states Proposition 2.2
  (, lines 102–108, $C_{A,B}(M) \ge 2C_A(M)$) and Proposition 2.3 (,
  lines 110–116, $D_{A,B}(M) \ge D_A(M) + 1$) assuming only that $A \subseteq R^*$ or $B \subseteq
  R^*$.
- **Statement discrepancy**: When $\mathrm{char}(R) = 0$, the threshold sets defining $D_{A,B}(M)$
  and $C_{A,B}(M)$ can be empty. Specifically, for $R = \mathbb{Z}$, $M = \mathbb{Z}/2\mathbb{Z}$,
  and $A = B = \{1\} \subseteq \mathbb{Z}^\times \subseteq \mathbb{Z} \setminus \{0\}$, any nonempty
  subsequence $T$ of length $r \ge 1$ satisfies $\sum_{i=1}^r b_i a_i = r > 0$ in $\mathbb{Z}$, so
  no nonempty sequence in $M$ is $(A, B)$-weighted zero-sum and no positive integer $k$ satisfies
  the defining property of $D_{A,B}(M)$ or $C_{A,B}(M)$. In Lean, `Nat.sInf ∅ = 0`, so both
  constants equal $0$ while $2 C_A(M) \ge 2$ and $D_A(M) + 1 \ge 2$.
- **Lean counterexamples** (`Papers/arxiv_2603_07251/LowerBounds.lean`):
  - `not_exists_pos_hasDoublyWeightedZeroSumSubseq_int_zmod_two`
  - `not_exists_pos_hasDoublyWeightedConsecZeroSum_int_zmod_two`
  - `int_zmod_two_counterexample_assumptions`
  - `not_two_mul_weightedConsecZeroSum_le_int_zmod_two`
  - `not_weightedDavenport_add_one_le_int_zmod_two`
- **Repaired Lean statements** (`Papers/arxiv_2603_07251/LowerBounds.lean`):
  - Positivity and finiteness for nonempty $A, B$ under $0 < \mathrm{ringChar}(R)$:
    `doublyWeightedConsecZeroSum_pos_of_ringChar_pos`, `doublyWeightedDavenport_pos_of_ringChar_pos`.
  - Lower bounds under explicit positivity or $0 < \mathrm{ringChar}(R)$:
    `two_mul_weightedConsecZeroSum_le_of_pos`, `two_mul_weightedConsecZeroSum_le`,
    `weightedDavenport_add_one_le_of_pos`, `weightedDavenport_add_one_le`.

### 2. Missing Bound $k \ge 2$ in Lemma 3.3 and Theorem 3.4

- **Source location (`arXiv:2603.07251v1`)**: Section 3, Lemma 3.3 (, lines 139–145)
  claims $\binom{2k}{k} > 2^k$ without constraining $k$; Theorem 3.4 (, lines 147–153)
  claims $D_{A,\1}(M) \le 2k$ for $A = \{\pm 1\}$ whenever $2^k \ge |M|$.
- **Statement discrepancy**: Lemma 3.3 fails at $k = 0$ ($\binom{0}{0} = 1 = 2^0$) and $k = 1$
  ($\binom{2}{1} = 2 = 2^1$). Likewise Theorem 3.4 fails at $k = 0$ (for $R = \mathbb{Z}/2\mathbb{Z}$
  and $M = \{0\}$, where $2^0 = 1 \ge |M|$ while $D_{\{\pm 1\},\{1\}}(M) = 2 > 0$) and at $k = 1$
  even for nontrivial $M$: for $R = M = \mathbb{Z}/2\mathbb{Z}$, we have $2^1 = 2 \ge |M|$ and
  $A = \{\pm 1\} = \{1\} \subseteq (\mathbb{Z}/2\mathbb{Z}) \setminus \{0\}$, yet the length-$2$
  sequence $(0, 1)$ has no $(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence, giving
  $D_{\{\pm 1\},\{1\}}(\mathbb{Z}/2\mathbb{Z}) = 3 > 2 \cdot 1$. Adding $k \ge 2$ repairs both
  results (note that in Section 5, $n \ge 2$ guarantees $D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z}) \ge 2$,
  so Theorem 3.4 applies validly there).
- **Lean counterexamples** (`Papers/arxiv_2603_07251/UpperBounds.lean`):
  - `not_two_pow_lt_centralBinom_zero_one`
  - `erratum_ubd_counterexample_k_zero`
  - `erratum_ubd_counterexample_k_one`
- **Repaired Lean statements** (`Papers/arxiv_2603_07251/UpperBounds.lean`):
  - `two_pow_lt_centralBinom` (with `hk : 2 ≤ k`)
  - `doublyWeightedDavenport_pmOne_one_le_two_mul` (with `hk : 2 ≤ k`)

### 3. Missing Bound $m \ge |M|$ in Theorem 3.6

- **Source location (`arXiv:2603.07251v1`)**: Section 3, Theorem 3.6 (, lines 159–171)
  states that if $\mathrm{char}(R)$ is even, $m$ is even, and $A = \{\pm 1\}$, then every sequence in
  $M$ of length $m - 2 + D_{A,\1}(M)$ has an $(A, \1)$-weighted zero-sum subsequence of length $m$.
- **Statement discrepancy**: In line 170 of the proof, $(m - l)/2$ pairs of repeated elements are
  appended to a maximal $(A, \1)$-weighted zero-sum subsequence $T'$ of distinct elements of length
  $l$, which requires $l \le m$; since $T'$ has pairwise distinct elements, $l \le |M|$ is guaranteed
  only when $m \ge |M|$. Taking $R = \mathbb{Z}/2\mathbb{Z}$,
  $M = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($|M| = 4$), and $m = 2$, both
  $\mathrm{char}(R) = 2$ and $m = 2$ are even, and $D_{\{\pm 1\},\{1\}}(M) = 4$, yet the sequence
  $((0,0), (1,0), (0,1), (1,1))$ of length $m - 2 + D_{\{\pm 1\},\{1\}}(M) = 4$ has pairwise
  distinct terms and therefore no $(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence of length $2$.
  Adding $|M| \le m$ repairs Theorem 3.6; in Corollary 3.7, $m = |M|$, so the
  repaired hypothesis holds automatically.
- **Lean counterexample** (`Papers/arxiv_2603_07251/UpperBounds.lean`):
  - `erratum_even_counterexample_m_two`
- **Repaired Lean statement** (`Papers/arxiv_2603_07251/UpperBounds.lean`):
  - `hasDoublyWeightedZeroSumSubseqOfLength_pmOne_one_of_even` (with `hmcard : Nat.card M ≤ m`)

### 4. Nontriviality Required for $E_{\1,\1}(M) = E(M)$ in Theorem 4.2

- **Source location (`arXiv:2603.07251v1`)**: Section 4, Theorem 4.2 (, lines 192–202)
  states $C_{\1,\1}(M) = 2C(M)$, $D_{\1,\1}(M) = D(M) + 1$, and $E_{\1,\1}(M) = E(M)$ for every
  finite $\mathbb{Z}/2\mathbb{Z}$-module $M$, and line 204 deduces $E_{\1,\1}(M) = 2^r + r$ where
  $r = \dim_{\mathbb{Z}/2\mathbb{Z}} M$.
- **Statement discrepancy**: The proof invokes Corollary 3.7, which assumes $|M|$ is
  even. When $M = \{0\}$ ($r = 0$, $|M| = 1$), $|M|$ is odd, and by Observation 3.5
  every $(\{1\}, \{1\})$-weighted zero-sum sequence over $\mathbb{Z}/2\mathbb{Z}$ has even length,
  so no sequence in $M = \{0\}$ can contain a $(\{1\}, \{1\})$-weighted zero-sum subsequence of
  length $|M| = 1$. Thus $E_{\{1\}}(M) = 1 = 2^0 + 0$ while the threshold set for
  $E_{\{1\},\{1\}}(M)$ is empty (giving Lean's `Nat.sInf ∅ = 0 ≠ 1`), whereas $C_{\1,\1}(M) = 2C(M)$
  and $D_{\1,\1}(M) = D(M) + 1$ remain valid for $M = \{0\}$. Requiring `[Nontrivial M]` (equivalently
  $r \ge 1$, so $|M| = 2^r$ is even) repairs Theorem 4.2 and the line-204 evaluation of
  $E_{\1,\1}(M)$.
- **Lean counterexamples** (`Papers/arxiv_2603_07251/ElementaryTwoModules.lean`):
  - `doublyWeightedZeroSumConstE_zmodTwo_one_eq_zero_of_subsingleton`
  - `erratum_d11_counterexample_trivial_module`
- **Repaired Lean statements** (`Papers/arxiv_2603_07251/ElementaryTwoModules.lean`):
  - `doublyWeightedZeroSumConstE_zmodTwo_one_eq` (`[Nontrivial M]`)
  - `doublyWeightedZeroSumConstE_pi_zmodTwo` (`hr : 1 ≤ r`)
  - `doublyWeightedZeroSumConstE_zmodTwo_one_eq_two_pow_add_finrank` (`[Nontrivial M]`)
