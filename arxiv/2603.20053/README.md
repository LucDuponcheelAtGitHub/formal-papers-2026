# On the $q$-Multiplicity of Sums of Distinct Simple Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt McClinton's paper *"On the $q$-multiplicity of sums of distinct
simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$"* (`arXiv:2603.20053v1`, 2026), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
megatheorems.

## Formalization Notes

The notes below record four minor typographical and indexing discrepancies in the compiled source
`weightmultpaper.tex` (`arXiv:2603.20053v1`), together with compiling
Lean 4 counterexamples on the canonical carriers and the corresponding amended statements proved in
`namespace Papers.arxiv_2603_20053`.

---

### 1. Definition 1.1 (Section 1, line 116): Separation Inequality Between Consecutive Maximal Intervals

- **Source location**: `weightmultpaper.tex`, Section 1, Definition 1.1, line 116 (`arXiv:2603.20053v1`).
- **Note**: Line 116 writes that for a partition $I = \bigsqcup_{x=1}^{n(I)} [i_x, j_x]$ into maximal intervals of consecutive integers, *"for each $x \in [n(I) - 1]$, we have $j_x \le i_{x+1} + 2$."* Because $j_x < i_{x+1}$ already holds, $j_x \le i_{x+1} + 2$ is automatic even for adjacent intervals ($i_{x+1} = j_x + 1$) whose union $[i_x, j_{x+1}]$ is a single contiguous interval. Maximality requires a gap of at least one omitted integer between consecutive intervals, i.e., $j_x + 2 \le i_{x+1}$ ($j_x \le i_{x+1} - 2$).
- **Compiling counterexample**: `Papers.arxiv_2603_20053.errata_def1_1_adjacent_intervals` (`Papers/arxiv_2603_20053/MainResults.lean`) verifies for $r = 2$ and $I = \{1, 2\} = [1, 2]$ that the non-maximal split $[1, 1] \sqcup [2, 2]$ satisfies $1 \le 2 + 2$ while violating $1 + 2 \le 2$, whereas the canonical maximal interval partition is `(Finset.Icc 1 2).intervalPartition = [(1, 2)]` with `intervalCount = 1`.
- **Formalized statement**: `Finset.isChain_intervalPartition` and `Finset.intervalPartition_eq_of_isChain` characterize the canonical maximal interval partition uniquely by `p.1 ≤ p.2` and the chain gap condition `p.2 + 2 ≤ q.1` ($j_x + 2 \le i_{x+1}$).

---

### 2. Corollary 1.3 (Sections 1 & 2, lines 140–142 & 365–367): Upper Index Bound for Interior Gaps

- **Source location**: `weightmultpaper.tex`, Section 1, Corollary 1.3 (lines 140–142) and its proof in Section 2 (lines 362–367) (`arXiv:2603.20053v1`).
- **Note**: The product formula writes $|\mathcal{A}(\tilde{\alpha}_r, \alpha_I)| = \prod_{x=0}^{n(I)+1} F_{\ell_x}$ with $\ell_0 = i_1$, $\ell_{n(I)+1} = r - j_{n(I)} + 1$, and *"for each $x \in [n(I)]$, $\ell_x = i_{x+1} - j_x + 1$."* Since $I$ has $n(I)$ maximal intervals $[i_1, j_1], \dots, [i_{n(I)}, j_{n(I)}]$, there are $n(I) - 1$ interior gaps $[j_x + 1, i_{x+1} - 1]$ ($x \in \{1, \dots, n(I) - 1\}$), and $i_{n(I)+1}$ is undefined at $x = n(I)$ (consistent with Lemma 2.4 and Section 4 lines 913, 949, 983, 1019, where interior gaps are indexed by $\bigsqcup_{x=1}^{n(I)-1} [j_x + 1, i_{x+1} - 1]$).
- **Compiling counterexample**: `Papers.arxiv_2603_20053.errata_cor1_3_interior_index_bound` (`Papers/arxiv_2603_20053/MainResults.lean`) verifies for $r = 3$ and $I = \{2\} \subseteq [1, 3]$ that $n(I) = 1$, the interior-gap list `I.intervalPartition.zip I.intervalPartition.tail` has length $n(I) - 1 = 0$, and $|\mathcal{A}(\tilde{\alpha}_3, \alpha_2)| = F_2 \cdot 1 \cdot F_2 = 1$.
- **Formalized statement**: `Papers.arxiv_2603_20053.card_slAltSet_alphaSubset` (`Papers/arxiv_2603_20053/WeylAlternation.lean`) proves
  $$|\mathcal{A}(\tilde{\alpha}_r, \alpha_I)| = F_{i_1} \cdot \left(\prod_{x=1}^{n(I)-1} F_{i_{x+1} - j_x + 1}\right) \cdot F_{r - j_{n(I)} + 1}$$
  via `(I.intervalPartition.zip I.intervalPartition.tail).map (fun pq ↦ Nat.fib (pq.2.1 - pq.1.2 + 1))`.

---

### 3. Lemma 2.4 (Section 2, line 228): Duplicated Clauses in the Middle Case of $n(I^c)$

- **Source location**: `weightmultpaper.tex`, Section 2, Lemma 2.4, line 228 (`arXiv:2603.20053v1`).
- **Note**: In the three-branch formula for $n(I^c)$, the middle branch ($n(I^c) = n(I)$) reads *"if $1 \notin I$ and $r \in I$, or if $1 \notin I$ and $r \in I$"*, repeating the same condition twice and omitting the complementary boundary case $1 \in I$ and $r \notin I$ (which is subsequently treated as Case 2 in the proof on lines 245–254).
- **Compiling counterexample**: `Papers.arxiv_2603_20053.errata_lemma2_4_middle_case` (`Papers/arxiv_2603_20053/MainResults.lean`) exhibits $r = 2$ and $I = \{1\} \subseteq [1, 2]$, where $1 \in I$ and $2 \notin I$ (falling outside all three printed conditions on lines 227–229, so an `if`/`else` reading would assign $n(I) + 1 = 2$), while `(Finset.Icc 1 2 \ {1}).intervalCount = 1 = ({1} : Finset ℕ).intervalCount`.
- **Formalized statement**: `Papers.arxiv_2603_20053.intervalCount_complement` (`Papers/arxiv_2603_20053/WeylAlternation.lean`) proves `n(I^c) = n(I) - 1` when `1 ∈ I ∧ r ∈ I`, `n(I)` when `(1 ∈ I ∧ r ∉ I) ∨ (1 ∉ I ∧ r ∈ I)`, and `n(I) + 1` when `1 ∉ I ∧ r ∉ I`.

---

### 4. Lemma 4.1 (Section 4, Eq. `(34)`, lines 703–705): Boundary Exclusion $\{1, r\}$ on Complement-Interval Subsets $\mathcal{I}_x$

- **Source location**: `weightmultpaper.tex`, Section 4, Lemma 4.1, Eq. `(34)`, lines 703–705 (`arXiv:2603.20053v1`).
- **Note**: Eq. `(34)` writes the $x$-th factor over $\sigma \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ with $\sigma = \sigma_x = \prod_{i \in \mathcal{I}_x} s_i$ and states in prose on line 705 (and lines 709–710) that *"$\mathcal{I}_x$ is a (possibly empty) set of nonconsecutive integers in the interval $[i'_x, j'_x]$."* By Proposition 2.1 and Theorem 2.6, $s_1$ and $s_r$ never belong to $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$, so when $i'_1 = 1$ ($1 \notin I$) or $j'_{n(I^c)} = r$ ($r \notin I$), the constraint $\sigma_x \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ restricts $\mathcal{I}_x$ to nonconsecutive subsets of $[i'_x, j'_x] \setminus \{1, r\}$ (as the proof of Theorem 4.2 explicitly uses on lines 788, 793, and 868: $[2, i_1 - 1]$ and $[j_{n(I)} + 1, r - 1]$). Summing over all nonconsecutive subsets of $[i'_x, j'_x]$ without excluding $\{1, r\}$ changes the left- and right-edge factors.
- **Compiling counterexample**: `Papers.arxiv_2603_20053.errata_lemma4_1_boundary_exclusion` (`Papers/arxiv_2603_20053/MainResults.lean`) verifies in rank $r = 2$ for nonempty $I = \{2\} \subseteq [1, 2]$ ($I^c = [1, 1]$) that $m_q(\tilde{\alpha}_2, \alpha_{\{2\}}) = X$, whereas summing over all $\mathcal{I}_1 \in \mathrm{NC}([1, 1]) = \{\emptyset, \{1\}\}$ gives $\wp_q(\alpha_1) - \wp_q(0) = X - 1 \ne X$.
- **Formalized statement**: Formalized in both equivalent forms in `Papers/arxiv_2603_20053/MainResults.lean`:
  1. `slQMult_alphaSubset_eq_prod_complementIntervals`, indexing each factor directly over `(Finset.Icc p.1 p.2 \ {1, r}).nonconsecutiveSubsets`; and
  2. `slQMult_alphaSubset_eq_prod_slAltSet_complementIntervals`, filtering elements $\sigma \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ generated by nonconsecutive subsets of `[p.1, p.2]` (`slAltSetIntervalSlice`), where membership in $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ automatically enforces $1, r \notin \mathcal{I}_x$.

## Source & Attribution

- **Title**: *On the $q$-multiplicity of sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$*
- **Author(s)**: Matt McClinton
- **Copyright**: Copyright © 2026 Matt McClinton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20053 (`arXiv:2603.20053v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, proposition, lemma, theorem, and corollary in Sections 1–4 of
`arXiv:2603.20053v1` (`weightmultpaper.tex`) is formalized inside
`namespace Papers.arxiv_2603_20053` under standard Lean axioms, stated directly on canonical
shared carriers:

- **Lie algebra, Cartan subalgebra, root system, and Weyl group**: the concrete traceless matrix
  Lie algebra $\mathfrak{sl}_{r+1}(\mathbb{C}) = \mathrm{sl}(\mathrm{Fin}(r + 1), \mathbb{C})$
  with its diagonal Killing Cartan subalgebra `specialLinearDiagonalCartan r ℂ`, Killing root
  pairing `slRootSystem r = IsKilling.rootSystem (specialLinearDiagonalCartan r ℂ)`, standard
  positive base `slBase r = specialLinearKillingBase r ℂ`, highest root $\tilde{\alpha}_r$, Weyl
  vector $\rho_r$, dot action $\sigma \cdot \lambda = \sigma(\lambda + \rho_r) - \rho_r$, and
  explicit symmetric-group isomorphism `slWeylGroupEquivPerm : slWeylGroup r ≃* Equiv.Perm (Fin (r + 1))`.
- **Lusztig's $q$-analogs of Kostant's partition and weight multiplicity functions**:
  $\wp_q(\nu) = \mathrm{kostantQPartition}(\nu) \in \mathbb{Z}[X]$ (`slWPQ`), the Weyl alternation
  set $\mathcal{A}(\lambda, \mu) = \mathrm{weylAlternationSet}(\lambda, \mu)$ (`slAltSet`), and
  $m_q(\lambda, \mu) = \mathrm{kostantQMultiplicity}(\lambda, \mu) \in \mathbb{Z}[X]$ (`slQMult`),
  recovering classical `TauCeti.kostantPartition` and `TauCeti.kostantMultiplicity` upon evaluating
  at $q = 1$ (`eval_one_slWPQ`, `eval_one_slQMult`).
- **Canonical interval partitions and nonconsecutive subsets**: `Finset.intervalPartition`,
  `Finset.intervalCount`, `Finset.IsNonconsecutive`, and `Finset.nonconsecutiveSubsets`.

### Headline Theorems

1. **Weyl Alternation Set Characterization & Fibonacci Enumeration** (`WeylAlternation.lean`):
   - `mem_slAltSet_alphaSubset_iff` and `slAltSetEquivNonconsecutiveSubsets` (Theorem 2.6): for
     $I \subseteq [1, r]$, $\sigma \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ if and only if
     $\sigma = \prod_{i \in S} s_i$ for a unique nonconsecutive subset
     $S \subseteq [2, r - 1] \setminus I$.
   - `card_slAltSet_alphaSubset` (Corollary 1.3, proved in Section 2): for nonempty
     $I = [i_1, j_1] \sqcup \dots \sqcup [i_{n(I)}, j_{n(I)}] \subseteq [1, r]$,
     $$|\mathcal{A}(\tilde{\alpha}_r, \alpha_I)| = F_{i_1} \cdot \left(\prod_{x=1}^{n(I)-1} F_{i_{x+1} - j_x + 1}\right) \cdot F_{r - j_{n(I)} + 1}.$$
2. **Kostant $q$-Partition Factorization & Two Outer Positive Roots** (`PartitionFactorization.lean`,
   `RankTwoBlocks.lean`):
   - `slWPQ_alphaInterval_eq_shift` and `slWPQ_alphaInterval_eq` (Lemma 3.1):
     $\wp_q(\alpha_{i,j}) = \wp_q(\alpha_{1, j-i+1}) = X(X + 1)^{j - i}$.
   - `slWPQ_alphaSubset_eq_prod` (Lemma 3.2):
     $\wp_q(\alpha_I) = \prod_{(i_x, j_x) \in \mathrm{part}(I)} \wp_q(\alpha_{i_x, j_x})$.
   - `slQMult_zero` (Harris 2012, Eq. `(2)`) and `slQMult_alphaInterval` (Harry 2024, Eq. `(4)`):
     $m_q(\tilde{\alpha}_r, 0) = \sum_{t=1}^r X^t$ and $m_q(\tilde{\alpha}_r, \alpha_{i,j}) = X^{r - j + i - 1}$.
   - `slQMult_sum_two_outer_intervals` (Theorem 1.4, proved in Section 3): for
     $1 \le i \le r - 2$ and $1 \le j \le r - i - 1$,
     $$m_q(\tilde{\alpha}_r, \alpha_{1,i} + \alpha_{i+j+1,r}) = X^j - X^{j-1}.$$
3. **Product Factorization & General Closed-Form $q$-Multiplicity Formula** (`MainResults.lean`):
   - `slQMult_alphaSubset_eq_prod_complementIntervals` and
     `slQMult_alphaSubset_eq_prod_slAltSet_complementIntervals` (Lemma 4.1, Eq. `(34)`): factors
     $m_q(\tilde{\alpha}_r, \alpha_I)$ across the maximal intervals of $I^c = [1, r] \setminus I$.
   - `factor_left_edge_eq_slQMult`, `factor_middle_gap_eq_slQMult`,
     `factor_right_edge_eq_slQMult`, and `complementInterval_factors_eq_slQMult` (Theorem 4.2):
     identifies the left-edge, interior-gap, and right-edge complement factors with lower-rank
     weight $q$-multiplicities.
   - `slQMult_alphaSubset` (Corollary 1.5, Eq. `(5)`): for every rank $r \ge 1$ and nonempty
     $I \subseteq [1, r]$ with $n(I) = \mathrm{intervalCount}(I)$,
     $$m_q(\tilde{\alpha}_r, \alpha_I) = (X - 1)^{n(I) - 1}\, X^{r + 1 - |I| - n(I)}.$$
   - `kostantMultiplicity_alphaSubset`: classical $q = 1$ specialization, showing
     $m(\tilde{\alpha}_r, \alpha_I) = 1$ when $n(I) = 1$ and $0$ when $n(I) \ge 2$.

Note that in Lean's `ℕ` arithmetic, the exponent $r - |I| - n(I) + 1$ of `slQMult_alphaSubset` is
written `r + 1 - I.card - I.intervalCount` (`r + 1 ≥ I.card + I.intervalCount` by
`Finset.card_add_intervalCount_le`) so that `r = I.card` ($I = [1, r]$, $n(I) = 1$) evaluates to
$0$ rather than `0 - 1 + 1 = 1` under truncated subtraction. Four statement discrepancies in
`arXiv:2603.20053v1` are documented with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Preliminaries, lines 44–133) | `Papers/arxiv_2603_20053/RootSystemPrelims.lean`, `Papers/arxiv_2603_20053/Defs.lean` | Killing root system of $\mathfrak{sl}_{r+1}(\mathbb{C})$, simple/positive roots, $\alpha_I$, Weyl group $W \simeq \mathfrak{S}_{r+1}$, dot action, Coxeter length, $\wp_q$, $\mathcal{A}(\lambda, \mu)$, $m_q(\lambda, \mu)$, and $q = 1$ specializations |
| Section 1 (Eqs. `(1)` & `(3)`, Cor. 1.3) & Section 2 (lines 137–369) | `Papers/arxiv_2603_20053/WeylAlternation.lean` | Proposition 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5, Theorem 2.6, Proposition 2.7, Corollary 1.3, and Eqs. `(1)` & `(3)` |
| Section 3 (Lemmas 3.1 & 3.2, lines 370–402) | `Papers/arxiv_2603_20053/PartitionFactorization.lean` | Lemma 3.1, non-straddling union factorization, and Lemma 3.2 |
| Section 1 (Eqs. `(2)` & `(4)`, Thm. 1.4) & Section 3 (lines 403–692) | `Papers/arxiv_2603_20053/RankTwoBlocks.lean` | Harris Eq. `(2)` (`slQMult_zero`), Harry Eq. `(4)` (`slQMult_alphaInterval`), boundary/interior block sums, and Theorem 1.4 via the $A, B, C, D$ partition |
| Section 1 (Cor. 1.5) & Section 4 (lines 693–1051) | `Papers/arxiv_2603_20053/MainResults.lean` | Lemma 4.1 (Eq. `(34)`), Theorem 4.2, Corollary 1.5 (Eq. `(5)`), classical $q = 1$ specialization, and formalization notes counterexamples |
| Top-level export | `Papers/arxiv_2603_20053.lean` | Public re-export of all paper modules |
