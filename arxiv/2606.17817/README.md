# Characterizing Uniform Hypergraphs via Seidel Matrix and Seidel Energy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Alexander Guterman and Shib Sankar Saha**, *Characterizing uniform
hypergraphs via Seidel matrix and Seidel energy* (`arXiv:2606.17817v1`).

## Formalization Notes

This document records three boundary-hypothesis clarifications identified while formalizing
*Characterizing uniform hypergraphs via Seidel matrix and Seidel energy* by Alexander Guterman and
Shib Sankar Saha (`arXiv:2606.17817v1`, `DM.tex`). Each item cites
the compiled LaTeX location, provides a compiling Lean 4 counterexample satisfying the paper's
standing assumptions, and identifies the sharp amended statement proved in the formalization.

---

### 1. Theorem 3.6 (`\label{lem:frobmax}`, `DM.tex` lines 303–329, `arXiv:2606.17817v1`)

- **Compiled statement**: For a $k$-uniform hypergraph $\mathcal{H}$ on $n > 2$ vertices,
  $$\|\mathcal{S}(\mathcal{H})\|_F \le \left(n(n-1)\left(2\binom{n-2}{k-2} - 1\right)^2\right)^{1/2},$$
  "with equality if and only if $\mathcal{H} = \mathcal{C}_n^k$."
- **Note**: The upper bound and the sufficiency of $\mathcal{H} = \mathcal{C}_n^k$ hold for
  all $n > 2$ and $k \ge 2$. However, as noted inside Case (i) of the authors' proof (`DM.tex`
  lines 313–328), when $\binom{n-2}{k-2} = 1$ (namely $k = 2$ or $k = n$), the upper bound reduces
  to $\sqrt{n(n-1)}$. When $k = 2$, every simple graph $G$ on $n$ vertices has off-diagonal Seidel
  entries in $\{\pm 1\}$ and therefore satisfies $\|S(G)\|_F = \sqrt{n(n-1)}$, even when
  $G \ne K_n = \mathcal{C}_n^2$; similarly, when $k = n$, the edgeless $n$-uniform hypergraph has
  off-diagonal Seidel entries equal to $+1$ and also attains $\sqrt{n(n-1)}$. Uniqueness of
  $\mathcal{C}_n^k$ therefore requires Case (ii), $\binom{n-2}{k-2} > 1$, i.e., $2 < k < n$.
- **Lean counterexamples** (`Papers/arxiv_2606_17817/FrobeniusNorm.lean`, inside
  `namespace Papers.arxiv_2606_17817`):
  - `exists_two_uniform_fin_three_frobenius_eq_max_and_ne_complete`: exhibits the connected,
    simple, nonempty $2$-uniform path hypergraph on `Fin 3` ($n = 3 > 2$) with edges
    $\{\{0, 1\}, \{1, 2\}\}$, which attains $\|\mathcal{S}(\mathcal{H})\|_F = \sqrt{6}$ while
    differing from `TauCeti.UniformHypergraph.complete 2 (Fin 3)`.
  - `empty_three_fin_three_frobenius_eq_max_and_ne_complete`: shows that the simple $3$-uniform
    edgeless hypergraph on `Fin 3` ($k = n = 3 > 2$) attains $\sqrt{6}$ while differing from
    `TauCeti.UniformHypergraph.complete 3 (Fin 3)`.
- **Repaired Lean statements** (`Papers/arxiv_2606_17817/FrobeniusNorm.lean`):
  - `frobenius_norm_seidelMatrix_le_max` and `frobenius_norm_seidelMatrix_complete` (valid for all
    `2 < Fintype.card V` and `2 ≤ k`).
  - `frobenius_norm_seidelMatrix_eq_max_iff` (proving equality holds if and only if
    `H = TauCeti.UniformHypergraph.complete k V` under `2 < k` and `k < Fintype.card V`).

---

### 2. Lemma 4.11 (`\label{LHY3}`, `DM.tex` lines 660–665) and Theorem 4.12 (`\label{HY3}`, `DM.tex` lines 766–770, `arXiv:2606.17817v1`)

- **Compiled statements**: Lemma 4.11 states that the $k$-uniform hypertriangle $\mathcal{T}_3^k$
  (defined in Definition 4.10 on $3k - 3$ vertices) has Seidel spectrum consisting of $1$ with
  multiplicity $3k - 9$ together with $3 - k \pm \sqrt{k^2 - 4}$ (twice each) and
  $\frac{1}{2}(k - 3 \pm \sqrt{k^2 + 6k - 7})$, and Theorem 4.12 states
  $$\mathcal{E}(\mathcal{S}(\mathcal{T}_3^k)) = (3k - 9) + 4\sqrt{k^2 - 4} + \sqrt{k^2 + 6k - 7}.$$
- **Note**: Neither Lemma 4.11 nor Theorem 4.12 states the assumption $k \ge 3$ (which is
  explicitly included in Theorem 4.13, `DM.tex` line 779). In the $6$-cell partition of Lemma 4.11
  (`DM.tex` line 711), the interior vertex cells $\mathcal{X}_4, \mathcal{X}_5, \mathcal{X}_6$ have
  cardinality $k - 2$ and are nonempty only when $k \ge 3$. At $k = 2$, Definition 4.10 produces the
  connected, simple $2$-uniform triangle graph $\mathcal{T}_3^2 = K_3 = \mathcal{C}_3^2$ on $3$
  vertices, whose Seidel spectrum is $\{1, 1, -2\}$ and whose Seidel energy is $4$, whereas
  $3k - 9 = -3$ and $(3 \cdot 2 - 9) + 4\sqrt{4 - 4} + \sqrt{4 + 12 - 7} = 0 \ne 4$.
- **Lean counterexample** (`Papers/arxiv_2606_17817/Hypertriangle.lean`, inside
  `namespace Papers.arxiv_2606_17817`):
  - `hypertriangle_two_eq_complete`, `seidelSpec_hypertriangle_two`,
    `seidelEnergy_hypertriangle_two`, and `seidelEnergy_hypertriangle_two_ne_formula`.
- **Repaired Lean statements** (`Papers/arxiv_2606_17817/Hypertriangle.lean`):
  - `seidelSpec_hypertriangle` and `seidelEnergy_hypertriangle` (proved for all `3 ≤ k`, leaving
    Theorem 4.13 `seidelEnergy_hypertriangle_lt_complete` unchanged).

---

### 3. Lemma 5.19 (`\label{C1}`, `DM.tex` lines 1253–1258, `arXiv:2606.17817v1`)

- **Compiled statement**: For a binomial random variable $X$ with mean $\mu$ and "for any
  $\epsilon > 0$,"
  $$\mathbb{P}\bigl(|X - \mu| > \epsilon \mu\bigr) \le 2\exp\!\left(-\frac{\epsilon^2 \mu}{3}\right).$$
- **Note**: The quadratic Chernoff exponent $-\epsilon^2 \mu / 3$ holds for relative
  deviations $\epsilon \in (0, 1]$ (since $(1 + \epsilon)\log(1 + \epsilon) - \epsilon$ grows as
  $\epsilon \log \epsilon$ rather than quadratically as $\epsilon \to \infty$). For instance, when
  $X \sim \mathrm{Binomial}(1, 1/100)$ ($M = 1 \ge 1$, $p = 1/100 \in (0, 1)$, $\mu = 1/100$) and
  $\epsilon = 50 > 0$, one has $\mathbb{P}(|X - \mu| > \epsilon \mu) = 1/100$, whereas
  $2\exp(-\epsilon^2 \mu / 3) = 2\exp(-25/3) < 1/128 < 1/100$. Because Lemma 5.20
  applies Lemma 5.19 with $\epsilon_n = \sqrt{9 \log n / (p \binom{n-2}{k-2})} \to 0$ as
  $n \to \infty$, $\epsilon_n \le 1$ holds eventually and both Lemma 5.20 and Theorem 5.21 hold
  without modification.
- **Lean counterexample**:
  - `ProbabilityTheory.exists_binomial_abs_sub_gt_gt_two_mul_exp_of_one_lt`
    (`PaperLib/Probability/Combinatorics/RandomHypergraph/CodegreeConcentration.lean`,
    re-exported via `Papers/arxiv_2606_17817/RandomSeidelEnergy.lean`), certifying $M \ge 1$,
    $p \in (0, 1)$, and $\epsilon > 1$ for which the strict tail probability exceeds
    $2\exp(-\epsilon^2 \mu / 3)$.
- **Repaired Lean statements**
  (`PaperLib/Probability/Combinatorics/RandomHypergraph/CodegreeConcentration.lean`):
  - `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial` and
    `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_binomial` (proved for all `0 < ε` and
    `ε ≤ 1`).

## Source & Attribution

- **Title**: *Characterizing uniform hypergraphs via Seidel matrix and Seidel energy*
- **Authors**: Alexander Guterman and Shib Sankar Saha
- **Source**: [https://arxiv.org/abs/2606.17817](https://arxiv.org/abs/2606.17817) (`arXiv:2606.17817v1`, submitted 2026-06-16)
- **Copyright & Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (no separate copyright reservation notice appears in the compiled LaTeX source).
- **Source License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — canonical deed [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties of any kind, pursuant to Section 4(b) of CC0 1.0.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2606_17817/`, the umbrella module `Papers/arxiv_2606_17817.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from the source preprint `arXiv:2606.17817v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by Alexander Guterman, Shib Sankar Saha, or any affiliated institution.

## Mathematical Scope

Every definition, lemma, theorem, remark, and example in `arXiv:2606.17817v1` (`DM.tex`) is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no `megatheorem` dependencies, and no open-conjecture hypotheses. All paper declarations are encapsulated inside `namespace Papers.arxiv_2606_17817`.

All cited external prerequisites invoked in the paper — Horn and Johnson's finite $\ell_p$ norm inequalities, Brouwer and Haemers' equitable-quotient spectrum inclusion, Nikiforov's asymptotic energy law $\mathcal{E}(G) = (\frac{4}{3\pi} + o(1)) n^{3/2}$ for $G(n, 1/2)$, Gutman's theorem that almost all graphs are non-hypoenergetic, and the two-sided binomial multiplicative Chernoff bound — are proved in Lean under standard Lean axioms.

Three boundary-hypothesis clarifications (uniqueness in Theorem 3.6 requiring $2 < k < n$, the $k \ge 3$ requirement for the $6$-cell hypertriangle spectrum and energy formulas in Lemma 4.11 and Theorem 4.12, and the $\varepsilon \le 1$ range in the quadratic Chernoff bound of Lemma 5.19) are documented with compiling counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2606.17817v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2606_17817.lean` | Public re-export of all six paper modules |
| Section 2 (*Preliminaries*) & Definition 3.2 | `Papers/arxiv_2606_17817/Defs.lean` | `IsSimpleHypergraph`, `pairCodegree`, `hypergraphAdjMatrix`, `hypergraphSeidelMatrix`, `hypergraphSeidelSpec`, `hypergraphSeidelEnergy`, `IsLinearUniform`, `uniformAdjMatrix`, `seidelMatrix`, `seidelSpec`, `seidelEnergy`, isomorphism invariance, and `SimpleGraph` Seidel bridges (`graphSeidelEnergy`, `graphSeidelEnergy_top`) |
| Subsections 3.1–3.2 (*Extremal Frobenius norms of Seidel matrices of hypergraphs*) | `Papers/arxiv_2606_17817/FrobeniusNorm.lean` | `frobenius_norm_seidelMatrix_eq`, `sum_codegree_powersetCard_two_eq`, `sum_offDiag_codegree_eq` (Lemma 3.1), `sqrt_card_mul_sub_one_le_frobenius_norm_seidelMatrix`, `frobenius_norm_seidelMatrix_eq_sqrt_iff_isLinearUniform` (Theorem 3.3), `seidelSpec_complete` (Lemma 3.5), `frobenius_norm_seidelMatrix_le_max`, `frobenius_norm_seidelMatrix_complete`, and `frobenius_norm_seidelMatrix_eq_max_iff` (Theorem 3.6) |
| Subsection 3.3 (*Lower and upper bounds for the Seidel energy of hypergraphs*) | `Papers/arxiv_2606_17817/SeidelEnergyBounds.lean` | `lp_norm_le_and_le_card_rpow_mul` (Lemma 3.7), `hypergraphSeidelEnergy_frobenius_sandwich`, `seidelEnergy_frobenius_sandwich` (Lemma 3.8), `seidelEnergy_le_upper_bound` (Theorem 3.9), `seidelEnergy_min_and_linear_bounds` (Theorem 3.10), and `seidelEnergy_lt_general_upper_of_isLinearUniform` (Remark 3.11) |
| Section 4 part 1 (*Complete Seidel energy and Seidel-equitable vertex partitions*) | `Papers/arxiv_2606_17817/EquitablePartition.lean` | `HasCompleteMinGraphSeidelEnergy` (Conjecture 4.1), `HasCompleteMinSeidelEnergy` (Question 4.2), `seidelEnergy_complete` (Theorem 4.3), `setCharVec`, `finsetCharVec`, `partitionCharMatrix`, `equitableQuotient`, `roots_charpoly_equitableQuotient_le` (Definitions 4.4–4.5 and Lemma 4.6), and `IsSeidelEquitable`, `seidelQuotientMatrix`, `seidelQuotientMatrix_roots_le_seidelSpec` (Definitions 4.7–4.8 and Lemma 4.9) |
| Section 4 part 2 (*Hypertriangle & failure of Haemers' conjecture*) & Section 6 (*Concluding remark*) | `Papers/arxiv_2606_17817/Hypertriangle.lean` | `hypertriangle` (Definition 4.10), `seidelSpec_hypertriangle` (Lemma 4.11), `seidelEnergy_hypertriangle` (Theorem 4.12), `seidelEnergy_hypertriangle_lt_complete`, `exists_seidelEnergy_lt_complete`, `not_hasCompleteMinSeidelEnergy` (Theorem 4.13), `not_isHyperenergetic_top`, `exists_isHyperenergetic_fin_twelve`, `IsSeidelHyperenergetic`, `IsSeidelNonHyperenergetic`, and `isSeidelNonHyperenergetic_hypertriangle` (Section 6) |
| Section 5 (*Random uniform hypergraphs and Seidel non-hypoenergeticity*) | `Papers/arxiv_2606_17817/RandomSeidelEnergy.lean` (reusing `PaperLib/Probability/Combinatorics/BinomialRandomGraph/{CoupledWigner,RandomEnergy}.lean` and `PaperLib/Probability/Combinatorics/RandomHypergraph/{Basic,CodegreeConcentration}.lean`) | Nikiforov's random graph energy theorem (Lemma 5.5), Gutman's non-hypoenergeticity theorem (Theorem 5.8), `IsSeidelHypoenergetic`, `IsSeidelNonHypoenergetic` (Definition 5.9), `TauCeti.UniformHypergraph.binomialRandomMeasure` (Definition 5.11 and Example 5.12), binomial codegree law (Remark 5.15), factorial/asymptotic binomial identities (Lemmas 5.17–5.18), two-sided Chernoff bound (Lemma 5.19), uniform pairwise codegree concentration (Lemma 5.20), and `tendsto_binomialRandomMeasure_isSeidelNonHypoenergetic`, `almostAllSeidelNonHypoenergetic`, `tendsto_ncard_isSeidelNonHypoenergetic_div_card` (Theorem 5.21) |
