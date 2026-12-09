# Szemerédi's theorem with random differences and Arithmetic Kakeya

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gabriel Dahia, *"Szemerédi's theorem with random differences and
Arithmetic Kakeya"* (`arXiv:2610.18859v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source (`main.tex`,
strictly before `\end{document}`) of Gabriel Dahia, *"Szemerédi's theorem with random differences
and Arithmetic Kakeya"*, `arXiv:2610.18859v1` (2026-10-13).

### Lower bound $k \ge 2$ omitted in Theorem 2.1 (`main.tex`, lines 236–241, `arXiv:2610.18859v1`)

- **Compiled statement**: Theorem 2.1 (citing Varnavides 1959 and
  Y. Zhao, *Graph Theory and Additive Combinatorics*, 2023, Theorem 9.3.1) states:
  *"Let $k \in \mathbb{N}$, $\delta > 0$ and let $n \in \mathbb{N}$ be sufficiently large. If
  $S \subset [n]$ satisfies $|S| \ge \delta n$, then it contains at least $\varepsilon n^2$
  $k$-APs, for $\varepsilon = \varepsilon(\delta, k) > 0$."*
- **Note**: Throughout the paper, $\mathbb{N} = \{1, 2, 3, \dots\}$ denotes the positive
  integers (see e.g. line 96, *"perfect $\ell$-th power, for some fixed $\ell \in \mathbb{N}$"*,
  and line 126, $\mathcal{D}_k(S)$), and a $k$-term arithmetic progression is a subset
  $P = \{a, a + d, \dots, a + (k - 1)d\} \subseteq S$ with common difference $d \in \mathbb{N}$
  (lines 126, 165, and 287). While Theorem 1.1, Lemma 1.2, and Theorem 2.2 explicitly assume
  $k \ge 3$ (and Zhao 2023, Theorem 9.3.1 states Varnavides' theorem for $k \ge 3$), Theorem 2.1
  writes $k \in \mathbb{N}$, which includes $k = 1$. At $k = 1$, $\{a + i \cdot d \mid 0 \le i < 1\}
  = \{a\}$ is a singleton subset regardless of $d$, so any $S \subseteq [n]$ contains exactly
  $|S| \le n$ $1$-term progression subsets—strictly fewer than $\varepsilon n^2$ once
  $n > 1 / \varepsilon$.
- **Counterexample witness (`Defs.lean` and `Varnavides.lean`)**:
  `Papers.arxiv_2610_18859.card_arithProgsIn_one` proves `#(arithProgsIn 1 S) = #S` for every
  finite set $S$, and `Papers.arxiv_2610_18859.not_varnavides_one` refutes the existence of
  $\varepsilon > 0$ and $n_0 \in \mathbb{N}$ satisfying the bound at $k = 1$ and $\delta = 1/2$
  using $S = \{1, \dots, n\} \subseteq \{1, \dots, n\}$.
- **Amended statement (`Varnavides.lean`)**: `Papers.arxiv_2610_18859.varnavides` proves the
  sharp supersaturation bound for all $k \ge 2$ (`2 ≤ k`) and all $\delta > 0$. Because Lemma 1.2
  only invokes Theorem 2.1 for $k \ge 3$, Lemma 1.2 and Theorem 1.1
  are completely unaffected.

### Conventions and Domain Encoding

- **Positive-integer convention ($\mathbb{N} = \mathbb{Z}_{\ge 1}$, $[n] = \{1, \dots, n\}$)**:
  Lean's `ℕ` includes `0`, whereas the source paper uses $\mathbb{N} = \{1, 2, 3, \dots\}$ and
  $[n] = \{1, \dots, n\}$. Accordingly, $[n]$ is modeled as `Finset.Icc 1 n`, non-trivial
  common differences satisfy `0 < d`, and `1 ≤ n₀` guards finite-$n$ power and floor expressions.
- **Iterated logarithm domain for $k \ge 3$**: For every integer $k \ge 3$, $\log k > \log e = 1$
  and hence $\log \log k > 0$ (`Papers.arxiv_2610_18859.log_log_pos_of_three_le`), so the
  exponent $-c / \log \log k$ in Theorem 1.1, Lemma 1.2, and Theorem 2.2 is strictly negative
  without hitting `Real.log` totalization defaults.

## Source & Attribution

- **Title**: *Szemerédi's theorem with random differences and Arithmetic Kakeya*
- **Author(s)**: Gabriel Dahia
- **Copyright**: Copyright © 2026 Gabriel Dahia (retained under the Creative Commons Attribution
  4.0 International license; no separate verbatim copyright notice appears in the compiled LaTeX
  source).
- **Source**: https://arxiv.org/abs/2610.18859 (`arXiv:2610.18859v1`, 2026-10-13; arXiv math.CO
  (2026))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_18859.lean` and
  all files under `Papers/arxiv_2610_18859/`) and companion `README.md` are an
  AI-generated mathematical formalization adapted from `arXiv:2610.18859v1`, with a documented
  boundary repair in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- **Formalized version**: `arXiv:2610.18859v1` (all compiled content strictly before
  `\end{document}` in `main.tex`, Sections 1–2).
- **Axioms**: Every theorem in `Papers.arxiv_2610_18859` is proved under standard Lean axioms
  only (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms or external conjectures
  are assumed. In particular, both external inputs used in Section 2—Varnavides' supersaturation
  theorem (`varnavides`, deduced from the finitary Szemerédi theorem `Dynamics.szemeredi_nat`) and
  the Green–Ruzsa arithmetic Kakeya construction (`green_ruzsa_arithmetic_kakeya`, proved via
  modular quadratic starting points, the Chinese remainder theorem, Chebyshev prime bounds, and
  base-$Q$ digit lifting)—are proved in full under standard Lean axioms.
- **Statement boundary note**: Theorem 2.1 writes $k \in \mathbb{N}$
  without explicitly restricting to $k \ge 2$; when $k$-term progressions in $S \subseteq [n]$ are
  counted as subsets, $k = 1$ yields at most $n$ singletons (`not_varnavides_one`). Theorem
  `varnavides` proves the sharp bound for all $k \ge 2$, while Lemma 1.2 and Theorem 1.1 assume
  $k \ge 3$ and hold without modification (see `## Formalization Notes`).

## Mathematical Overview

For $S \subseteq [n] = \{1, \dots, n\}$, let $\mathcal{D}_k(S)$ (`arithProgDiffSet`,
`arithProgDiffFinset`) denote the set of positive common differences of $k$-term arithmetic
progressions contained in $S$, and let $[n]_p$ (`ProbabilityTheory.setBernoulli (Finset.Icc 1 n:
Set ℕ) p`) denote a $p$-random subset of $[n]$. The main theorem (`szemeredi_random_differences`,
Theorem 1.1) establishes the existence of an absolute constant $c > 0$ such that for every
$k \ge 3$ and $\delta > 0$, there exists $C = C(\delta, k) > 0$ such that whenever
$p(n) \ge C n^{-c / \log \log k}$ for all sufficiently large $n$,
$$\mathbb{P}_{D \sim [n]_{p(n)}}\!\big(\exists\, S \subseteq [n],\; |S| \ge \delta n \land
\mathcal{D}_k(S) \cap D = \emptyset\big) \longrightarrow 0 \quad (n \to \infty).$$

The deduction proceeds through a small cover lemma (`fingerprints`, Lemma 1.2): combining
Varnavides' $\varepsilon n^2$ progression count (`varnavides`, Theorem 2.1) with Green and Ruzsa's
set $Y \subseteq [C_k n]$ of size $|Y| \le n^{1 - c / \log \log k}$ containing a $k$-progression of
every common difference $d \in [n]$ (`green_ruzsa_arithmetic_kakeya`, Theorem 2.2) yields a cover
$\mathcal{F} \subseteq 2^{[n]}$ of size at most $C_k n \exp(n^{1 - c / \log \log k})$ such that
every $\delta$-dense $S \subseteq [n]$ contains some $F \in \mathcal{F}$ with
$|\mathcal{D}_k(F)| \ge \gamma n$, allowing a union bound over $\mathcal{F}$ to succeed.

## Module Structure & Source Correspondence

| Module | Source sections & labels | Key declarations in `namespace Papers.arxiv_2610_18859` |
|:--- |:--- |:--- |
| [`Papers/arxiv_2610_18859.lean`](Papers/arxiv_2610_18859/) | Top-level re-export umbrella | Exports `Defs`, `Varnavides`, `ArithmeticKakeya`, `Main` |
| [`Defs.lean`](Papers/arxiv_2610_18859/Defs.lean) | Sec. 1 notation ($\mathcal{D}_k(S)$, $[n]_p$, $\mathcal{H}_k$, $\mathcal{H}_{k,p}$), Sec. 2 $k = 2$ remark & shift helpers | `arithProgFinset`, `IsNontrivialArithProg`, `arithProgsIn`, `arithProgDiffSet`, `arithProgDiffFinset`, `intTranslateInter`, `intTranslateImage`, `IsIntTranslateSubset`, `avoidsRandomDiffsEvent`, `measurableSet_avoidsRandomDiffsEvent`, `arithProgHypergraph`, `randomArithProgHypergraph`, `two_ap_diffs_iff_Icc_subset_sub`, `sqrt_le_card_of_Icc_subset_arithProgDiffFinset` |
| [`Varnavides.lean`](Papers/arxiv_2610_18859/Varnavides.lean) | Sec. 2, Theorem 2.1 & $k = 1$ boundary witness | `varnavides`, `varnavides_arithProgHypergraph`, `not_varnavides_one`, `card_arithProgsIn_two`, `varnavides_two_explicit`, `exists_dense_subset_arithProgsIn_ge` |
| [`ArithmeticKakeya.lean`](Papers/arxiv_2610_18859/ArithmeticKakeya.lean) | Sec. 2, Theorem 2.2 & Section 5 base-$Q$ construction | `log_log_pos_of_three_le`, `card_image_sq_add_mul_zmod_le`, `exists_modular_kakeya_block`, `green_ruzsa_arithmetic_kakeya_explicit`, `green_ruzsa_arithmetic_kakeya`, `green_ruzsa_arithmetic_kakeya_diffFinset` |
| [`Main.lean`](Papers/arxiv_2610_18859/Main.lean) | Sec. 1, Theorem 1.1, Lemma 1.2, Eqs. (1)–(2) & Sec. 2 proof of Lemma 1.2 | `fingerprints`, `fingerprints_explicit`, `fingerprints_diffSet`, `avoidsRandomDiffs_union_bound`, `prob_arithProgDiffSet_inter_eq_empty`, `prob_arithProgDiffSet_inter_eq_empty_le`, `szemeredi_random_differences_bound`, `szemeredi_random_differences`, `szemeredi_random_differences_hypergraph`, `exists_sparse_threshold_prob_seq`, `szemeredi_random_differences_nonvacuous` |

## Related formalizations

- [https://github.com/gdahia/SzemerediWithRandomDifferences](https://github.com/gdahia/SzemerediWithRandomDifferences) — Independent Lean 4 formalization referencing arXiv:2610.18859.
