# Pareto-Type Finite-Block Optimality for Source Codes: A Constrained Markov Example

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefano Della Fiore, *"Pareto-type finite-block optimality for source codes: a constrained Markov example"* (`arXiv:2605.03552v1`).

## Formalization Notes

1. **Section 4, proof of Lemma 6 (Tail saturation), intermediate identity leading to Eq. (7)**:
   - **Statement discrepancy in proof derivation**: With $n \ge 2$, $x \in \{0, \dots, n - 1\}$, $y = n - 1 - x$, $k = n + 1 + x$, and $m = k - 2 = 2x + y$ (written $x + 2y$ in the text), the text writes
     $$V_n(k) - N(k, n) = 2\Bigl(\sum_{j=0}^{x-1} U(m, j) - \sum_{j \ge x+1} U(m, j)\Bigr),$$
     omitting the $j = x$ term $U(m, x)$ from the subtracted upper sum when subtracting $N(k, n) = 4 U(m, x)$.
   - **Exact identity and impact**: Because $S_k / 2 = 2 \sum_{j \ge 0} U(m, j)$, $W_{<n}(k) = 4 \sum_{j \ge x+1} U(m, j)$, and $N(k, n) = 4 U(m, x)$, the exact difference is
     $$V_n(k) - N(k, n) = 2\Bigl(\sum_{j=0}^{x-1} U(m, j) - \sum_{j \ge x} U(m, j)\Bigr).$$
     The lemma conclusion $g_n(x) = 1$ for $x \ge (n + 1)/2$ holds unconditionally as stated because the termwise bound $U(m, x - 1 - r) \ge U(m, x + r)$ established in the proof already covers $r = 0$ ($j = x$).
   - **Formal verification**: Proved in [`SavingFormula.lean`](Papers/arxiv_2605_03552/SavingFormula.lean) via `tail_gap_identity_repaired`, with a concrete counterexample at $n = 3, x = 2$ (where $V_3(6) - N(6, 3) = 6$, while the expression omitting $j = x$ evaluates to $14$) in `tail_gap_proof_step_counterexample`.

## Source & Attribution

- **Title**: *Pareto-type finite-block optimality for source codes: a constrained Markov example*
- **Author(s)**: Stefano Della Fiore
- **Copyright**: Copyright © 2026 Stefano Della Fiore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03552 (`arXiv:2605.03552v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, corollary, and small-$n$ numerical remark in `arXiv:2605.03552v1` is formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2605_03552.lean`](Papers/arxiv_2605_03552/) — root entry module re-exporting all formalization components.
- [`MarkovSource.lean`](Papers/arxiv_2605_03552/MarkovSource.lean) — the constrained four-symbol Markov source $(X_i)_{i \ge 1}$ over $\mathcal X = \{A, B, C, D\}$, uniform one-dimensional marginals, admissible language $\mathcal A$, dyadic block probabilities, information cost $K(u)$, finite-block Shannon entropy $\frac{3}{2} n + \frac{1}{2}$, and the $\mathrm{Bin}(n - 1, 1/2)$ distribution of $M(X_1^n)$.
- [`Combinatorics.lean`](Papers/arxiv_2605_03552/Combinatorics.lean) — weighted binomial coefficients $U(m, j)$, Pascal recurrence, tail saturation inequality, central imbalance sequences $C_t, D_t, B_t, A_t$, formal and analytic generating function $D(z) = z / ((1 + z)\sqrt{1 - 8z})$, and Stirling/ratio asymptotics.
- [`ShortlexCode.lean`](Papers/arxiv_2605_03552/ShortlexCode.lean) — nonempty binary words $\{0, 1\}^+$, shortlex and information-cost orderings, rank order isomorphisms, canonical injective shortlex source code $C : \mathcal A \to \{0, 1\}^+$, cost-class recurrence and closed form $S_k$, exact gap identity $(2^k - 2) - T_{<k} = S_k / 2$, and codeword-length dichotomy $|C(u)| \in \{K(u) - 1, K(u)\}$.
- [`SavingFormula.lean`](Papers/arxiv_2605_03552/SavingFormula.lean) — one-bit saving indicator $I_n$, expected length decomposition $\mathbb{E}[|C(X_1^n)|] = \frac{3}{2} n + \frac{1}{2} - \mathbb{P}(I_n = 1)$, cost-length slice cardinalities $N(k, \ell)$, remaining short slots $V_n(k)$, conditional saving formula $g_n(x)$, right-tail saturation $g_n(x) = 1$ for $x \ge (n + 1)/2$ (with repaired intermediate identity and concrete counterexample; see `## Formalization Notes`), and exact expected block lengths $23/8$ ($n = 2$) and $71/16$ ($n = 3$).
- [`Optimality.lean`](Papers/arxiv_2605_03552/Optimality.lean) — one-bit saving probability lower bounds $\mathbb{P}(I_n = 1) \ge 1/2$ ($n \ge 1$) and $\mathbb{P}(I_n = 1) > 1/2$ ($n \ge 2$), uniform benchmark comparison $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n$ with equality iff $n = 1$, finite-block Pareto dominance over benchmark codes achieving $\frac{3}{2} n$, and the quantitative asymptotic gain $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n - c / \sqrt{n}$ for every $0 < c < \sqrt{2} / (18 \sqrt{\pi})$ and all sufficiently large $n$.

## Paper-to-Lean Index

| Paper Item (`arXiv:2605.03552v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (Finite-block Pareto dominance) | `ParetoDominates`, `shortlexCode_paretoDominates_of_expectedLength_eq`, `exists_injectiveSourceCode_paretoDominated` |
| Section 2, Lemma 1 (Uniform marginals) | `uniform_marginal`, `uniform_marginal_toReal` |
| Section 2, Definition 1 & Eq. (1) (Information cost $K$) | `infoCost`, `infoCostNat`, `infoCost_eq_nat`, `infoCost_eq_formula` |
| Section 3, Definitions 2–3 (Injective & shortlex source codes) | `IsInjectiveSourceCode`, `shortlexCode`, `shortlexCode_injective` |
| Section 3, Remark 1 (Small-$n$ numerical checks) | `expected_length_two`, `expected_length_three` |
| Section 3, Lemma 2 (Cost-class recurrence & closed form $S_k$) | `costClassCard_two`, `costClassCard_three`, `costClassCard_recurrence`, `costClassCard_closed_form_int`, `costClassCard_closed_form` |
| Section 3, Lemma 3 (Exact gap identity) | `exact_gap_identity`, `exact_gap_identity_real` |
| Section 3, Proposition 1 (Length dichotomy) | `length_dichotomy`, `length_dichotomy_counts` |
| Section 4, Eq. (2) & Binomial law of $M(X_1^n)$ | `expected_shortlexLength_eq_sub_savingProb`, `expected_infoCost_eq`, `blockEntropy_eq`, `cdCount_binomial_law` |
| Section 4, Lemma 4 (Closed form for $N(k, \ell)$) | `card_admissibleWordsOfLength_cdCount`, `sliceCard_eq`, `sliceCard_eq_four_mul_uCoeff` |
| Section 4, Lemma 5 (Conditional saving formula) | `condSavingProb_eq`, `savingProb_eq_sum` |
| Section 4, Lemma 6 (Tail saturation) | `tail_saturation`, `tail_gap_identity_repaired`, `tail_gap_proof_step_counterexample` |
| Section 4, Lemma 7 (Alternating-sum estimates) | `centralD_eq_alternating_sum`, `centralD_real_bounds`, `centralB_eq`, `centralB_real_bounds`, `centralDSeries_eq`, `centralD_hasSum` |
| Section 4, Lemma 8 (Key lemma) | `savingProb_one`, `savingProb_odd_ge`, `savingProb_even_ge`, `savingProb_ge_half`, `savingProb_gt_half` |
| Section 4, Corollary 1 (Uniform benchmark improvement) | `uniform_benchmark_le`, `uniform_benchmark_one`, `uniform_benchmark_lt`, `uniform_benchmark_eq_iff` |
| Section 4, Corollary 2 (Asymptotic $n^{-1/2}$ improvement) | `oddSavingMinorant_isLittleO_two_mul_add_one`, `evenSavingMinorant_isLittleO_two_mul`, `asymptotic_gain_odd`, `asymptotic_gain_even`, `asymptotic_sqrt_improvement` |
