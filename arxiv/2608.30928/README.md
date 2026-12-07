# Further Remarks on Separating Words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John W. Nicol, *"Further Remarks on Separating Words"* (`arXiv:2608.30928v1`).

All 13 numbered results (Theorems 1, 2, 6, 7; Propositions 3, 4, 5; Lemmas 8–13) together with the
unnumbered corollaries and extremal-function bounds in Sections 2–5 are formally proved without
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built directly on
`Mathlib.Computability.DFA`, `Mathlib.Computability.NFA`, `Mathlib.NumberTheory.Chebyshev`, and
`Mathlib.NumberTheory.Primorial`.

## Source & Attribution

- **Title:** *Further Remarks on Separating Words*
- **Author(s):** John Nicol
- **Copyright:** Copyright © 2026 John Nicol (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2608.30928 (`arXiv:2608.30928`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2608_30928.lean`: Public umbrella re-exporting all submodules.
- `Papers/arxiv_2608_30928/Defs.lean`: Deterministic and nondeterministic separation complexity
  (`DFASeparates`, `sep`, `NFASeparates`, `nsep`), equivalence of single-start and multi-start NFAs
  for separation (`nsep_eq_sInf_general`), determinization upper bound (`sep_le_two_pow_nsep`),
  reversal invariance of `nsep` (`nsep_reverse`), extremal functions `S`, `R`, `A`, `H`, binary
  difference words / boundaries / runs / Hamming distance (`diffWord`, `diffRuns`,
  `listHammingDist`), and a Chebyshev prime-nondivisor bound (`exists_prime_not_dvd_bound`).
- `Papers/arxiv_2608_30928/RunsAndConjugates.lean`: Section 2 (runs of differences and Hamming
  distance) and Section 3 (conjugate words and cyclic shifts).
- `Papers/arxiv_2608_30928/Nondeterministic.lean`: Section 4.1 (orientation asymmetry for
  nondeterministic separation and bounds on `A(q)`).
- `Papers/arxiv_2608_30928/DelimiterAutomata.lean`: Section 5.1 (the four-letter delimiter
  alphabet `DelimSym`, good blocks `goodBlock`, delimiter language `delimLang`, and the explicit
  `(k + 4)`-state reversed DFA `revDelimDFA`).
- `Papers/arxiv_2608_30928/Reversals.lean`: Sections 5.2–5.3 (universal replacement word, common
  image-minimizing suffix, hard delimiter pair, palindromic 3-bit binary code, exact-length
  padding, and the exponential forward/reverse DFA separation gap).
- `Papers/arxiv_2608_30928/DetVsNondet.lean`: Section 4.2 and Open Problem 1/3 consequences
  (unbounded forward/reverse DFA ratio, `nsep = Θ(log N)` on the reversal-gap pairs,
  `H(L) = Ω(log L / (log log L)^2)`, and `sep(w, x) = 2^{Θ(nsep(w, x))}`).
- `Papers/arxiv_2608_30928/Witnesses.lean`: Concrete non-degenerate ground witnesses for the
  definitions and theorems across all five sections.

## Results Formalized

All declarations live in `namespace Papers.arxiv_2608_30928`. All logarithms are base 2
(`Real.logb 2`).

| Source item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:few-runs`, L116–122) | `thm_few_runs` | `RunsAndConjugates.lean` |
| Section 2 Hamming-distance corollary (L146–148) | `cor_hamming_dist` | `RunsAndConjugates.lean` |
| Section 2 single-run corollary (L148–151) | `cor_single_run` | `RunsAndConjugates.lean` |
| Theorem 2 (`thm:conjugates`, L173–182) | `thm_conjugates` | `RunsAndConjugates.lean` |
| Proposition 3 (`prop:conjugate-lower`, L189–192) | `prop_conjugate_lower` | `RunsAndConjugates.lean` |
| Proposition 4 (`prop:conjugate-gcd-upper`, L208–211) | `prop_conjugate_gcd_upper` | `RunsAndConjugates.lean` |
| Proposition 5 (`prop:small-shift`, L243–246) | `prop_small_shift`, `prop_small_shift_explicit` | `RunsAndConjugates.lean` |
| Theorem 6 (`thm:nsep-asymmetry`, L312–321) | `thm_nsep_asymmetry`, `nsep_diff_unbounded`, `nsep_ratio_unbounded` | `Nondeterministic.lean` |
| Section 4.1 asymmetry-function bounds (L436) | `A_bounds` | `Nondeterministic.lean` |
| Theorem 7 (`thm:reversal-gap`, L454–465) | `thm_reversal_gap` | `Reversals.lean` |
| Section 4.2 NFA reversal invariance (L470) | `nsep_reverse` | `Defs.lean` |
| Section 4.2 / Open Problem 1 ratio (L85–89) | `sep_reversal_ratio_unbounded` | `DetVsNondet.lean` |
| Section 4.2 `nsep = Θ(log N)` on gap pairs (L481–487) | `nsep_reversal_gap_theta` | `DetVsNondet.lean` |
| Section 4.2 / Open Problem 3 bound on `H(L)` (L489–501) | `H_lower_bound` | `DetVsNondet.lean` |
| Section 4.2 exponential determinization gap (L503–512) | `sep_exp_nsep` | `DetVsNondet.lean` |
| Lemma 8 (`lem:delimiter-automata`, L559–562) | `lem_delimiter_automata` | `DelimiterAutomata.lean` |
| Lemma 9 (`lem:replacement-word`, L630–640) | `lem_replacement_word` | `Reversals.lean` |
| Lemma 10 (`lem:stable-suffix`, L715–723) | `lem_stable_suffix` | `Reversals.lean` |
| Lemma 11 (`lem:delimiter-pair`, L782–793) | `lem_delimiter_pair` | `Reversals.lean` |
| Lemma 12 (`lem:palindromic-code`, L877–890) | `lem_palindromic_code` | `Reversals.lean` |
| Lemma 13 (`lem:exact-length-padding`, L932–944) | `lem_exact_length_padding` | `Reversals.lean` |

## Implementation Notes

- In Theorem 1 (`thm:few-runs`) and its corollaries, the asymptotic bound $O(d \log n)$ is stated
  for $n \ge 2$ so that $\log_2 n \ge 1$ is strictly positive (at $n = 1$, two distinct binary words
  have $\operatorname{sep}(w, x) = 2$ while $\log_2 1 = 0$).
- Both Theorem 1 (`thm:few-runs`) and Proposition 4 (`prop:conjugate-gcd-upper`) replace the
  prime-number-theorem bound on $\operatorname{lcm}(1, \dots, x)$ by Mathlib's elementary Chebyshev
  lower bound (`Chebyshev.psi_ge_of_seven_le` and `Chebyshev.psi_sub_theta_le_mul_sqrt`), yielding
  unconditional proofs with explicit constants under standard Lean axioms.
- For Theorem 7 (`thm:reversal-gap`), the explicit elementary length bounds in Lemmas 9–12 give
  $c_0 = 16$ and $C = 52$ uniformly for all $N \ge 2$ and $L \ge N^{16N}$.
- In `lem_palindromic_code`, the equal-length hypothesis on $(r, s)$ is dropped as unnecessary:
  the conclusions `r'.length = 3 * r.length` and `s'.length = 3 * s.length` immediately preserve
  equality of lengths whenever `r.length = s.length`.
