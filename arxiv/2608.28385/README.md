# Separating Words with Automata in the Half-adversarial Case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gabriel Bathie, *"Separating Words with Automata in the Half-adversarial Case"* (`arXiv:2608.28385`).

## Source & Attribution

- **Title**: *Separating Words with Automata in the Half-adversarial Case*
- **Author(s)**: Gabriel Bathie
- **Copyright**: \Copyright{Gabriel Bathie}
- **Source**: https://arxiv.org/abs/2608.28385 (`arXiv:2608.28385v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the separating words problem, given two distinct words `u, v` over a finite alphabet, one seeks the minimum number of states `sep u v` of a deterministic finite automaton (DFA) accepting one word and rejecting the other. This formalization proves **Theorem 1.1** (`thm_main` and `thm_main_le`) unconditionally: for any `C > 0`, a uniformly random binary word `u` of length `n ≥ 4` can with probability at least `1 - 1 / n^C` be separated from every distinct binary word `v ≠ u` by a DFA of size `O((log₂ n)^(7/3) · (log₂ log₂ n)^3)`.

The formalization also includes a completely self-contained, elementary proof under standard Lean axioms of Chase's `O(m^(1/3) polylog m)` separating-words upper bound (`chase_separating_words`, with explicit `O(m^(1/3) (log₂ m)^3)` bound) used inside Lemma 4.2, combining Fine–Wilf periodicity, disjoint-window occurrence-counting DFAs, Chebyshev's `θ` prime-product bound, and Chebyshev polynomials `T_k`.

## Modules

- `Papers/arxiv_2608_28385/Defs.lean`: DFA separation (`Separates`, `sep`, `sepMax`), deterministic finite transducers (`DFT` with `Cslib.Automata.Transducer` instance), transducer–DFA composition (Lemma 2.3 and Corollary 2.4), `t`-sparsity (Definition 4.1), the `(2k - 1)`-state block transducer `blockTransducer`, and prefix/suffix/KMP factor DFAs.
- `Papers/arxiv_2608_28385/NumberTheory.lean`: Fact 2.5 (`fact_modp`, `exists_prime_mod_ne`) via `Chebyshev.theta_ge`, length separation (`sep_of_length_ne`), and prime-product lower bounds (`prod_primes_Ioc_ge_exp`).
- `Papers/arxiv_2608_28385/ChasePeriodicity.lean`: Fine–Wilf periodicity (`hasPeriod_gcd`), aperiodic distinguishing subwords (`exists_aperiodic_distinguishing_subword`), and disjoint-window aligned occurrence DFAs (`disjointWindowDFA`, `sep_le_of_alignedOccCount_ne`).
- `Papers/arxiv_2608_28385/Chase.lean`: Power-sum vanishing (`power_sum_eq_of_mod_eq`), Chebyshev multiplicity bound (`chebyshev_power_sum_bound`), and the unconditional `O(m^(1/3) (log₂ m)^3)` separating-words upper bound (`chase_separating_words`).
- `Papers/arxiv_2608_28385/Sparse.lean`: Binary run-length encoding (`runLengthEncode`), Case 1–3 automata and transducer (`transitionCountDFA`, `trailingRunDFA`, `runModTransducer`), and Lemma 4.2 (`lemma_sparse_explicit`, `lemma_sparse`).
- `Papers/arxiv_2608_28385/Chernoff.lean`: Theorem A.1 (`thm_chernoff`, `pmf_iid_chernoff`).
- `Papers/arxiv_2608_28385/Random.lean`: Lemma 4.3 (`lemma_random`), Lemma 4.4 (`lemma_distinct_counterexample`, `lemma_distinct_of_diff_lt`, `lemma_distinct_of_dvd`), no-repeated-factor separation (`sep_le_of_no_repeated_factor`, `prob_repeated_factor_le`), Theorem 1.1 (`thm_main_le`, `thm_main`), and non-vacuity witnesses.
- `Papers/arxiv_2608_28385.lean`: Top-level re-export module for `Papers.arxiv_2608_28385`.

## Correspondence with the Source Paper

| Paper Item | Source Location | Lean Declaration (`namespace Papers.arxiv_2608_28385`) |
|---|---|---|
| DFA & separation `sep(u, v)`, `sep(n)` | §2.1 (`main.tex:124–155`) | `Separates`, `sep`, `sepMax` (over `Mathlib.Computability.DFA`) |
| Transducer (DFT) | §2.1 (`main.tex:157–173`) | `DFT`, `DFT.instCslibTransducer` (over `Cslib.Automata.Transducer`) |
| Lemma 2.3 (`lemma:compose-transducer`) | §2.1 (`main.tex:177–180`) | `lemma_compose_transducer` |
| Corollary 2.4 (`cor:compose`) | §2.1 (`main.tex:195–198`) | `cor_compose`, `DFT.sep_le_transduce_mul` |
| Fact 2.5 (`fact:modp`) | §2.2 (`main.tex:204–207`) | `fact_modp`, `exists_prime_mod_ne` |
| Length separation (`|u| ≠ |v|`) | §2.2 (`main.tex:208–215`) | `sep_of_length_ne` |
| Chase's upper bound (cited) | §1, §4.1 (`main.tex:69,279`) | `chase_separating_words` |
| Definition 4.1 (`t`-sparse) | §4.1 (`main.tex:270–272`) | `IsSparse` |
| Lemma 4.2 (`lemma:sparse`) | §4.1 (`main.tex:274–277`) | `lemma_sparse`, `lemma_sparse_explicit` |
| Block transducer `T_w` (`2k - 1` states) | §4.2 (`main.tex:360–381`) | `BlockState`, `card_blockState`, `blockTransducer`, `blockTransducer_transduce_eq` |
| Lemma 4.3 (`lemma:random`) | §4.2 (`main.tex:384–388`) | `lemma_random` |
| Lemma 4.4 (`lemma:distinct`) | §4.2 (`main.tex:415–418`) | `lemma_distinct_counterexample`, `lemma_distinct_of_diff_lt`, `lemma_distinct_of_dvd` |
| Theorem 1.1 (`thm:main`) | §1, §4.3 (`main.tex:78–81,428–435`) | `thm_main_le` (`|v| ≤ n`), `thm_main` (unrestricted `v ≠ u`) |
| Theorem A.1 (`thm:chb`, Chernoff) | Appendix A (`main.tex:461–465`) | `thm_chernoff`, `pmf_iid_chernoff` |

## Upstream Dependencies Reused

- **Mathlib**: `DFA` (`Mathlib.Computability.DFA`), `Chebyshev.theta` / `Chebyshev.theta_ge` (`Mathlib.NumberTheory.Chebyshev`), `primorial` / `primorial_le_four_pow` (`Mathlib.NumberTheory.Primorial`), `Polynomial.Chebyshev.T` (`Mathlib.RingTheory.Polynomial.Chebyshev`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`), `ProbabilityTheory.iIndepFun.mgf_sum` / `ProbabilityTheory.measure_ge_le_exp_mul_mgf` (`Mathlib.Probability.Moments.Basic`).
- **CSLib**: `Cslib.Automata.Transducer` (`Cslib.Computability.Automata.Transducers.Transducer`).
- **CslibFrontier**: `Cslib.BitString.uniformList` / `uniformList_take` / `toOuterMeasure_map_uniformList_toReal` (`CslibFrontier.Probability.BitString`), `Cslib.BitString.listRows` / `uniformList_map_listRows` (`CslibFrontier.Probability.BitString.UniformSplit`), `Cslib.Probability.PMF.iid` (`CslibFrontier.Probability.IID`), `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl` (`CslibFrontier.Probability.PMF.Event`), `Cslib.Probability.PMF.toReal_false_eq_one_sub` (`CslibFrontier.Probability.PMF.Bool`).

## Formalization Notes

- **Lemma 4.4 (`lemma:distinct`, `main.tex:415–424`, `arXiv:2608.28385`)**: The statement in the source paper reads *"Let `u, v` be distinct words of length `n`. Then for any `k`, there exists `T ∈ ℱ_k` such that `T(u) ≠ T(v)`."* When `k` does not divide `n` (in addition to the tacit requirement `k ≥ 1`), the transducer `T_w` emits an output symbol only upon completing each full block of length `k` and produces no output on the trailing `n mod k` letters (`main.tex:372`). Consequently, two distinct words of length `n` that agree on their first `k · ⌊n / k⌋` positions and differ only in the final `n mod k` positions have identical images under every `T_w ∈ ℱ_k`. A concrete counterexample (`n = 3`, `k = 2`, `u = [true, true, false]`, `v = [true, true, true]`) is proved in `Papers.arxiv_2608_28385.lemma_distinct_counterexample`. The sharp repaired versions are formalized as `lemma_distinct_of_diff_lt` (requiring `0 < k` and a differing index `i < k * (n / k)`) and `lemma_distinct_of_dvd` (requiring `0 < k` and `k ∣ n`). Theorem 1.1 (`thm_main_le` and `thm_main`) remains valid for every `n ≥ 4` without requiring `k ∣ n`: if `u` and `v` of length `n` agree on the first `k * (n / k)` positions, they differ in their suffix of length `k` and are separated directly in `k + 1 = O(log₂ n)` states by `suffixMatchDFA`.
