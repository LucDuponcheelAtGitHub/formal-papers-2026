# Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings* by Thomas Konstantinovsky and Gur Yaari (`arXiv:2604.26190`).

All definitions, algorithms, propositions, theorems, and corollaries in the compiled paper (`main.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. One boundary discrepancy in the equality condition of Theorem 6.2 (`main.tex:628-629`) is documented below with a verified counterexample and sharp repaired characterization in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings*
- **Author(s)**: Thomas Konstantinovsky, Gur Yaari
- **Copyright**: Copyright © 2026 Thomas Konstantinovsky, Gur Yaari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26190 (`arXiv:2604.26190v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2604_26190` and are re-exported by `Papers/arxiv_2604_26190.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Sentinel wrapping (`SentinelChar`, `sentinelWrap`), bilateral tokens (`BilateralToken`), maximal runs (`leadingRunLen`, `trailingRunLen`, `leadingRun`, `trailingRun`), recursive and iterative decomposition (`peel`, `decompose`, `decomposeIter`), reconstruction (`nest`, `stripSentinels`, `reverse`), active spans (`activeSpans`), peeling kernel (`peelingKernel`), worked example `cassayff`, and empty-string remark. |
| `Correctness.lean` | Reversibility (Theorem 4.2), uniqueness (Theorem 4.3), nested spans (Proposition 4.4), alphabet multiset partition & total symbol length (Proposition 4.5), and sentinel/terminal token invariants (Proposition 4.6). |
| `RunPairing.lean` | Run-length encoding (`Run`, `rle`, `expandRle`, `numRuns`), the Run-Pairing Theorem (Theorem 6.2), reversal/dilation/tandem-repetition consequences, counterexample to the even-length equality claim, and its sharp repaired characterization. |
| `Image.lean` | Exact characterization of valid bilateral token sequences (`IsValidTokenSeq`, Theorem 6.9, Section 6.5 & Appendix A.3). |
| `Structural.lean` | Admissible bilateral run-peeling decompositions (`AdmissiblePeel`), greedy optimality (Theorem 6.4), even-run uniqueness and odd-run non-uniqueness witness (Corollary 6.5), kernel structure and palindrome symmetry (Corollary 6.7), run-length locality (Proposition 6.8), and character-level edit stability. |
| `Probability.lean` | Uniform i.i.d. random string model (`iidStringMeasure`), exact binomial run-count law and expected token count with `O(1)` asymptotic bound (Theorem 5.2), exact closed-form variance (Corollary A.1), and kernel alphabet probabilities (Corollary A.2). |
| `ComplexityDecompose.lean` | Lossless word-RAM token encoding (`encodeSymbol`, `encodeToken`, `encodeTokens`, `decodeTokens`), 18-register iterative `Flashback-Decompose` program (`decomposeCode`, `decomposeProgram`) on `Cslib.WordRAM`, `O(n)` time and space bounds, and model-independent `Ω(n)` lower bound (Theorem 5.1). |
| `ComplexityReverse.lean` | 15-register two-pass, two-pointer iterative `Flashback-Reverse` program (`reverseCode`, `reverseProgram`) on `Cslib.WordRAM`, `O(n)` time and space bounds, and model-independent `Ω(n)` lower bound (Theorem 5.1). |

## Source-to-Lean Statement Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_26190` |
| :--- | :--- |
| Definition 2.1 (`def:runs`, L119–125) | `leadingRunLen`, `trailingRunLen`, `leadingRun`, `trailingRun`, `leadingRun_maximal`, `trailingRun_maximal` |
| Definition 2.2 (`def:sentinel`, L127–133) | `SentinelChar`, `sentinelWrap` |
| Definition 2.3 (`def:token`, L135–142) | `BilateralToken`, `BilateralToken.isTerminal`, `BilateralToken.front`, `BilateralToken.back` |
| Definition 2.4 (`def:operators`, L144–149) | `decompose`, `reverse` |
| Algorithms 1–2 (`alg:decompose`, `alg:peel`, L174–232) | `decompose`, `peel` |
| Algorithms 3–4 (`alg:reverse`, `alg:nest`, L253–284) | `reverse`, `nest`, `stripSentinels` |
| Section 3.3 worked example `CASSAYFF` (L301–381) | `cassayff`, `decompose_cassayff`, `reverse_decompose_cassayff` |
| Remark 4.1 (`rem:empty`, L396–402) | `decompose_nil`, `reverse_decompose` |
| Theorem 4.2 (`thm:reversibility`, L407–410) | `nest_peel`, `nest_decompose`, `reverse_decompose`, `decompose_injective` |
| Theorem 4.3 (`thm:uniqueness`, L438–442) | `IsPeelDecomp`, `IsFlashbackDecomp`, `isFlashbackDecomp_iff`, `existsUnique_isFlashbackDecomp` |
| Proposition 4.4 (`prop:nesting`, L461–467) | `Span`, `activeSpans`, `activeSpans_adj_step`, `activeSpans_strictAnti_Ico`, `length_activeSpans` |
| Proposition 4.5 (`thm:alphabet`, `cor:total_symbol_length`, L474–483) | `multiset_symbols_decompose`, `sum_multiset_symbols_decompose`, `sum_length_symbols_decompose` |
| Proposition 4.6 (`prop:sentinel`, `lem:terminal`, L491–497) | `decompose_first_of_ne_nil`, `isTerminal_iff_last_decompose`, `symbols_ne_nil_of_mem_decompose` |
| Theorem 5.1 (`thm:time_decompose`, `thm:time_reverse`, `thm:space`, L512–518) | `decomposeProgram_computesListInTime`, `decomposeProgram_linear_space`, `decompose_lowerBound`, `reverseProgram_computesListInTime`, `reverseProgram_computes_valid_reverse`, `reverseProgram_linear_space`, `reverse_lowerBound` |
| Theorem 5.2 (`thm:expected_k`, L542–552) | `hasLaw_numRuns_sub_one`, `expected_token_count`, `expected_token_count_asymptotic_bound`, `expected_token_count_isBigO` |
| Definition 6.1 (`def:rle`, L585–599) | `Run`, `rle`, `expandRle`, `IsValidRle`, `numRuns`, `isValidRle_and_expandRle_iff` |
| Theorem 6.2 (`thm:run_pairing`, L601–630) | `pairRuns`, `peel_eq_pairRuns_rle`, `length_peel_eq_ceil_half_numRuns`, `length_decompose_eq_one_add_ceil_half_numRuns`, `decompose_content_token_eq`, `decompose_terminal_token_odd`, `decompose_terminal_token_even`, `length_decompose_le_ceil_half_length`, `length_decompose_eq_upper_bound_of_numRuns_eq`, `run_pairing_bound_equality_counterexample`, `length_decompose_eq_upper_bound_iff`, `length_decompose_eq_upper_bound_iff_of_odd` |
| Immediate consequences (Reversal, Dilation, Tandem repetition, L729–740) | `length_decompose_reverse`, `decompose_reverse_content`, `peelingKernel_reverse`, `dilate`, `peel_dilate`, `decompose_dilate`, `tandemRepeat`, `numRuns_tandemRepeat`, `decompose_tandemRepeat_periodic` |
| Definition 6.3 (`def:admissible`, L751–767) | `AdmissiblePeel` |
| Theorem 6.4 (`thm:optimality`, L769–773) | `admissiblePeel_length_ge`, `peel_attains_min_admissible` |
| Corollary 6.5 (`cor:optimality_even`, L804–808) | `admissiblePeel_unique_of_even`, `admissiblePeel_nonunique_odd_witness` |
| Definition 6.6 (`def:kernel`, L827–831) | `peelingKernel`, `contentKernel`, `peelingKernel_eq_getElem_last` |
| Corollary 6.7 (`thm:kernel_alphabet`, L833–845) & Palindromes (L853–861) | `peelingKernel_eq_odd`, `peelingKernel_eq_even`, `alphabetCard_peelingKernel_le_two`, `alphabetCard_peelingKernel_eq_one_iff`, `alphabetCard_peelingKernel_eq_two_iff`, `palindrome_iff_rle_symmetric`, `palindrome_iff_flashback` |
| Proposition 6.8 (`prop:run_length_locality`, `cor:single_run_locality`, L871–887) & Edit stability (L904–909) | `run_length_locality`, `run_length_locality_finset`, `single_run_locality`, `numRuns_insert_diff_le_two`, `length_decompose_insert_diff_le_one`, `numRuns_subst_diff_le_two`, `length_decompose_subst_diff_le_one` |
| Theorem 6.9 (`thm:image`, L921–956 & Appendix A.3 L1107–1139) | `IsSingleRun`, `IsOneOrTwoRuns`, `IsValidTokenSeq`, `isValidTokenSeq_decompose`, `decompose_reverse_of_isValidTokenSeq`, `mem_range_decompose_iff` |
| Algorithm 5 (`alg:decompose_iter`, Appendix A.1 L1037–1068) | `peelIterAux`, `decomposeIter`, `decomposeIter_eq_decompose`, `decomposeProgram` |
| Corollary A.1 (`cor:var_k`, Appendix A.2 L1080–1091) | `variance_token_count`, `variance_token_count_two` |
| Corollary A.2 (`cor:kernel_random`, Appendix A.2 L1093–1103) | `prob_kernel_alphabet_eq_one`, `prob_kernel_alphabet_eq_one_binary`, `tendsto_prob_kernel_alphabet_eq_one` |

## Upstream Libraries Reused

- **Mathlib**: `List.Palindrome` (`Mathlib.Data.List.Palindrome`), `ProbabilityTheory.binomial` (`Mathlib.Probability.Distributions.Binomial`), `ProbabilityTheory.variance` (`Mathlib.Probability.Moments.Variance`), `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`), `MeasureTheory.Measure.pi`, `Finset`, `Multiset`.
- **CSLib**: `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`).
- **cslib-frontier**: `Cslib.WordRAM` (`CslibFrontier.Computability.WordRAM.{ListOutput,Footprint,OutputLowerBound,CountingLoop,Notation,InputArray,SymbolicExec.Call}`).

## Formalization Notes

### Equality Condition in Theorem 6.2 (`thm:run_pairing`, `main.tex:628-629`, `arXiv:2604.26190`)

In Theorem 6.2 (`main.tex:628-629`, with proof at `main.tex:663-665`), the preprint states the upper bound $k \le \lceil n/2 \rceil + 1$ for every non-empty string $s$ of length $n$, *"with equality exactly when every run has length $1$ (i.e. $r = n$)"*.

While $r = n$ is indeed sufficient (`Papers.arxiv_2604_26190.length_decompose_eq_upper_bound_of_numRuns_eq`), the necessity direction holds only when $n$ is odd. When $n \ge 2$ is even, the ceiling function identifies $r = n - 1$ and $r = n$, because $\lceil (n - 1)/2 \rceil = n/2 = \lceil n/2 \rceil$. Consequently, any even-length string with exactly one run of length $2$ and $n - 2$ runs of length $1$ also achieves $k = \lceil n/2 \rceil + 1$.

- **Verified counterexample**: `Papers.arxiv_2604_26190.run_pairing_bound_equality_counterexample` proves under standard Lean axioms that $s = [0, 0, 1, 2]$ over `Fin 3` satisfies $|s| = 4 > 0$, $|\mathcal{F}(s)| = 3 = \lceil 4/2 \rceil + 1$, and $r(s) = 3 \ne 4$.
- **Sharp characterization**: `Papers.arxiv_2604_26190.length_decompose_eq_upper_bound_iff` proves for every non-empty string $s$ that
  $$|\mathcal{F}(s)| = \lceil |s|/2 \rceil + 1 \iff r(s) = |s| \;\lor\; \bigl(\mathrm{Even}(|s|) \land r(s) = |s| - 1\bigr),$$
  and `Papers.arxiv_2604_26190.length_decompose_eq_upper_bound_iff_of_odd` recovers the exact equivalence $|\mathcal{F}(s)| = \lceil |s|/2 \rceil + 1 \iff r(s) = |s|$ whenever $|s|$ is odd.
