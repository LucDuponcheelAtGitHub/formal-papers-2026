# Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pitchayut Saengrungkongka, *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture* (`arXiv:2609.02041`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All compiled mathematical statements in `ap_covering_paper.tex` (`arXiv:2609.02041`) are formalized without modification to their hypotheses or conclusions. Routine formalization guards (such as explicit `j * d ≤ x` conditions on natural-number subtraction in `IsAPCovering` and explicit positive-base domain guards in real logarithms and fractional powers) are handled directly inside the definitions and theorem statements.

## Source & Attribution

- **Title**: *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture*
- **Author(s)**: Pitchayut Saengrungkongka
- **Copyright**: Copyright © 2026 Pitchayut Saengrungkongka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02041 (`arXiv:2609.02041v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, propositions, lemmas, conjectures, and theorems of `ap_covering_paper.tex` (`arXiv:2609.02041`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional results**:
  - The $3$-AP covering lower bound (`|A ∩ {0, ..., n}| > (√2 - ε) √n` for sufficiently large `n`).
  - The Fourier-analytic sparse covering theorem for every integer `k ≥ 6` (`|A ∩ {0, ..., n}| < n^((k - 2) / (k - 1) - ε)` eventually) and the consequent refutation of the Kiss–Sándor–Yang conjecture for all `k ≥ 6`.
  - The arithmetic sparse covering theorem (`|A ∩ {0, ..., n}| < n^(1 - c / log log k)` for all sufficiently large `k` and sufficiently large `n`).
- **Conditional result**:
  - The deduction from the Arithmetic Kakeya Conjecture (`Int.ArithmeticKakeyaConjecture`, stated explicitly as a `Prop` hypothesis from `PaperLib.Combinatorics.Additive.ArithmeticKakeya`) that for every `ε > 0` and all sufficiently large `k`, every `k`-AP covering set satisfies `|A ∩ {0, ..., n}| > n^(1 - ε)` for all sufficiently large `n`.

In `lemma_crt`, the paper's asymptotic prime number theorem bound on the first `n` primes above $2^{100k}$ is replaced without changing the theorem statement by an explicit strictly increasing sequence of primes built recursively from Bertrand's postulate (`log Q = O(n^2) = o(1.001^n)`). In `lemma_arithmetic`, the bound on the product of small primes uses Chebyshev's explicit lower bound (`Chebyshev.pi_ge_of_four_le`). In `lemma_sampling`, independent Bernoulli sampling over $\{0, \dots, N - 1\}$ is modeled directly via exact finite weighted sums over subsets of `Finset.range N`.

## Source-to-Module Mapping

| Source section / item | Lean module | Primary declaration(s) |
|:--- |:--- |:--- |
| Section 1, Definition 1 | `Papers/arxiv_2609_02041/Defs.lean` | `IsAPCovering` |
| Section 1, Proposition 2 | `Papers/arxiv_2609_02041/Defs.lean` | `threeAPCovering_card_lower_bound` |
| Section 1, Conjecture 3 (`conj:general_k`) | `Papers/arxiv_2609_02041/Defs.lean` | `KissSandorYangConjecture` |
| Sections 2 & 3, base-$N$ tensor power | `Papers/arxiv_2609_02041/Defs.lean` | `baseNDigitSet`, `isAPCovering_baseNDigitSet`, `exists_eventually_ncard_lt_rpow_baseNDigitSet` |
| Section 1.1, Conjecture (`conj:arithmetic_kakeya`) | `PaperLib/Combinatorics/Additive/ArithmeticKakeya.lean` | `Int.kakeyaProj`, `Int.ArithmeticKakeyaConjecture` |
| Section 2, Lemma (`lem:fourier`) | `Papers/arxiv_2609_02041/FourierConstruction.lean` | `uniformExp`, `lemma_fourier` |
| Section 2, Lemma (`lem:crt`) | `Papers/arxiv_2609_02041/FourierConstruction.lean` | `lemma_crt` |
| Section 2, Lemma (`lem:smoothing`) | `Papers/arxiv_2609_02041/FourierConstruction.lean` | `lemma_smoothing`, `exists_smoothing_of_le` |
| Section 2, Lemma (`lem:sampling`) | `Papers/arxiv_2609_02041/SamplingAndFourierThm.lean` | `lemma_sampling` |
| Section 2, Theorem (`thm:fourier`) & refutation of `conj:general_k` | `Papers/arxiv_2609_02041/SamplingAndFourierThm.lean` | `thm_fourier`, `not_kissSandorYangConjecture_of_six_le` |
| Section 3, Lemma (`lem:arithmetic`) | `Papers/arxiv_2609_02041/ArithmeticConstruction.lean` | `lemma_arithmetic` |
| Section 3, Theorem (`thm:arithmetic`) | `Papers/arxiv_2609_02041/ArithmeticConstruction.lean` | `thm_arithmetic` |
| Section 4, Theorem (`thm:arithmetic_kakeya`) | `Papers/arxiv_2609_02041/KakeyaRelation.lean` | `thm_arithmetic_kakeya` |
| Umbrella export | `Papers/arxiv_2609_02041.lean` | Re-exports all paper modules under `Papers.arxiv_2609_02041` |
