# A Necessary Condition for a Romanoff Type Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Xiao-Hui Yan and Ya-Ting Xu
- **Title**: *A necessary condition for a Romanoff type theorem*
- **Source**: `arXiv:2610.28237v1` (v1; CC-BY 4.0; compiled TeX source
  `romanoff_necessity_final_noAI.tex`)
- **Umbrella module**: [`Papers.arxiv_2610_28237`](Papers/arxiv_2610_28237/)

## Source & Attribution

- **Title**: *A necessary condition for a Romanoff type theorem*
- **Author(s)**: Xiao-Hui Yan, Ya-Ting Xu
- **Copyright**: Copyright © 2026 Xiao-Hui Yan, Ya-Ting Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28237 (`arXiv:2610.28237`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1) | [`PaperLib.NumberTheory.RomanoffSumset.DaiPanTheorem`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/RomanoffSumset/DaiPanTheorem.lean) | `Nat.daiPan_pos_lowerAsymptoticDensity_primeSquareSumset` |
| Section 1 (Theorem 1.2) | [`MainTheorems.lean`](Papers/arxiv_2610_28237/MainTheorems.lean) | `Nat.primeSquareSumset_hasAsymptoticDensity_zero` |
| Section 1 (Corollary 1.3) | [`MainTheorems.lean`](Papers/arxiv_2610_28237/MainTheorems.lean) | `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff` |
| Section 2 (Lemma 2.1) | [`LocalSieve.lean`](Papers/arxiv_2610_28237/LocalSieve.lean) | `Nat.chiMod4`, `Nat.sieveRecipSum`, `Nat.sieveModulus`, `Nat.sieveDeviation`, `Nat.sieve_integer_bound`, `Nat.sieve_unit_bound` |
| Section 2 (Lemma 2.2) | [`PrimeSquareBounds.lean`](Papers/arxiv_2610_28237/PrimeSquareBounds.lean) | `Nat.sieve_ordinary_count_le`, `Nat.sieve_ordinary_count_bound`, `Nat.sieve_prime_pair_count_bound` |
| Section 3 (Main proofs & checks) | [`MainTheorems.lean`](Papers/arxiv_2610_28237/MainTheorems.lean) | `Nat.primeSquareSumset_hasAsymptoticDensity_zero`, `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff`, `Nat.witness_divSeq_hasAsymptoticDensity_zero` |

## Formalization Notes

- **Axioms and completeness**: All proofs are kernel-checked with zero `sorry` and zero custom axioms, relying only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Explicit external theorem hypotheses**: Following the source paper's citations of external results stated without proof, two cited theorems are taken as explicit `Prop` hypotheses rather than reproved from scratch:
  - The Prime Number Theorem for Arithmetic Progressions (`PNTArithProg`, citing Davenport, *Multiplicative Number Theory*, Chapter 20) is taken as an explicit `Prop` hypothesis by the prime-pair count bound of Lemma 2.2 (`lem_primes_prime_count` and `lem_primes`), Theorem 1.2 (`thm_zero`), and the necessity direction of Corollary 1.3 (`cor_criterion_necessity`).
  - Theorem 1.1 of Dai–Pan (`DaiPanTheorem`) is additionally taken as an explicit `Prop` hypothesis by the biconditional criterion in Corollary 1.3 (`cor_criterion`).
- **Unconditional results**: Lemma 2.1 (`lem_local` / `Nat.sieve_integer_bound` and `Nat.sieve_unit_bound`), the ordinary-count bound of Lemma 2.2 (`lem_primes_ordinary_count` / `Nat.sieve_ordinary_count_bound`), and the growth-condition necessity direction of Corollary 1.3 (`growthCond_of_pos_lowerDensity`) are proved unconditionally without either external hypothesis.
