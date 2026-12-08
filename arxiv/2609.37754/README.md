# Restricted Binomial GCDs at Primes Congruent to -1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Restricted Binomial GCDs at Primes Congruent to -1*
- **Author(s)**: John Fairfax-Ball
- **Copyright**: Copyright © 2026 John Fairfax-Ball (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37754 (`arXiv:2609.37754v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) and Mathlib formalization of John Fairfax-Ball's preprint *Restricted Binomial GCDs at Primes Congruent to -1* (`arXiv:2609.37754`, dated 25 September 2026 in `main.tex` and recorded as publication date 2026-09-29 in `SOURCE_LICENSE.txt`; no separate version suffix is recorded in the local source metadata).

All definitions, lemmas, propositions, theorems, and corollaries in the compiled manuscript are formalized inside `namespace Papers.arxiv_2609_37754` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars.

One preliminary theorem strictly generalizes the source statement: `padicValNat_restrictedBinomGcd_eq_zero_iff` omits the redundant divisibility hypothesis $m \mid N$, since the no-borrow equivalence holds for every $m \ge 3$, $m < N$, and prime $p \equiv -1 \pmod m$.

## Module & Section Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1, §3–§5 | [Preliminaries.lean](Papers/arxiv_2609_37754/Preliminaries.lean) | `restrictedBinomGcd`, `evenDigitSum`, `oddDigitSum`, `borrowCount`, `carryCount`, `kummer_valuation`, `kummer_valuation_carry`, `padicValNat_choose_eq_zero_iff_digits_le`, `IsSignedZeroSum`, `IsProperSignedZeroSumBelow`, `dvd_iff_isSignedZeroSum_digitSums`, `minimal_isSignedZeroSum_iff`, `padicValNat_restrictedBinomGcd_eq_zero_iff` |
| §1, §6 | [MinusOneValuation.lean](Papers/arxiv_2609_37754/MinusOneValuation.lean) | `minusOneFormula`, `zmodeq_neg_one_iff_mod_eq`, `eq_sub_one_or_lt_of_prime_zmodeq_neg_one`, `minus_one_valuation`, `minus_one_valuation_mod` |
| §7–§8 | [PlusOneScaling.lean](Papers/arxiv_2609_37754/PlusOneScaling.lean) | `plusOneFormula`, `plus_one_valuation`, `plus_one_valuation_mod`, `borrowCount_pow_mul`, `padicValNat_choose_pow_mul`, `scaling_valuation` |
| §6 Remark, §9 | [SmallModuli.lean](Papers/arxiv_2609_37754/SmallModuli.lean) | `modulusThreeFormula`, `modulus_three_valuation`, `modulusFourFormula`, `modulus_four_valuation`, `modulusSixFormula`, `modulus_six_valuation`, `mctague_exception_valuation`, `mctague_exception_gcd`, branch witnesses |
| Umbrella re-export | [`Papers.arxiv_2609_37754`](Papers/arxiv_2609_37754/) | Publicly imports all four submodules |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_37754'
```

## Related formalizations

- **jfairfaxball-348/pascal-minus-one (Lean 4 formalization by John Fairfax-Ball)** ([https://github.com/jfairfaxball-348/pascal-minus-one](https://github.com/jfairfaxball-348/pascal-minus-one)) — Author's original Lean 4 formalization accompanying arXiv:2609.37754 (2026; Palomar PALOMAR-2026-09-25-000017); this Lean 4 package is an independent AI-generated formalization from the paper.
