# Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhichen Liu, *Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients* (`arXiv:2609.33278`).

## Source & Attribution

- **Title**: Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients (arXiv title: Prime-Detecting Identities from Dirichlet Inversion)
- **Author**: Zhichen Liu
- **Copyright**: Copyright © 2026 Zhichen Liu (retained by the author under the source license)
- **Source**: [arXiv:2609.33278v2](https://arxiv.org/abs/2609.33278) (`prime_detecting_identities.tex`, `arXiv:math.NT`, staged 2026-09-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: As stated in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed source material and adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2609_33278/` and `Papers/arxiv_2609_33278.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, Lambert-series identities, factorization cases, and prime characterizations into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all compiled mathematical definitions, generating identities, propositions, and theorems in `prime_detecting_identities.tex` (Sections 1 and 3–9). Every declaration is proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem assumptions.

## Module Overview & Section Mapping

| Paper section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 & §8 definitions (`H_k`, `F_k`, `R_k`), boundary values | `Papers/arxiv_2609_33278/Defs.lean` | `ArithmeticFunction.primeCriterionH`, `ArithmeticFunction.primeCriterionF`, `ArithmeticFunction.remainderTermR`, `ArithmeticFunction.primeCriterionF_one_eighteen`, `ArithmeticFunction.remainderTermR_one_eighteen` |
| §3 Lambert series & §4 local values, Proposition 3 (`prop:factorization-cases`) | `Papers/arxiv_2609_33278/GeneratingAndCases.lean` | `ArithmeticFunction.mobius_lambert_eq`, `ArithmeticFunction.jordan_lambert_eq`, `ArithmeticFunction.inverse_lambert_eq`, `ArithmeticFunction.sigmaInverse_prime_power_cases`, `ArithmeticFunction.factorizationCases_trichotomy`, `ArithmeticFunction.factorizationCase_ab2_existsUnique`, `ArithmeticFunction.factorizationCase_ab2_values` |
| §1 & §5 Theorem 1 (`thm:two-function`) | `Papers/arxiv_2609_33278/TwoFunction.lean` | `ArithmeticFunction.twoFunction_eq_zero_iff_prime`, `ArithmeticFunction.twoFunction_classical_eq_zero_iff_prime` |
| §1 & §6 Theorem 2 (`thm:main`) | `Papers/arxiv_2609_33278/ThreeFunction.lean` | `ArithmeticFunction.threeFunction_eq_zero_iff_of_eq_one`, `ArithmeticFunction.threeFunction_eq_zero_iff_of_two_le`, `ArithmeticFunction.threeFunction_eq_zero_iff` |
| §7 Theorem 4 (`thm:companion`) & §8 Proposition 5 (`prop:remainder`) | `Papers/arxiv_2609_33278/CompanionAndRemainder.lean` | `ArithmeticFunction.companion_eq_neg_one_iff_prime`, `ArithmeticFunction.pow_eq_two_add_moebius_add_jordanTotient_add_remainder`, `ArithmeticFunction.threeFunction_add_remainder_eq`, `ArithmeticFunction.threeFunction_add_remainder_eq_zero_iff_prime` |
| Public umbrella re-export | `Papers/arxiv_2609_33278.lean` | Re-exports all five paper modules |

General reusable prerequisites developed alongside this formalization—specifically the Dirichlet inverse `ArithmeticFunction.sigmaInverse`, Euler-product formulas for `ArithmeticFunction.jordanTotient`, `Nat.Cubefree` with its prime-exponent trichotomy and canonical $n = ab^2$ factorization, and the formal Lambert-series identities—live in `PaperLib/NumberTheory/ArithmeticFunction/DivisorInverse.lean`.

## Verification

- Lean toolchain: `leanprover/lean4:v4.36.0`
- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2609_33278'`
