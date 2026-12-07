# On Carmichael Numbers Constructed from Consecutive Jacobsthal Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: Hayat Bensella, *On Carmichael Numbers Constructed from Consecutive Jacobsthal Numbers* (`arXiv:2610.26065`, `sn-article.tex`).

None.

## Source & Attribution

- **Title**: *On Carmichael Numbers Constructed from Consecutive Jacobsthal Numbers*
- **Author(s)**: Hayat Bensella
- **Copyright**: Copyright © 2026 Hayat Bensella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26065 (`arXiv:2610.26065v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository contains a full formalization of every definition, lemma, and theorem in Hayat Bensella's preprint `arXiv:2610.26065` (submitted 2026-10-19) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization reuses the canonical Mathlib predicate `Nat.IsCarmichael` and Korselt's criterion `Nat.isCarmichael_iff_korselt` (`Mathlib.NumberTheory.CarmichaelNumber`), together with the Jacobsthal sequence `Nat.jacobsthal` and its Binet identity `Nat.three_mul_cast_jacobsthal_eq` (`PaperLib.NumberTheory.FibonacciPolynomial.Lucas`).

## Section-to-Module Mapping

| Source location | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| Section 1 | Binet formula $J_k = (2^k - (-1)^k)/3$ | `Preliminaries`: `three_mul_jacobsthal_int`, `jacobsthal_eq_binet_int`, `jacobsthal_eq_binet_rat` |
| Section 2, Lemma 1 | $J_k$ is odd for all $k \ge 1$ | `Preliminaries`: `odd_jacobsthal` |
| Section 2, Lemma 2 | $\gcd(J_k, J_{k+1}) = 1$ and $\gcd(J_k, J_{k+2}) = 1$ | `Preliminaries`: `coprime_jacobsthal_succ`, `coprime_jacobsthal_add_two`, `jacobsthal_gcd_eq_one` |
| Section 2, Korselt's criterion | Squarefreeness and $p - 1 \mid N - 1$ for Carmichael numbers | `Mathlib.NumberTheory.CarmichaelNumber`: `Nat.isCarmichael_iff_korselt` |
| Section 3, Lemma 3 | Necessary divisibility conditions for $J_t, J_{t+1}, J_{t+2}$ | `Preliminaries`: `korselt_jacobsthal_dvd` |
| Section 3, Subsection 3.1 | First divisibility forces $n$ odd ($n \ge 5$) | `MainTheorem`: `odd_of_first_divisibility` |
| Section 3, Subsection 3.2 | Second divisibility forces $n \le 4$ | `MainTheorem`: `le_four_of_first_two_divisibilities` |
| Section 3, Subsection 3.3 | Small cases $n = 1, 2, 3, 4$ | `MainTheorem`: `not_isCarmichael_jacobsthal_triple_of_le_four` |
| Section 1 / Section 3, Theorem 1 | No product $(2^m J_n + 1)(2^m J_{n+1} + 1)(2^m J_{n+2} + 1)$ of three primes is Carmichael | `MainTheorem`: `not_isCarmichael_jacobsthal_triple`, `not_isCarmichael_of_three_mul_eq_binet` |
| Non-vacuity witnesses | Explicit prime triples $(m, n) = (1, 2)$ and $(1, 4)$ | `MainTheorem`: `jacobsthal_triple_prime_witness_one_two`, `jacobsthal_triple_prime_witness_one_four` |

## Verification

- Umbrella target: `Papers.arxiv_2610_26065` (`Papers/arxiv_2610_26065.lean`).
- Formalization notes: see `## Formalization Notes` (`None.`).
