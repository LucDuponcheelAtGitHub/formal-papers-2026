# Formalization of `arXiv:2604.09491`: Graph Energy Maximisation for Integral Circulant Graphs of Order `n = p^2 q^3`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source analyzed: `icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`).

### 1. Prime-Pair and Order Counts for `p^2 q^3 ≤ 10^8` (Proposition 1.4, Table 2, and Section 5)

- **Compiled source locations (`arXiv:2604.09491`)**:
  - Proposition 1.4 (`\label{prop:computation}`, lines 231–233): *"Conjecture~\ref{conj:universal} holds for all 437 pairs of distinct odd primes $(p,q)$ with $p^2q^3\le10^8$."*
  - Table 2 (`\label{tab:computation}`, lines 415–436): *"over all $n=p^2q^3\le10^8$, $p\ne q$ odd primes (primes up to $467$...)"*, reporting *"Orders $n=p^2q^3$ tested: $618$"*, *"Distinct prime pairs $(p,q)$ covered: $437$"*, *"Largest prime appearing: $467$"*, and *"Total comparisons: $1{,}265{,}046$"*.
  - Section 5 (`\label{sec:conclusion}`, line 472): *"not just the 437 tested pairs."*

- **Note**:
  Under the stated domain `p, q` distinct odd primes with `p^2 q^3 ≤ 10^8`, the first prime `p` can reach `1913` (`1913^2 * 3^3 = 98,808,363 ≤ 10^8`), whereas `q` is bounded by `223` (`3^2 * 223^3 = 99,806,103 ≤ 10^8`). The source computation restricted candidate primes to `p, q ≤ 467` (note `(10^8)^(1/3) ≈ 464.16`, whose next prime is `467`). That restricted set contains exactly `618` ordered pairs `(p, q)` (`618 * 2047 = 1,265,046` comparisons) and `437` unordered pairs `{p, q}`. Across the full domain `p^2 q^3 ≤ 10^8`, there are:
  - `891` ordered pairs `(p, q)` and `891` distinct orders `n = p^2 q^3 ≤ 10^8` (`1,823,877 = 891 * 2047` divisor-set comparisons),
  - `710` distinct unordered prime pairs `{p, q}`,
  - largest prime appearing `1913`, and
  - `273 = 891 - 618 = 710 - 437` additional pairs with `479 ≤ p ≤ 1913` and `q ∈ {3, 5, 7}` satisfying `p^2 q^3 ≤ 10^8`.

- **Formalized counterexamples and amended statement** (in [`Computation.lean`](Papers/arxiv_2604_09491/Computation.lean)):
  - `Papers.arxiv_2604_09491.erratum_479_3_counterexample`: proves `(479, 3)` consists of distinct odd primes with `479^2 * 3^3 = 6,194,907 ≤ 10^8` and `¬ (479 ≤ 467)`.
  - `Papers.arxiv_2604_09491.erratum_1913_3_counterexample` and `Papers.arxiv_2604_09491.erratum_1913_is_largest`: proves `(1913, 3)` satisfies `1913^2 * 3^3 = 98,808,363 ≤ 10^8` and `1913` is the exact maximum prime in the full range.
  - `Papers.arxiv_2604_09491.erratum_count_discrepancy`: proves both the restricted `(618, 437)` counts and the true `(891, 710, 1,823,877)` counts (`273` omitted pairs).
  - `Papers.arxiv_2604_09491.proposition_computation`: proves the amended Proposition 1.4 across all `891` ordered pairs (`891` orders, `710` unordered pairs, `1,823,877` comparisons), establishing uniqueness of `dStar p q`, the closed-form energy formula, and the Kronecker factorization for every pair of distinct odd primes with `p^2 q^3 ≤ 10^8`.

## Source & Attribution

- **Title**: *Graph Energy Maximisation for Integral Circulant Graphs of Order $n = p^2q^3$*
- **Author(s)**: Diego Roldan
- **Copyright**: Copyright © 2026 Diego Roldan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09491 (`arXiv:2604.09491v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are formally verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Spectral and energy foundation** (`PaperLib.Combinatorics.SimpleGraph.IntegralCirculantSpectrum`): proves the So (2006) and Klotz–Sander (2007) characteristic polynomial factorization, spectral integrality, and divisor-grouped graph energy formula for `SimpleGraph.icgGraph n D` on `ZMod n`, along with `SimpleGraph.IsUniqueIcgEnergyMaximizer` and its reduction to `SimpleGraph.icgIntEnergy`.
- **Kronecker factorization & closed-form energy**: proves Theorem 1.1 (`thm:kronecker`, generalized to all distinct primes `p ≠ q`), Theorem 1.2 (`thm:formula`), and all seven sample evaluations of Table 3 (`tab:sample`).
- **Unconditional proof of Conjecture 1.3 (`conj:universal`)**: proves `universality` unconditionally for every pair of distinct odd primes `(p, q)` using exact bivariate polynomial certificates over the two cones `p = 3 + u, q = 5 + u + v` and `q = 3 + u, p = 5 + u + v`, plus a sharpness tie at `(p, q) = (3, 2)` (`{1, 2, 4, 9, 18, 24, 36}` tying `dStar 3 2` at energy `286`).
- **Computational verification & count formalization note** (`prop:computation`, Table 2, Section 5): verifies universality, the closed-form energy formula, and Kronecker factorization over the entire domain `p^2 q^3 ≤ 10^8` and documents the prime-pair count discrepancy (`618` / `437` / largest prime `467` vs. true `891` ordered pairs & orders / `710` unordered pairs / largest prime `1913`; see `## Formalization Notes`).

## Module Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`eq:spectrum`, `eq:energy`) | `PaperLib/Combinatorics/SimpleGraph/IntegralCirculantSpectrum.lean` | `SimpleGraph.charpoly_adjMatrix_icgGraph_real`, `SimpleGraph.energy_icgGraph_eq_sum_divisors`, `SimpleGraph.IsUniqueIcgEnergyMaximizer` |
| Definitions (`\mathcal{D}^*`, $S_b$, $\alpha_a$, $A_{a,c}$, $B_{b,f}$, `eq:Emax`) | [`Defs.lean`](Papers/arxiv_2604_09491/Defs.lean) | `dStar`, `altGeomSum`, `alphaFactor`, `pRamFactor`, `qRamFactor`, `closedFormEnergy`, `intendedDomain_witness_three_five` |
| Section 2 (`eq:ram-prime-power`, `eq:lambda-factor`, Theorem 1.1) | [`KroneckerFactorisation.lean`](Papers/arxiv_2604_09491/KroneckerFactorisation.lean) | `intRamanujanSum_prime_pow_eval`, `icgGraphEigenvalue_p2q3_eq_sum`, `pRamFactor_eval`, `qRamFactor_eval`, `kronecker_factorisation` |
| Section 3 (Theorem 1.2, Table 3) | [`ClosedFormEnergy.lean`](Papers/arxiv_2604_09491/ClosedFormEnergy.lean) | `energy_dStar_b_le_two_contribution`, `energy_dStar_b_eq_three_contribution`, `energy_icgGraph_dStar`, `table3_sample_energies` |
| Conjecture 1.3 (bivariate polynomial certificates) | [`UniversalityPoly.lean`](Papers/arxiv_2604_09491/UniversalityPoly.lean), [`UniversalityCert1.lean`](Papers/arxiv_2604_09491/UniversalityCert1.lean), [`UniversalityCert2.lean`](Papers/arxiv_2604_09491/UniversalityCert2.lean) | `UVPoly`, `UVNat`, `CellSums`, `coneP2`, `coneQ3`, `checkTreeAcc_sound`, `checkTreeAcc_cone1`, `checkTreeAcc_cone2` |
| Conjecture 1.3 & sharpness witness | [`Universality.lean`](Papers/arxiv_2604_09491/Universality.lean) | `icgIntEnergy_lt_dStar_of_odd_primes`, `universality`, `not_isUniqueIcgEnergyMaximizer_three_two` |
| Section 4 (Proposition 1.4, Table 2, formalization note witnesses) | [`Computation.lean`](Papers/arxiv_2604_09491/Computation.lean) | `oddPrimePairs10e8`, `oddPrimeOrders10e8`, `unorderedOddPrimePairs10e8`, `proposition_computation`, `erratum_count_discrepancy` |
| Top-level paper export | [`../arxiv-2604.09491.lean`](Papers/arxiv_2604_09491/) | Re-exports all paper modules under `Papers.arxiv_2604_09491` |
