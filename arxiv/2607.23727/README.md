# Can PCE Solve the Factorisation Problem via Optimisation? (`arXiv:2607.23727`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, bit-length bounds, classical
binary-multiplication clause formulation, Basic Pauli Correlation Encoding (PCE) formulation, and
Difference of Two Squares (DoTS) PCE formulation in Alonso, Samprón, Veiga, and Gómez,
*Can PCE solve the factorisation problem via optimisation?* (`arXiv:2607.23727`).

All mathematical statements and proofs are verified unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2607_23727`. Empirical quantum-circuit simulations, hardware resource
plots, and classical optimizer benchmarks (Sections 3, 4.1.1, 4.2.1, and 5) are outside formal
proof scope.

## Source & Attribution

- **Title**: *Can PCE solve the factorisation problem via optimisation?*
- **Author(s)**: Fernando Alonso, Colomán Samprón, Jacobo Veiga, Andrés Gómez
- **Copyright**: Copyright © 2026 Fernando Alonso, Colomán Samprón, Jacobo Veiga, Andrés Gómez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23727 (`arXiv:2607.23727v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Main Results

All modules are re-exported by `Papers/arxiv_2607_23727.lean`:

| Module | Source sections | Main definitions and theorems |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_23727/Defs.lean` | §1 (`main.tex:154-168`), §2.1, §4.1, §4.2 | `fundamental_theorem_of_arithmetic`, `prime_factorization_unique`, `isSemiprime_iff_exists_prime_mul`, `bitLength`, `natToBitString`, `bitStringToNat`, `binaryHammingDist`, `eqIndicator`, Basic and DoTS encodings and loss functions (`basicLoss`, `dotsLossAB`, `dotsLossPQ`, `dotsLoss`) |
| `Papers/arxiv_2607_23727/ClassicalClauses.lean` | §2.1 (`main.tex:213-266`), §3 (`main.tex:375`) | `factor_bitLength_bounds` (`eq:bits_estimation`), `factor_bitLength_q_sharp`, `literalClauseLoss_spurious_zero_self_carry`, `literalClauseLoss_spurious_zero_truncated_columns`, `weighted_sum_mulClause`, `exists_binary_carries_clauseLoss_eq_zero_iff`, `real_factorisation_infinite`, `nat_factorisation_finite`, `semiprime_unique_ordered_nontrivial_factorisation` |
| `Papers/arxiv_2607_23727/BasicApproach.lean` | §4.1 (`main.tex:410-484`), §6 (`main.tex:819-823`) | `basicNumVars_eq` (`m = ⌈3 l_N / 2⌉ - 2`), `basicNumVars_lt_dotsNumVars`, `balanced_vars_le_and_lt_basic`, `basicLoss_eq_zero_iff`, `basicLoss_trivial_N_one`, `basicLoss_ge_lam_of_trivial`, `exists_basic_global_minimizer_of_odd_semiprime`, `basic_global_minimizer_recovers_primes`, `basic_global_minimizers_card_le_two`, `basic_global_minimizer_unique_of_ge`, `basic_nonvacuity_witness_15` |
| `Papers/arxiv_2607_23727/DoTSApproach.lean` | §4.2 (`main.tex:541-671`), §6 (`main.tex:823-837`) | `sq_modEq_sq_iff`, `dotsFactorP_eq_of_modEq`, `dotsFactorQ_eq_of_modEq_neg`, `literal_nat_quotient_counterexample`, `exists_int_quotient_remainder_gcd`, `dotsFactor_nontrivial_of_sq_modEq`, `dots_recovers_semiprime_factors`, `dots_mod_reduction`, `dotsLoss_eq_zero_iff_of_semiprime`, `exists_dots_global_minimizer_of_odd_semiprime`, `no_nontrivial_dots_of_two_mul_odd_prime`, `dots_periodic_congruence`, `dotsLoss_eq_zero_periodic_iff`, `card_dots_solutions_distinct_odd_primes` (`2 (p - 1)(q - 1)`), `dots_nonvacuity_witness_15` |

## Upstream Declarations Reused

- **Mathlib**: `Nat.IsSemiprime` (`Mathlib.NumberTheory.AlmostPrime`), `hammingDist`
  (`Mathlib.InformationTheory.Hamming`), `Nat.log`, `Nat.size`, `Int.ModEq`, `Int.gcd`,
  `ZMod.chineseRemainder`, `ZMod.finEquiv`, `Nat.prod_factorization_pow_eq_self`, and
  `Nat.factorization_prod_pow_eq_self`.
- **Cslib**: `Cslib.BitString` (`Cslib.Foundations.Data.BitString`).
- **CslibFrontier**: `Cslib.BitString.equivFin`, `Cslib.BitString.fstBits`,
  `Cslib.BitString.sndBits`, `Cslib.BitString.val_equivFin_eq_sum`,
  `Cslib.BitString.val_equivFin_cons`, `Cslib.BitString.testBit_equivFin`
  (`CslibFrontier.Foundations.Data.BitString.Basic` / `Binary`), `Nat.size_eq_log_two_add_one`
  (`CslibFrontier.Foundations.Data.Nat.BinarySize`), `Nat.ceil_div_eq_ceilDiv` and
  `Nat.le_ceilDiv_mul` (`CslibFrontier.Foundations.Data.Nat.CeilDiv`),
  `Cslib.Crypto.IsNontrivialFactor` and `Cslib.Crypto.eq_prime_of_isNontrivialFactor_mul`
  (`CslibFrontier.Crypto.Computational.Factoring.PollardRho`),
  `Cslib.Crypto.mul_eq_mul_primes_cases` (`CslibFrontier.Crypto.Computational.Factoring`), and
  `ZMod.val_finEquiv` (`CslibFrontier.Foundations.Data.ZMod.Basic`).

## Formalization Notes

1. **Carry-index bounds in the classical column-wise clauses (§2.1, `main.tex:253, 257, 262`,
   `arXiv:2607.23727`)**: The displayed clause formula writes the incoming carry sum as
   `∑_{j=0}^{i} z_{j,i}` (which includes the self-carry `z_{i,i}`) and sums squared clauses over
   columns `i ∈ {0, ..., l_N}` while allowing outgoing carries `z_{i, i+j}` up to
   `j = l_p + l_q - 1`. Under this literal index range, zero loss can occur when `p · q ≠ N`:
   - `Papers.arxiv_2607_23727.literalClauseLoss_spurious_zero_self_carry` exhibits a binary carry
     table for `N = 15`, `p = 3`, `q = 3` (`3 · 3 = 9 ≠ 15`) with `literalClauseLoss = 0`.
   - `Papers.arxiv_2607_23727.literalClauseLoss_spurious_zero_truncated_columns` shows that even
     with identically zero carries (`z ≡ 0`), `N = 21`, `p = 17`, `q = 5` (`17 · 5 = 85 ≠ 21`)
     satisfies `literalClauseLoss = 0` because the product bit at column `6 > l_N = 5` is omitted.
   Restricting incoming carries to strictly lower columns (`j < i`) and summing clauses over all
   `M ≥ max(l_N, l_p + l_q)` columns with bounded outgoing carries `i < k < M` restores exact
   telescoping (`weighted_sum_mulClause`) and exact soundness and completeness
   (`exists_binary_carries_clauseLoss_eq_zero_iff`).

2. **Quotient domain in the DoTS remainder decomposition (§4.2, `main.tex:589-598`,
   `arXiv:2607.23727`)**: The text writes `(a - b) = γ N + r` with `γ ∈ ℕ` and `1 ≤ r < N`. When
   `0 ≤ a < b < N`, `a - b` is negative so `γ` must lie in `ℤ` rather than `ℕ`:
   `Papers.arxiv_2607_23727.literal_nat_quotient_counterexample` verifies that `(a, b) = (1, 4)`
   is a valid non-trivial DoTS solution for `N = 15` with no `γ ∈ ℕ` and `1 ≤ r < 15` satisfying
   `1 - 4 = 15 γ + r`. Replacing `γ ∈ ℕ` by `γ ∈ ℤ` recovers the Euclidean decomposition and GCD
   invariance (`exists_int_quotient_remainder_gcd`). Furthermore, whenever both `a^2 ≡ b^2 (mod N)`
   and `a ≢ ±b (mod N)` hold, `dotsFactor_nontrivial_of_sq_modEq` shows `1 < gcd(a - b, N) < N`
   holds automatically, so the trivial branch `gcd(r, N) = 1` (`main.tex:598`) cannot arise for
   non-trivial solutions of the square congruence.

3. **Odd-semiprime domain for DoTS global minimizer existence (§4.1 `main.tex:425`, §4.2
   `main.tex:556-670`)**: Following §4.1 (`main.tex:425`), semiprimes of interest have odd prime
   factors `p, q > 2`. For every odd semiprime `N = p · q`, both the Basic and DoTS cost functions
   attain global minimum `0` on their respective bit-string domains
   (`exists_basic_global_minimizer_of_odd_semiprime`,
   `exists_dots_global_minimizer_of_odd_semiprime`). In the boundary case `N = 2 p` with `p` an odd
   prime, `no_nontrivial_dots_of_two_mul_odd_prime` shows no non-trivial solution of
   `a^2 ≡ b^2 (mod 2 p)` exists and `dotsLoss` is strictly positive everywhere.
