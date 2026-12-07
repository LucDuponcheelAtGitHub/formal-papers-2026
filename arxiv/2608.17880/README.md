# A Kernel-Checked Exclusion Certificate for Erdős Problem 647

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Theorem 1.1** and the smooth-factorization witness-chain and modular-sieve framework from Ibrahim Mian and Shayaan Siddique, *A Kernel-Checked Exclusion Certificate for Erdős Problem 647* (`arXiv:2608.17880v1`).

## Formalization Notes

1. **Threshold-sharpness inequality on small `n`** (`main.tex`, Section 1, lines 59–61, `arXiv:2608.17880v1`):
   - **Source statement**: The introduction states that the threshold `n + 2` is best possible because
     $$\max(\tau(n - 1) + n - 1,\ \tau(n - 2) + n - 2) \ge n + 2$$
     "for every $n$".
   - **Counterexample**: Even restricting to `n ≥ 3` (so both `n - 1` and `n - 2` are positive integers), the inequality fails at `n = 6` (as well as `n = 3, 4`): at `n = 6`, `5 + τ(5) = 5 + 2 = 7` and `4 + τ(4) = 4 + 3 = 7`, so `max (7, 7) = 7 < 8 = 6 + 2` (and in fact `max_{m < 6} (m + τ(m)) = 7 < 8`, which is also why `6` satisfies the inequality `≤ n + 2` strictly and does not appear in OEIS A087280).
   - **Formalization**: Proved in `Papers/arxiv-2608.17880/Defs.lean` under standard Lean axioms via `Papers.arxiv_2608_17880.threshold_sharpness_false_at_6`, `Papers.arxiv_2608_17880.threshold_sharpness_counterexample`, and the exact biconditional `Papers.arxiv_2608_17880.threshold_sharpness_iff` showing the inequality holds if and only if `n = 5 ∨ 7 ≤ n` (proved in `Papers.arxiv_2608_17880.threshold_sharpness`).
   - **Impact**: Minor introductory remark only; Theorem 1.1 and all exclusion certificates for `24 < n ≤ 10^9` are completely unaffected.

## Source & Attribution

- **Title**: *A Kernel-Checked Exclusion Certificate for Erdős Problem 647*
- **Author(s)**: Ibrahim Mian, Shayaan Siddique
- **Copyright**: Copyright © 2026 Ibrahim Mian, Shayaan Siddique (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17880 (`arXiv:2608.17880v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Erdős–Selfridge Problem 647 asks whether any integer $n > 24$ satisfies
$$\max_{m < n} (m + \tau(m)) \le n + 2,$$
where $\tau(m) = \sigma_0(m)$ is the number of positive divisors of $m$.

All formalized results in this development are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero custom axioms:

1. **Problem 647 Predicates & Boundary Results** (`Defs.lean`):
   - Equivalence of `IsErdos647Solution n` (`∀ m < n, m + σ 0 m ≤ n + 2`), the positive-index form (`∀ m, 0 < m → m < n → m + σ 0 m ≤ n + 2`), the `Fin n` supremum predicate `erdos647FinSup n ≤ n + 2` (matching `formal-conjectures`), the `Finset.range n` supremum predicate `erdos647RangeSup n ≤ n + 2`, the divisor-cardinality inequality `∀ m < n, m + #m.divisors ≤ n + 2`, and the existence of a kill witness `∃ m, IsKillWitness m n`.
   - Verification that `n = 24` satisfies the inequality (`erdos647RangeSup 24 = 26`), that the equality solutions `erdos647RangeSup n = n + 2` for `n ≤ 24` are `{5, 8, 10, 12, 24}` (OEIS A087280, `main.tex:66-67`), that the inequality solutions in `[2, 24]` are `{2, 3, 4, 5, 6, 8, 10, 12, 24}` (`main.tex:327-328`, with `erdos647RangeSup 6 = 7 < 8`), and that the threshold-sharpness inequality `max ((n - 1) + σ 0 (n - 1)) ((n - 2) + σ 0 (n - 2)) ≥ n + 2` holds if and only if `n = 5 ∨ 7 ≤ n` (see `## Formalization Notes` for the minor introductory slip at `n = 6` and `n = 3, 4`).
2. **Smooth-Factorization Certificate Soundness** (`Soundness.lean`):
   - Trial-division primality below `1024` (`isPrimeBelow1024_sound` via `Nat.minFac_sq_le_self`), multiplicativity of `σ 0` across pairwise-coprime prime powers (`sigma_zero_smoothProd`), divisibility monotonicity (`sigma_zero_mono_of_dvd`), cofactor coprimality from maximality (`coprime_cofactor_of_factorsValid`), cofactor doubling (`certifiedBound_le_sigma_zero`), gapless interval covering (`chainOk_sound`), and full verification of the paper's cautionary gap-minimum witness `m = 69030650` (`σ 0 69030650 = 48`, `smoothBound = 24`, `certifiedBound = 48`, zero advance at cover `69030671` without doubling vs. advance to `69030695` with doubling).
3. **Structural Modular Sieve & CRT Reduction** (`ModularSieve.lean`):
   - Dutta's divisibility `2520 ∣ n` for all solutions `n > 1770` (and extended to all `n > 24` in `MainTheorem.lean`) and the prime-shift congruence filters modulo `11, 13, 17, 19, 23` for `n > 233320`, reducing all potential solutions in `(233375, 10^9]` via Chinese Remainder Theorem lifting modulo `2677114440` to `1,378` explicit integer candidates.
4. **Kernel-Checked Certificates & Main Theorem** (`SmallChainCertificate1..4.lean`, `CandidateCertificate1..2.lean`, `MainTheorem.lean`):
   - Whereas the source repository's `(24, 10^9]` release artifact ships a `6,685,922`-witness greedy chain (~260 MB of Lean source), this formalization kernel-checks the exact greedy witness chain on `(24, 233375]` — reproducing the exact `495`-witness chain covering `(24, 10^4]` and `2,829`-witness chain covering `(24, 10^5]` — and closes `(233375, 10^9]` by combining the structural modular sieve with kernel-checked smooth-factorization kill witnesses for all `1,378` surviving CRT candidates. This proves Theorem 1.1 (`no_erdos647_solution_in_Ioc_24_10_pow_9`, `no_erdos647_fin_sup_in_Ioc_24_10_pow_9`, and the `10^5`, `10^7`, `10^8` rungs) together with the full classifications on `[2, 10^9]` (`{2, 3, 4, 5, 6, 8, 10, 12, 24}`) and OEIS A087280 on `[0, 10^9]` (`{5, 8, 10, 12, 24}`).

*Note on non-mathematical engineering claims*: Section 5 of `main.tex` also describes external build-pipeline and reproducibility experiments (dual Python cross-check scripts, standalone `lean4checker` replay, and gcc/clang from-source toolchain builds producing matching `.olean` SHA-256 digests); those are external software-engineering verification measurements rather than mathematical theorems formalized in Lean.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2608_17880.Defs` | Problem 647 predicates, supremum equivalences, `Witness`, `CandidateWitness`, `isPrimeBelow1024`, `certifiedBound`, `chainOk`, small classifications, and threshold-sharpness `iff` / counterexample |
| `Papers.arxiv_2608_17880.Soundness` | Soundness proofs for primality below `1024`, `certifiedBound`, `sigma_zero_mono_of_dvd`, and `chainOk`, plus `m = 69030650` (`σ 0 = 48`, stall vs. doubling advance) |
| `Papers.arxiv_2608_17880.ModularSieve` | Divisibility `2520 ∣ n`, prime-shift congruence filters mod `11, 13, 17, 19, 23`, and CRT uniqueness |
| `Papers.arxiv_2608_17880.SmallChainCertificate1` | Kernel-checked greedy witness chain covering `(24, 10^4]` (`495` witnesses) to `40021` (`1,401` witnesses) |
| `Papers.arxiv_2608_17880.SmallChainCertificate2` | Kernel-checked greedy witness chain covering `(40021, 100053]` (`1,428` witnesses; `2,829` total to `10^5`) |
| `Papers.arxiv_2608_17880.SmallChainCertificate3` | Kernel-checked greedy witness chain covering `(100053, 160021]` |
| `Papers.arxiv_2608_17880.SmallChainCertificate4` | Kernel-checked greedy witness chain covering `(160021, 233375]` |
| `Papers.arxiv_2608_17880.CandidateCertificate1` | Kill witnesses for the first `689` CRT candidates in `(233375, 10^9]` |
| `Papers.arxiv_2608_17880.CandidateCertificate2` | Kill witnesses for the remaining `689` CRT candidates and CRT completeness check |
| `Papers.arxiv_2608_17880.MainTheorem` | Headline Theorem 1.1 (`24 < n ≤ 10^9`) across all formulations, rungs `10^5`/`10^7`/`10^8`, full `[2, 10^9]` and OEIS A087280 classifications, and `2520 ∣ n` for `n > 24` |
