# Effective Estimates for Exponential Sums with Multiplicative Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Effective estimates for exponential sums with multiplicative coefficients*
- **Author(s)**: Nicolas Robles
- **Source**: https://arxiv.org/abs/2609.11070v1 (`arXiv:2609.11070v1`, CC BY 4.0: https://creativecommons.org/licenses/by/4.0/)
- **Adaptation Notice**: AI-generated Lean 4 formalization companion note; provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode) and with no endorsement by the original authors implied.

## Source & Attribution

- **Title**: *Effective estimates for exponential sums with multiplicative coefficients*
- **Author(s)**: Nicolas Robles
- **Copyright**: Copyright © 2026 Nicolas Robles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11070v1 (`arXiv:2609.11070v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This directory formalizes in Lean 4 the complete results of Nicolas Robles, *"Effective estimates for exponential sums with multiplicative coefficients"* (`arXiv:2609.11070`).

For $A \ge 1$, the Montgomery–Vaughan multiplicative class $\mathcal{F}_A$ (`IsMontgomeryVaughanClass A f`) consists of multiplicative arithmetic functions $f : \mathbb{N} \to \mathbb{C}$ satisfying $|f(p)| \le A$ for every prime $p$ and $\sum_{1 \le n \le x} |f(n)|^2 \le A^2 x$ for every real $x \ge 1$. Their exponential sums are

$$S_f(N, \alpha) = \sum_{1 \le n \le N} f(n)\, e(n\alpha), \qquad e(t) = e^{2\pi i t}.$$

The formalization establishes:

1. **Main displacement-sensitive bound (Theorem 1.1)**: Uniformly for $f \in \mathcal{F}_A$, $N \ge 3$, $L = \log N$, $Q_0 = N / L^3$, coprime $a \in \mathbb{Z}$ and $1 \le r \le Q_0$, and $|\beta| \le 1 / (r Q_0)$ with $B = \max(1, N |\beta|)$,
   $$|S_f(N, a/r + \beta)| \ll_A \frac{N}{\log N} + \frac{N}{\sqrt{\varphi(r) B}}.$$
2. **Minor-arc $R$-form corollary (Corollary 1.1)**: Uniformly for $\gcd(a_0, q) = 1$, $|\alpha - a_0 / q| \le q^{-2}$, and $3 \le R \le q \le N / R$ (and extended to $2 \le R$),
   $$|S_f(N, \alpha)| \ll_A \frac{N}{\log N} + \frac{N}{\sqrt{R}} \sqrt{\log\log(3 R)}.$$
3. **Simultaneous exceptional set (Corollary 7.2)**: The simultaneous superlevel set $\mathcal{E}_A(N, \lambda) = \{\alpha \in \mathbb{R}/\mathbb{Z} : \exists f \in \mathcal{F}_A,\; |S_f(N, \alpha)| > \lambda N\}$ is open and satisfies $\mathrm{meas}\,\mathcal{E}_A(N, \lambda) \le K_A / (N \lambda^4)$ for $c_A / \log N \le \lambda \le 1$, yielding $\mathrm{meas}\,\mathcal{E}_A(N, c_A / \log N) \ll_A (\log N)^4 / N$.
4. **Sharpness, comparisons, and obstructions (Remark 1.1, Section 8, Section 9)**: Unboundedness of $\mathcal{F}_2$ via $\sigma(n)/n$; primorial separation between Theorem 1.1 and denominator-only / displacement-only bounds; stationary-phase asymptotic $|S_{f_N}(N, (\log N)/N)| \sim N / \sqrt{2 \log N}$ ruling out any $B^{-1/2 - \varepsilon}$ improvement; the reduced-residue Parseval obstruction to strengthening $\varphi(r)^{-1/2}$; and sub-Brun–Titchmarsh prime-block savings.

## Module Structure & Source Correspondence

| Module | Source Sections & Labels | Principal Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1 (class definition, exponential sum), §2 (Lemma 2.1, Lemma 2.2, Proposition 2.2) | `IsMultiplicativeOnPos`, `IsMontgomeryVaughanClass`, `divisorRatioWeight`, `tendsto_norm_divisorRatioWeight_factorial_atTop`, `multExpSum`, `multExpSumCircle`, `IsMontgomeryVaughanClass.sum_norm_le`, `IsMontgomeryVaughanClass.tsum_norm_sq_div_rpow_le`, `sum_prime_log_div_le`, `exists_div_totient_le_log_log`, `exists_rat_approx_le`, `exists_brun_titchmarsh_interval_le` |
| `DaboussiDelange.lean` | §1 (Daboussi–Delange prime-reciprocal lower bound) | `daboussi_delange_prime_reciprocal_liminf_ge` |
| `LogarithmicIdentity.lean` | §3 (Lemma 3.1, logarithmic identity, dyadic cutoff) | `exists_log_mul_multExpSum_sub_prime_sum_le`, `leastDyadicGe` |
| `MaximalFourier.lean` | §2 (Proposition 2.3), §4 (Lemma 4.1, Lemma 4.2, Lemma 4.3, Lemma 4.4), §8 (Remark 8.1) | `exists_carleson_hunt_finite_prefix_le`, `reducedResidues`, `coeffEnergy`, `prefixMaximal`, `exists_short_residue_mean_sq_le`, `exists_maximal_sampling_all_residues_le`, `exists_maximal_sampling_reduced_residues_le`, `exists_covering_integral_le`, `sup_norm_sq_le_of_hasDerivAt`, `sSup_image_norm_sq_le_of_hasDerivAt`, `short_residue_mean_sq_witness_eq`, `not_exists_const_short_residue_mean_sq_le` |
| `MontgomeryVaughanSieve.lean`, `MontgomeryVaughanFejer.lean`, `MontgomeryVaughanPartition.lean`, `MontgomeryVaughanDyadic.lean`, `MontgomeryVaughanInput.lean` | §2 (Proposition 2.1) | `exists_dyadic_prime_div_le`, `exists_montgomery_vaughan_rational_bound`, `exists_montgomery_vaughan_minor_arc_bound` |
| `SmallPrimes.lean` | §3 (Lemma 3.2, Lemma 3.3, uniform parameter bounds) | `exists_coarse_near_rational_le`, `exists_small_primes_sum_general_le`, `exists_small_primes_dyadic_cutoff_le` |
| `PrimeBlockSieve.lean` | §6 (Proposition 6.1, Proposition 6.2), §7 (prime-block estimates), §9 (Conclusion) | `primeBlock`, `dyadicPrimeBlockSum`, `exists_effective_maximal_prime_le`, `exists_effective_maximal_prime_short_le`, `exists_arbitrary_prefix_block_le`, `exists_arbitrary_prefix_short_block_le`, `exists_dyadic_prime_block_le`, `exists_dyadic_prime_short_block_le`, `exists_sub_bt_primeBlockMaximalSum_le`, `exists_sub_bt_dyadicPrimeBlockSum_le` |
| `ComparisonFamily.lean` | §1 (Remark 1.1), §7 (Lemma 7.1) | `primorialModulus`, `eventually_primorial_main_approx`, `eventually_unique_primorial_main_approx`, `tendsto_bachman_displacement_ratio_atTop`, `eventually_primorial_R_approx_and_robles_le`, `exists_bachman_and_mv_R_rhs_ge`, `finite_pos_totient_le`, `exists_inverse_totient_card_le` |
| `Sharpness.lean` | §8 (Proposition 8.1) | `sharpnessPhase`, `sharpnessCoeff`, `isMontgomeryVaughanClass_one_sharpnessCoeff`, `sharpness_approx_hypotheses`, `exists_sharpness_expSum_sub_asymptotic_le`, `tendsto_norm_sharpness_expSum_div_atTop`, `not_exists_stronger_displacement_exponent`, `not_exists_stronger_displacement_exponent_sqrt` |
| `MainResults.lean` | §1 (Theorem 1.1, Corollary 1.1), §7 (Proofs, Simultaneous exceptional set, Corollary 7.2) | `exists_main_displacement_bound`, `exists_main_displacement_bound_of_approx`, `exists_main_R_bound`, `exists_main_R_bound_of_two_le`, `exceptionalSet`, `isOpen_exceptionalSet`, `measurableSet_exceptionalSet`, `exists_simultaneous_exceptional_measure_le`, `exists_simultaneous_exceptional_set_log_pow_four`, `haarAddCircle_fixed_exceptional_le` |
