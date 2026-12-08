# Formalization of *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof*

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof*
- **Author(s)**: Nat Sothanaphan
- **Copyright**: Copyright © 2026 Nat Sothanaphan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07421 (`arXiv:2601.07421v5`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (Sections 1–5 and both appendices) are formalized without `sorry` inside `namespace Papers.arxiv_2601_07421` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. The two illustrative smoothed moving-average figures (`plot_1.png`, `plot_2.png`) and the informal heuristic argument following Proposition 1 (`c > √(log 2)` in the second appendix) do not formulate additional formal claims and are not formalized.

The formalization reuses shared carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- Base-`p` carry counts and Kummer's theorem (`PaperLib.Data.Nat.RadixCarry`: `Nat.radixCarry`, `Nat.factorization_choose_add_eq_radixCarry`, `Nat.radixFieldEquiv`)
- Binary popcount and Legendre identities (`PaperLib.Data.Nat.Popcount`: `Nat.popcount`, `Nat.factorization_factorial_two_add_popcount`, `Nat.popcount_le_log_succ`)
- Multiplicative binomial Chernoff tail bounds (`PaperLib.Probability.Concentration.MultiplicativeChernoff`)
- Asymptotic density on `ℕ` (`PaperLib.Probability.Exchangeability.AsymptoticDensity`: `ProbabilityTheory.HasAsymptoticDensity`)
- Binary KL divergence (`PaperLib.Statistics.Sequential.InformationBound`: `InformationTheory.binaryKLDiv`)
- Uniform and binomial probability distributions (`TauCeti.Probability.Distributions.Binomial.Basic`, `TauCeti.Probability.Distributions.Uniform.Finite`) and prime counting (`Mathlib.NumberTheory.PrimeCounting`)

## Module Map

- [ValuationReduction.lean](Papers/arxiv_2601_07421/ValuationReduction.lean): reduction from factorial divisibility to prime-by-prime `p`-adic valuation bounds, Kummer carry representation, interval valuation upper bound, and the large-prime range `p > 2 * k`.
- [CarryChain.lean](Papers/arxiv_2601_07421/CarryChain.lean): two-state doubling carry Markov chain, tilted matrix Perron–Frobenius eigenpair, MGF bounds, binary KL rate function `rateI`, and uniform/fixed-prime tail bounds.
- [CarryCounting.lean](Papers/arxiv_2601_07421/CarryCounting.lean): parameter setup (`eta`, `digitDepth`, `largeDigitProb`, `spikeRadius`, `spikeSlack`), forced-carry lower bound, residue-class counting, exact binomial law for low-order large digits, and bad-carry/bad-spike cardinality bounds.
- [PopcountSharpness.lean](Papers/arxiv_2601_07421/PopcountSharpness.lean): `2`-adic central binomial popcount identity, density-`1` upper bound `s₂(m) ≤ (1 / 2 + ε) log₂ m`, and optimality of `1 / (2 * log 2)`.
- [WindowTheorem.lean](Papers/arxiv_2601_07421/WindowTheorem.lean): analytic threshold inequality, bad-set size bound `< M + 1`, existence of good integers `m ∈ [M, 2 * M]`, and the main logarithmic gap window theorem.
- [EffectiveBounds.lean](Papers/arxiv_2601_07421/EffectiveBounds.lean): effective asymptotic density-`1` valuation gap with wider prime range, general valuation gap theorem, and Pomerance-threshold divisibility corollaries.

## Source Correspondence

| Source label (`main.tex`) | Lean declaration (`Papers.arxiv_2601_07421.*`) | Module |
|:--- |:--- |:--- |
|  | `factorial_dvd_iff_choose_dvd` | `ValuationReduction.lean` |
|  | `choose_factorization_add_factorial` | `ValuationReduction.lean` |
|  | `choose_factorization_le_kappa_iff` | `ValuationReduction.lean` |
|  | `kappa_eq_radixCarry` | `ValuationReduction.lean` |
|  | `intervalProdVal_le_factorial_add_maxIntervalVal` | `ValuationReduction.lean` |
|  | `large_prime_kappa_ge` | `ValuationReduction.lean` |
|  | `largeDigitCountL_le_kappa`, `largeDigitCount_le_kappa` | `CarryCounting.lean` |
| , , `Bad(M)` | `badCarrySet`, `badSpikeSet`, `badSpikeSetStd`, `badSet` | `CarryCounting.lean` |
|  | `card_Icc_mod_mem_le` | `CarryCounting.lean` |
|  | `density_Icc_mod_mem_le` | `CarryCounting.lean` |
|  | `prob_le_half_mean_le_exp_of_hasLaw_binomial`, `hasLaw_largeDigitCountL`, `card_filter_largeDigitCountL_le` | `CarryCounting.lean` |
|  | `badCarrySet_card_le` | `CarryCounting.lean` |
|  | `badSpikeSet_card_le`, `badSpikeSet_card_le_rpow` | `CarryCounting.lean` |
|  | `threshold_ineq` | `WindowTheorem.lean` |
|  | `badSet_card_lt` | `WindowTheorem.lean` |
|  | `exists_good_m`, `exists_good_m_factorial_dvd` | `WindowTheorem.lean` |
|  | `logarithmic_gap_window` | `WindowTheorem.lean` |
|  (1)–(4) | `mgf_carrySum_eq_matrix_pow`, `mgf_carrySum_le`, `carryChainConst_bddAbove`, `prob_carrySum_le_of_neg`, `prob_carrySum_le_uniform`, `prob_carrySum_le_fixed_prime` | `CarryChain.lean` |
|  | `general_gap_wider_primes` | `EffectiveBounds.lean` |
|  | `general_gap` | `EffectiveBounds.lean` |
|  | `hasAsymptoticDensity_choose_dvd_central_binom` | `EffectiveBounds.lean` |
|  | `hasAsymptoticDensity_prod_Icc_dvd_central_binom` | `EffectiveBounds.lean` |
|  | `hasAsymptoticDensity_not_prod_Icc_dvd_central_binom` | `PopcountSharpness.lean` |

## Related formalizations

- **Companion Lean formalization (Nat Sothanaphan)** ([https://github.com/plby/lean-proofs](https://github.com/plby/lean-proofs)) — Original Lean formalization referenced in arXiv:2601.07421; this Lean 4 package is an independent AI-generated formalization from the paper.
