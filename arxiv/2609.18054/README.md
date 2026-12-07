# Surjectivity of the Enots–Wolley Sequence (`arXiv:2609.18054`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the Enots–Wolley sequence (OEIS A336957) and the proof that it forms a
permutation of $\{1, 2\} \cup \{m \ge 1 : \omega(m) \ge 2\}$.

## Source & Attribution

- **Title**: *Surjectivity of the Enots Wolley Sequence*
- **Author(s)**: Nathan Myles Nichols
- **Copyright**: Copyright © 2026 Nathan Myles Nichols (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18054 (`arXiv:2609.18054v5`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: No explicit `vN` version suffix is recorded in the arXiv metadata for `arXiv:2609.18054`; the source manuscript is dated September 12, 2026 with publication date `2026-11-02`.)*

## Scope

All definitions, lemmas, propositions, corollaries, and theorems across Sections 1–9 of
`arXiv:2609.18054` are formalized inside namespace `Papers.arxiv_2609_18054` **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero
`sorry`s.

- **Main Theorem** ([`Surjectivity.lean`](Papers/arxiv_2609_18054/Surjectivity.lean)):
  `ewSeq_bijOn_eligibleSet : Set.BijOn ewSeq (Set.Ici 1) ({1, 2} ∪ eligibleSet)` proves that
  `ewSeq` maps $\{n \ge 1\}$ bijectively onto $\{1, 2\} \cup \{m \ge 1 : \omega(m) \ge 2\}$.

## Section-to-Module Mapping

| Source Section / Files | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1 `00-introduction.tex` (`thm:main`) | `Surjectivity.lean` | `ewSeq_bijOn_eligibleSet` |
| §2.1 `01-setup.tex` (`lem:continuation`, `lem:smaller-historical`) & §2.2 `02-basic-dynamics.tex` (`lem:debut-pair`, `lem:unseen-ceiling`) | `Setup.lean` | `ewSeq`, `ewSeq_isEWSeq`, `ewSeq_isLexEarliest`, `exists_infinite_continuation_iff`, `eventually_not_isLocallyAdmissible_of_not_mem_range`, `exists_prime_eq_mul_of_debutsAt`, `prefixMax_lt_leastUnseenPrime_sq`, `tendsto_leastUnseenPrime`, `exists_debutsAt_of_prime` |
| §2.3 `02-basic-dynamics.tex` (`lem:polynomial-modulus`) & §8 analytic helpers `06-weighted-counts.tex` (`lem:weighted-primes`, `lem:constant-margin`) | `AnalyticEstimates.lean` | `rho`, `coprimeCount`, `abs_coprimeCount_sub_mul_rho_le`, `exists_two_pow_omega_le_rpow`, `exists_const_div_log_log_le_rho`, `primeCountOpen`, `exists_primeCountOpen_interval_bound`, `weightedPrimeIntervalSum`, `tendsto_weightedPrimeIntervalSum`, `targetRecipMass`, `sum_inv_fullTargetParts_le`, `alphaConst`, `betaConst`, `betaConst_lt_alphaConst` |
| §2.4 `02-basic-dynamics.tex` (`def:saturation`–`def:eventual-cover`) | `TargetDynamics.lean` | `IsSupportLocallyAdmissible`, `exactQueue`, `rad`, `IsSaturated`, `IsNegSatCutoff`, `exists_negSatCutoff_of_not_isSaturated`, `IsTFree`, `IsTFull`, `IsTProper`, `IsTCovered`, `StartsTCoveredEpisode`, `fullCount`, `properCount`, `IsProperRecord`, `isTFull_of_startsTCoveredEpisode_gt`, `properCount_sub_le_fullCount_sub`, `episode_starts_infinite_of_infinite_covered_and_free`, `IsEventualPrimeCover` |
| §3 `proof-outline.tex` (saturation equivalence) | `Surjectivity.lean` | `isSaturated_of_two_le_card` |
| §4 `quantitative-recurrence.tex` & §5 `03-full-entry-and-records.tex` | `Recurrence.lean` | `infinite_dvd_ewSeq_of_prime`, `rescalingUp`, `rescalingDown`, `rescalingUp_bounds`, `rescalingDown_bounds`, `maxPrimeMult`, `leastUnseenPrime_le_mul_log`, `prefixMax_le_sq_mul_log_sq`, `exists_proper_lt_of_isTFull`, `ewSeq_lt_mul_properMax`, `exists_properRecord_gt`, `exists_record_history_bounds`, `exists_source_population_lower_bound` |
| §6 `04-arithmetic-exceptions.tex` (first part: `lem:large-target-parts`, `lem:repeated-large-primes`, `lem:moment-transfer`) | `Exceptions.lean` | `cutoffL`, `cutoffY`, `cutoffK`, `kappa`, `targetPart`, `IsGoodSource`, `goodSourceIndices`, `goodCount`, `exists_card_isTFull_cutoffK_lt_le`, `exists_card_sq_prime_dvd_le`, `fourth_moment_transfer` |
| §6 `04-arithmetic-exceptions.tex` (remainder: `lem:fourth-moment`, `prop:good-sources`, `prop:record-scale-summary`) | `RecordScale.lean` | `exists_card_kappa_le_three_le`, `tendsto_ewSeq_real`, `exists_cutoff_bounds_at_proper_scale`, `exists_fullCount_sub_goodCount_le`, `exists_goodCount_ge_one_sub_mul_fullCount`, `omega_le_log_div_log_two`, `exists_record_scale_summary` |
| §7 `05-prime-exchange.tex` (`def:source-protected-prime`–`def:exchange-multigraph`) | `PrimeExchange.lean` | `sourceProtectedPrime`, `exchangeCofactor`, `exchangeExclusion`, `exchangeDest`, `IsAdmissibleExchange`, `exchange_admissible`, `exchange_admissible_of_episode`, `exchangeEdgeWeight`, `exchangeEdges`, `outgoingWeight`, `incomingWeight`, `sum_outgoingWeight_eq_sum_incomingWeight`, `injOn_edgeCoding_of_edgeDest_eq`, `incomingWeight_le_triple_sum` |
| §8 `06-weighted-counts.tex` (`lem:outgoing`, `lem:incoming`, `thm:full-entry`) | `WeightedCounts.lean` | `exists_outgoingWeight_ge`, `exists_incomingWeight_le`, `finite_startsTCoveredEpisode_gt_of_isNegSatCutoff` |
| §9 `07-surjectivity.tex` (`lem:nonsaturation-cover`, `lem:disjoint-covers`, `thm:main`) | `Surjectivity.lean` | `isEventualPrimeCover_of_not_isSaturated`, `not_isEventualPrimeCover_and_disjoint`, `exists_ewSeq_eq_of_mem_eligibleSet`, `ewSeq_bijOn_eligibleSet`, `ewSeq_hits_twelve_and_misses_four` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_18054'
```
