# A Criterion for Cauchy Sequences in $db$-Metric Spaces (`arXiv:2604.14173v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lech Pasicki, *"A criterion for Cauchy sequences in db-metric spaces"* (`arXiv:2604.14173v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- All definitions, theorems, proof estimates, counterexamples, and corollaries from the manuscript are formalized faithfully without mathematical divergences or errata.
- In Pasicki's manuscript, $\mathbb{N}$ denotes the positive integers ($1, 2, \dots$), whereas Lean's `ℕ` starts at `0`. Accordingly, the shift period $p$ in `PasickiSmallShiftCondition` and `PasickiShiftCondition` carries the explicit side condition `0 < p`, while the tail quantifier $m, n > n_0$ is formalized directly.
- Lemma 2 is provided both localized to the sequence range $X = \{x_n : n \in \mathbb{N}\}$ (`tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range`) and on ambient `IsSymmetricRelaxedTriangle` / `IsDbMetric` carriers.

## Source & Attribution

- **Title**: *A criterion for Cauchy sequences in db-metric spaces*
- **Author(s)**: Lech Pasicki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.14173v1 (`arXiv:2604.14173v1`, submitted `2026-03-25`, updated `2026-04-17`); arXiv math.GN (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: Complete coverage of the manuscript, including Definition 1 ($db$-metric spaces and conditions (1a)–(1c)), the hierarchy comparisons with Hitzler–Seda dislocated metrics ($s = 1$), Matthews partial metrics, and Czerwik $b$-metrics, Lemma 2 (conditions (2a)–(2b)) together with its intermediate proof estimates (3) and (4) in both range-localized and ambient forms, the sharpness example $x_n = n$ for consecutive-step convergence (2a), and the derivation of the Banach contraction fixed-point theorem on complete $db$-metric spaces via Lemma 2. All paper-specific declarations reside in `namespace Papers.arxiv_2604_14173`.

## Section-to-Module Mapping

| Manuscript Passage | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Definition 1, conditions (1a)–(1c), & generalized-metric comparison remarks | [`Basic.lean`](Papers/arxiv_2604_14173/Basic.lean) | `IsSymmetricRelaxedTriangle`, `IsDbMetric`, `DbMetricSpace`, `isDbMetric_one_iff_isMetricLike`, `isDbMetric_one_of_isPartialMetric`, `isBMetric_iff_isDbMetric_and_self_eq_zero`, `IsDbMetric.convergesTo_unique`, `tendsto_prod_atTop_nhds_zero_iff_isCauchySeq`, `isCauchySeq_range_iff`, `dislocatedSqDist`, `isDbMetric_two_dislocatedSqDist`, `isComplete_dislocatedSqDist` |
| Lemma 2, conditions (2a)–(2b), & proof estimates (3)–(4) | [`CauchyCriterion.lean`](Papers/arxiv_2604_14173/CauchyCriterion.lean) | `PasickiSmallShiftCondition`, `PasickiShiftCondition`, `pasickiSmallShiftCondition_iff_eventually`, `IsSymmetricRelaxedTriangle.tendsto_add_const_of_tendsto_succ`, `IsSymmetricRelaxedTriangle.exists_uniform_bounded_lag_lt`, `IsSymmetricRelaxedTriangle.mul_period_lt_of_pasicki`, `tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range`, `tendsto_prod_atTop_nhds_zero_iff_pasicki`, `IsDbMetric.tendsto_prod_atTop_nhds_zero_iff_pasicki`, `IsDbMetric.isCauchySeq_iff_pasicki` |
| Sharpness of condition (2a) via $x_n = n$ | [`CauchyCriterion.lean`](Papers/arxiv_2604_14173/CauchyCriterion.lean) | `not_pos_and_lt_dist_natCast_of_le_one`, `pasickiSmallShiftCondition_natCast_dist`, `pasickiShiftCondition_natCast_dist`, `pasickiSmallShiftCondition_natCast_sqDist`, `not_pasickiShiftCondition_natCast_sqDist`, `not_tendsto_succ_natCast_dist`, `not_isCauchySeq_natCast_dist` |
| Banach contraction fixed-point consequence via Lemma 2 | [`CauchyCriterion.lean`](Papers/arxiv_2604_14173/CauchyCriterion.lean) | `iterate_le_pow_mul_of_le_mul`, `iterate_shift_lt_of_pow_lt`, `pasickiShiftCondition_iterate_of_le_mul`, `IsDbMetric.isCauchySeq_iterate_of_le_mul`, `IsDbMetric.existsUnique_fixedPt_of_le_mul`, `IsDbMetric.existsUnique_fixedPt_of_isContraction`, `dislocatedContractionMap`, `convergesTo_dislocatedContractionMap_iterate` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_14173
lake exe axioms --module Papers.arxiv_2604_14173
```
