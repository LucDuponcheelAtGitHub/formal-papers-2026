# Unified Growth Rates for Operator Semigroups under Generalized Kreiss Conditions (`arXiv:2608.16217`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Unified growth rates for operator semigroups under generalized Kreiss conditions"* by Filippo Dell'Oro, Alberto Farina, and Vittorino Pata (`arXiv:2608.16217`).

## Source & Attribution

- **Title**: *Unified growth rates for operator semigroups under generalized Kreiss conditions*
- **Author(s)**: Filippo Dell'Oro, Alberto Farina, Vittorino Pata
- **Copyright**: Copyright © 2026 Filippo Dell'Oro, Alberto Farina, Vittorino Pata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16217 (`arXiv:2608.16217v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, theorem, proposition, asymptotic comparison, and concrete growth regime in the compiled preprint (`Amarena.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, unproved hypotheses, or omitted sections.

Semigroups and unbounded generators are modeled directly on complex Hilbert and Banach spaces via `TauCeti.Semigroups.StronglyContinuousSemigroup` and partial linear operators `LinearPMap` (`S.complexGenerator hS : H →ₗ.[ℂ] H`), with asymptotic estimates expressed using Mathlib's `Asymptotics.IsBigO` (`=O[atTop]`), `Asymptotics.IsLittleO` (`=o[atTop]`), `Asymptotics.IsTheta` (`=Θ[atTop]`), and `Asymptotics.IsEquivalent` (`~[atTop]`). Following Remark 1.2 of `Amarena.tex`, super-linear model profiles ($t^\alpha$ for $\alpha > 1$, $t (\log(t + 1))^\beta$ for $\beta > 0$, and $t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$ for $\gamma > 0$) prescribe the large-time / near-imaginary-axis behavior ($0 < \mathrm{Re}\,\lambda < s_0$) and are formalized in both global asymptotic-profile form (`g =O[atTop] ...`) and direct strip-resolvent form (`..._of_re_lt`). All paper-specific declarations live inside `namespace Papers.arxiv_2608_16217`.

## Section-to-Module Mapping

| Paper Section (`Amarena.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2608_16217`) |
|:--- |:--- |:--- |
| **Section 1** — Introduction, Generalized & Standard Kreiss Conditions (Def. 1.1, eqs. `(1.1)`–`(1.4)`, Remarks 1.2–1.4) | `Papers/arxiv_2608_16217/KreissGrowth.lean` | `HasGeneralizedKreissBound`, `HasGeneralizedKreissCondition`, `HasStandardKreissBound`, `HasStandardKreissCondition`, `hasGeneralizedKreissBound_of_re_lt`, `exists_hasGeneralizedKreissBound_of_re_lt`, `exists_threshold_hasGeneralizedKreissBound_of_re_lt`, `hasGrowthBound_zero_one_of_hasStandardKreissBound_one`, `norm_realOperator_le_one_of_hasStandardKreissBound_one`, `growthBound_le_zero_of_hasGeneralizedKreissBound`, `hasGrowthBound_pos_of_hasGeneralizedKreissBound`, `HasGeneralizedKreissBound.hilbertAdjoint`, `isLittleO_mul_div_sqrt_log_self_iff`, `isLittleO_self_mul_div_sqrt_log_iff` |
| **Section 2** — Main Result & Classical Comparison (Theorem 2.1, Proposition 2.2) | `Papers/arxiv_2608_16217/KreissGrowth.lean` | `kreissLambda`, `isBigO_norm_realOperator_div_sqrt_kreissLambda`, `exists_pos_eventually_norm_realOperator_le_div_sqrt_kreissLambda`, `isBigO_div_sqrt_kreissLambda_self`, `isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop`, `isLittleO_div_sqrt_kreissLambda_self_iff_not_integrableOn`, `isBigO_div_sqrt_kreissLambda_mul_div_sqrt_log`, `isBigO_div_sqrt_kreissLambda_of_isBigO`, `isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO`, `isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt`, `isBigO_norm_realOperator_kreiss`, `isBigO_norm_realOperator_mul_div_sqrt_log`, `isBigO_norm_realOperator_div_sqrt_log_of_hasStandardKreissBound` |
| **Section 3** — Concrete Growth Regimes & Sharpness Tables (Subsections 3.1–3.4, Tables 1–4) | `Papers/arxiv_2608_16217/RateAsymptotics.lean`, `Papers/arxiv_2608_16217/Examples.lean` | `powerRate`, `logRate`, `doubleLogRate`, `linearRate`, `isBigO_norm_realOperator_powerRate`, `isBigO_norm_realOperator_powerRate_of_re_lt`, `isEquivalent_kreissLambda_logRate_lt_half`, `isBigO_norm_realOperator_logRate_lt_half`, `isBigO_norm_realOperator_logRate_lt_half_of_re_lt`, `isEquivalent_kreissLambda_sqrt_log`, `isBigO_norm_realOperator_sqrt_log`, `isBigO_norm_realOperator_sqrt_log_of_re_lt`, `isBigO_norm_realOperator_logRate_gt_half`, `isBigO_norm_realOperator_logRate_gt_half_of_re_lt`, `isEquivalent_kreissLambda_doubleLogRate_lt_half`, `isBigO_norm_realOperator_doubleLogRate_lt_half`, `isBigO_norm_realOperator_doubleLogRate_lt_half_of_re_lt`, `isEquivalent_kreissLambda_sqrt_doubleLog`, `isBigO_norm_realOperator_sqrt_doubleLog`, `isBigO_norm_realOperator_sqrt_doubleLog_of_re_lt`, `isBigO_norm_realOperator_doubleLogRate_gt_half`, `isBigO_norm_realOperator_doubleLogRate_gt_half_of_re_lt`, `isEquivalent_kreissLambda_linearRate`, `isBigO_norm_realOperator_linearRate` |
| **Section 4** — Proof of Theorem 2.1 (Plancherel $L^2$ Orbit Bounds `(4.1)`–`(4.2)` & Dyadic Decomposition `(4.3)`) | `Papers/arxiv_2608_16217/KreissGrowth.lean` | `exists_integral_norm_sq_orbit_le`, `exists_integral_norm_sq_orbit_and_adjoint_le`, `exists_norm_realOperator_le_kreiss` |
| **Concrete Witnesses** — Finite- & Infinite-Dimensional Non-Contractive and Unbounded Growing Semigroups | `Papers/arxiv_2608_16217/Examples.lean` | `dampedJordanWithLp_standardKreiss_witness`, `Ell2BlockHilbert`, `not_finiteDimensional_ell2BlockHilbert`, `infiniteDim_unbounded_generalizedKreiss_witness`, `infiniteDim_unbounded_powerRate_witness`, `infiniteDim_nonContractive_standardKreiss_witness`, `infiniteDim_nonContractive_powerRate_witness`, `infiniteDim_nonContractive_logRate_witness`, `infiniteDim_nonContractive_doubleLogRate_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_16217'
lake exe axioms --module 'Papers.arxiv_2608_16217'
```
