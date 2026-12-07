# Couplings with Prescribed Maxima: A Short Proof of the Quasi-Copula Characterization (`arXiv:2610.30642`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Jonathan Ansari, *"Couplings with prescribed maxima: A short proof of the quasi-copula characterization"* (`arXiv:2610.30642`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Couplings with prescribed maxima: A short proof of the quasi-copula characterization*
- **Author(s)**: Jonathan Ansari
- **Copyright**: Copyright © 2026 Jonathan Ansari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30642 (`arXiv:2610.30642v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2610_30642` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.IsCdf`, `ProbabilityTheory.genInvCdf`, `ProbabilityTheory.unitUniformMeasure`, `ProbabilityTheory.MultivariateCopula`, `ProbabilityTheory.multivariateSklarCopula`, and `TauCeti.Measure.IsMultiCoupling`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map & Paper Correspondence

| Lean Module | Paper Section & Result | Lean Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2610_30642/QuantileCoupling.lean`](Papers/arxiv_2610_30642/QuantileCoupling.lean) | Section 6, Lemma 5: randomized distributional transform & quantile coupling | `realDistributionalTransform`, `map_genInvCdf_of_map_eq_unitUniformMeasure`, `randomized_quantile_coupling` |
| [`Papers/arxiv_2610_30642/MaximumCoupling.lean`](Papers/arxiv_2610_30642/MaximumCoupling.lean) | Section 2, Theorem 1: couplings with prescribed marginals and maximum | `couplings_with_prescribed_maximum` |
| [`Papers/arxiv_2610_30642/MaximumCoupling.lean`](Papers/arxiv_2610_30642/MaximumCoupling.lean) | Section 3, Corollary 2: nonemptiness of $\Pi_{\max}(\mu_1,\ldots,\mu_d;\gamma)$ | `maxCouplingSet`, `maxCouplingSet_nonempty_iff` |
| [`Papers/arxiv_2610_30642/MaximumCoupling.lean`](Papers/arxiv_2610_30642/MaximumCoupling.lean) | Section 4, Display : measure dominance vs. CDF increments | `measure_le_sum_iff_forall_lt_increment_le` |
| [`Papers/arxiv_2610_30642/TrackExtension.lean`](Papers/arxiv_2610_30642/TrackExtension.lean) | Section 4, Corollary 3: copulas with prescribed values along a track | `IsTrack`, `extendUnitCdf`, `isCdf_extendUnitCdf`, `exists_copula_eq_on_track` |
| [`Papers/arxiv_2610_30642/TrackExtension.lean`](Papers/arxiv_2610_30642/TrackExtension.lean) | Section 5, Remark: finite interpolation along ordered chains in $[0,1]^d$ | `finite_interpolation_copula_iff` |
| [`Papers/arxiv_2610_30642/QuasiCopula.lean`](Papers/arxiv_2610_30642/QuasiCopula.lean) | Section 5, Theorem 4: track vs. analytic characterization of quasi-copulas | `IsTrackQuasiCopula`, `IsAnalyticQuasiCopula`, `quasi_copula_characterization` |
| [`Papers/arxiv_2610_30642.lean`](Papers/arxiv_2610_30642/) | Root export umbrella | Re-exports all four modules |
