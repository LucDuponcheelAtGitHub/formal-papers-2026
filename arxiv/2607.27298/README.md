# Formalization of "From Lecture Notes to Lean: Formalizing a Textbook on Probability Theory"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formalization cases, interface bridges,
counterexamples, and integration reductions presented in Shuo Deng and Kenneth W. Shum,
*"From Lecture Notes to Lean: Formalizing a Textbook on Probability Theory"* (`arXiv:2607.27298`).

All declarations live inside `namespace Papers.arxiv_2607_27298`, exported through
[`Papers/arxiv_2607_27298.lean`](Papers/arxiv_2607_27298/), and are proved unconditionally under
standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *From Lecture Notes to Lean: Formalizing a Textbook on Probability Theory*
- **Author(s)**: Shuo Deng, Kenneth W. Shum
- **Copyright**: Copyright © 2026 Shuo Deng, Kenneth W. Shum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27298 (`arXiv:2607.27298v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Correspondence with `main.tex`

All mathematical cases discussed in Sections 2 and 3 of `main.tex`
are formalized across six modules:

| Module | Source section (`main.tex`) | Key declarations (`Papers.arxiv_2607_27298.*`) | Upstream reuse |
| :--- | :--- | :--- | :--- |
| [`Vitali.lean`](Papers/arxiv_2607_27298/Vitali.lean) | §2 (`main.tex:191-192`) | `vitaliRep`, `vitaliSet`, `vitaliSet_subset_Ico`, `vitaliSet_translate_disjoint`, `Ico_subset_iUnion_vitaliSet_translate`, `not_nullMeasurableSet_vitaliSet`, `not_measurableSet_vitaliSet` | `TauCeti.vitaliRel`, `MeasureTheory.measure_iUnion₀`, `Real.volume_Ico` |
| [`StrongLaw.lean`](Papers/arxiv_2607_27298/StrongLaw.lean) | §3.1 (`main.tex:210-223`) | `pairwise_indepFun_of_iIndepFun`, `strong_law_ae_of_iIndepFun`, `strong_law_ae_real_of_iIndepFun`, `exists_pairwise_indepFun_not_iIndepFun`, `exists_nondegenerate_iid_strong_law_witness` | `ProbabilityTheory.strong_law_ae`, `ProbabilityTheory.strong_law_ae_real`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.iIndepFun_infinitePi`, `Cslib.Probability.PMF.uniformOfFintype` |
| [`SimpleIntegral.lean`](Papers/arxiv_2607_27298/SimpleIntegral.lean) | §3.1 (`main.tex:225-269`) | `IsSimpleFun`, `SimpleDecomposition`, `SimpleDecomposition.integral`, `exists_simpleDecomposition_of_isSimpleFun`, `simpleIntegral`, `SimpleDecomposition.integral_eq_simpleIntegral`, `textbookLintegral`, `textbookFiniteSimpleLintegral`, `textbookLintegral_eq_lintegral`, `textbookFiniteSimpleLintegral_eq_lintegral`, `textbookLintegral_iSup`, `textbookFiniteSimpleLintegral_iSup` | `MeasureTheory.SimpleFunc`, `MeasureTheory.lintegral`, `MeasureTheory.lintegral_iSup`, `MeasureTheory.lintegral_eq_iSup_eapprox_lintegral` |
| [`DiscreteVariance.lean`](Papers/arxiv_2607_27298/DiscreteVariance.lean) | §3.2 (`main.tex:271-303`) | `IsDiscretePmfMean`, `aestronglyMeasurable_of_pmf`, `integrable_pmf_iff_summable`, `isDiscretePmfMean_iff_summable`, `integral_sq_sub_mean_pmf_eq_tsum`, `variance_pmf_eq_tsum`, `evariance_pmf_eq_ofReal_tsum`, `variance_pmf_nat_eq_tsum`, `variance_pmf_int_eq_tsum`, `bernoulli_half_nat_mean_and_variance`, `exists_pmf_finite_mean_infinite_variance_fallback_zero` | `PMF.integral_eq_tsum`, `PMF.lintegral_toMeasure` (`CslibFrontier.Probability.PMF.ToMeasure`), `ProbabilityTheory.variance`, `ProbabilityTheory.evariance` |
| [`RiemannStieltjes.lean`](Papers/arxiv_2607_27298/RiemannStieltjes.lean) | §2 (`main.tex:192-195`), §3.3 (`main.tex:305-332`) | `IntervalPartition`, `IntervalPartition.mesh`, `IntervalPartition.IsTagFor`, `riemannStieltjesSum`, `HasRiemannStieltjesIntegral`, `RiemannStieltjesIntegrable`, `riemannStieltjesIntegral`, `exists_counterexample_riemannStieltjes_local_to_global`, `hasRiemannStieltjesIntegral_stieltjes_eq_setIntegral`, `hasRiemannStieltjesIntegral_eq_intervalIntegral_mul_deriv`, `setIntegral_stieltjes_eq_intervalIntegral_mul_deriv`, `hasRiemannStieltjesIntegral_id_eq_intervalIntegral` | `StieltjesFunction`, `StieltjesFunction.measure`, `StieltjesFunction.measure_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| [`RiemannStieltjesAdditivity.lean`](Papers/arxiv_2607_27298/RiemannStieltjesAdditivity.lean) | §3.3 (`main.tex:305-332`) | `riemannStieltjesIntegrable_left_of_whole`, `riemannStieltjesIntegrable_right_of_whole`, `riemannStieltjesIntegral_add_adjacent`, `hasRiemannStieltjesIntegral_join_of_continuousAt_integrand`, `hasRiemannStieltjesIntegral_join_of_continuousAt_integrator` | `cauchySeq_tendsto_of_complete`, `Metric.continuousAt_iff` |

## Scope and Design Notes

- **Expository scope (`arXiv:2607.27298`)**: The source paper is an experience report documenting
  a Lean companion to Kenneth W. Shum's probability textbook rather than a sequence of numbered
  theorem environments; Sections 4–7 discuss workflow architecture, related work, and pedagogy
  without introducing additional mathematical claims. This formalization faithfully captures every
  mathematical construction, bridge theorem, integration reduction, and counterexample presented
  in Sections 2 and 3.
- **Vitali non-measurability (`main.tex:191-192`)**: Built directly on `TauCeti.vitaliRel`,
  `vitaliSet` is proved both not Lebesgue measurable (`¬ NullMeasurableSet vitaliSet volume`) and
  not Borel measurable (`¬ MeasurableSet vitaliSet`).
- **Strong Law of Large Numbers bridge (`main.tex:210-223`)**: In addition to bridging mutual
  independence to Mathlib's pairwise-independence Etemadi theorems, `StrongLaw.lean` proves
  Bernstein's 3-variable counterexample (`exists_pairwise_indepFun_not_iIndepFun`) showing that
  Mathlib's pairwise-independence hypothesis is strictly weaker than mutual independence, and
  constructs a non-degenerate i.i.d. Bernoulli(1/2) witness on `Measure.infinitePi`.
- **Discrete variance and totalization discipline (`main.tex:271-303`)**: Because the paper names
  `IsDiscretePmfMean` as a project-local finite-mean witness over Mathlib's `PMF` API, we define
  `IsDiscretePmfMean p X m` as `Integrable X p.toMeasure ∧ ∫ i, X i ∂p.toMeasure = m` and prove
  its equivalence with absolute summability and `∑' i, X i * (p i).toReal = m`. To formally
  exhibit the totalization pitfall discussed at `main.tex:283-294`,
  `exists_pmf_finite_mean_infinite_variance_fallback_zero` constructs the discrete power-law PMF
  `p(n) ∝ (n + 1)^{-3}`, which has finite mean yet infinite extended variance (`evariance = ⊤`),
  causing both the Bochner integral of `(n - m)^2` and `ProbabilityTheory.variance` to return the
  fallback value `0`.
- **Textbook Theorem 1.2 Riemann–Stieltjes additivity (`main.tex:305-332`)**: Under the classical
  partition-mesh Riemann–Stieltjes integral `HasRiemannStieltjesIntegral`, the paper observes
  that Shum's textbook Theorem 1.2 fails in the subinterval-to-whole direction without a standing
  hypothesis. `exists_counterexample_riemannStieltjes_local_to_global` proves this directly using
  `a = 0 < c = 1 < b = 2`, `f = 1_{(1, 2]}`, and the right-continuous Dirac CDF `α = 1_{[1, ∞)}`.
  The valid whole-to-subinterval direction (`riemannStieltjesIntegral_add_adjacent`) is proved
  without extra regularity assumptions via Cauchy completeness, and two repaired local-to-global
  theorems (`hasRiemannStieltjesIntegral_join_of_continuousAt_integrand` and
  `hasRiemannStieltjesIntegral_join_of_continuousAt_integrator`) establish additivity once
  continuity at `c` is assumed on either the integrand (for monotone `α`) or the integrator (for
  bounded `f`).
