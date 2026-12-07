# A Note on a Local Entropy Condition in the Wasserstein Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Umbrella module:** `Papers.arxiv_2609_08403`

## Formalization Notes

**Paper:** Chang Jun Im, Jeong Min Jeon, and Byeong U. Park, *A note on a local entropy condition in the Wasserstein space* (`arXiv:2609.08403`, 2026).

None.

## Source & Attribution

- **Title**: *A note on a local entropy condition in the Wasserstein space*
- **Author(s)**: Chang Jun Im, Jeong Min Jeon, Byeong U. Park
- **Copyright**: Copyright © 2026 Chang Jun Im, Jeong Min Jeon, Byeong U. Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08403 (`arXiv:2609.08403v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

Every mathematical definition, proposition, and quantitative bound in Sections 1–3 of `arXiv:2609.08403` (Section 4 consists solely of qualitative literature discussion) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Metric covering numbers and local entropy (`PaperLib.Topology.MetricSpace.OpenCovering`):** Internal open-ball covering numbers `Metric.internalOpenCoveringNumber`, half-radius subset monotonicity via external open-ball covers, exact evaluation on separated open-ball unions, the local entropy integral `Metric.localEntropyIntegral` (together with its extended-real counterpart `Metric.localEntropyLinteg`), and the asymptotic boundedness predicate `Metric.HasBoundedLocalEntropy`.
* **Compact-interval quadratic Wasserstein spaces (`PaperLib.MeasureTheory.OptimalTransport.QuantileCovering`):** The subspace `MeasureTheory.WassersteinIcc 2 a b` of `TauCeti.WassersteinSpace 2 ℝ` carrying the quadratic Wasserstein metric, its cumulative distribution and quantile characterizations, the one-dimensional `intervalIntegral` quantile $L^2(0, 1)$ identity, step-CDF quantization proving total boundedness of $(\mathcal{W}([a, b]), d_{\mathcal{W}([a, b])})$, and Bochner interval integrability of the local metric entropy integrand at every positive scale $\delta > 0$.

## Section-to-Module Mapping

| Paper Section & Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 1** — Conditional Fréchet mean & Condition A (Condition A) | `Papers/arxiv-2609.08403/WassersteinSetup.lean` | `Papers.arxiv_2609_08403.IsConditionalFrechetMean`, `Papers.arxiv_2609_08403.ConditionA`, `Papers.arxiv_2609_08403.isConditionalFrechetMean_dirac` |
| **Section 2** — Compact-interval Wasserstein space $\mathcal{W}([a, b])$, metric $d_{\mathcal{W}([a, b])}$ (Equation (2.1)), total boundedness, and $H(F, \delta)$ (Equation (2.2)) | `Papers/arxiv-2609.08403/WassersteinSetup.lean` | `Papers.arxiv_2609_08403.WassersteinInterval`, `Papers.arxiv_2609_08403.WassersteinUnit`, `Papers.arxiv_2609_08403.totallyBounded_wassersteinInterval`, `Papers.arxiv_2609_08403.entropyIntegralH`, `Papers.arxiv_2609_08403.intervalIntegrable_entropyIntegralH` |
| **Section 2** — First counterexample (Proposition 2.1, Equations (2.3)–(2.5)) | `Papers/arxiv-2609.08403/FirstCounterexample.lean` | `Papers.arxiv_2609_08403.firstPerturb`, `Papers.arxiv_2609_08403.quantile_firstPerturb`, `Papers.arxiv_2609_08403.dist_firstPerturb_le`, `Papers.arxiv_2609_08403.dist_firstPerturb_ge`, `Papers.arxiv_2609_08403.prop_first_lower_bound`, `Papers.arxiv_2609_08403.prop_first`, `Papers.arxiv_2609_08403.not_conditionA_of_strictMono_ac_deriv_bounds`, `Papers.arxiv_2609_08403.uniform_zero_one_satisfies_prop_first`, `Papers.arxiv_2609_08403.quadCdf_satisfies_prop_first` |
| **Section 3** — Regular two-sided Lipschitz subspace $\mathcal{W}_{L, U}$, $H_{L, U}(F, \delta)$, and second counterexample (Proposition 3.1, Equations (3.1)–(3.4)) | `Papers/arxiv-2609.08403/SecondCounterexample.lean` | `Papers.arxiv_2609_08403.twoSidedLipschitzSet`, `Papers.arxiv_2609_08403.WassersteinLip`, `Papers.arxiv_2609_08403.totallyBounded_univ_wassersteinLip`, `Papers.arxiv_2609_08403.strictMonoOn_cdf_of_mem_twoSidedLipschitzSet`, `Papers.arxiv_2609_08403.absolutelyContinuousOnInterval_cdf_of_mem_twoSidedLipschitzSet`, `Papers.arxiv_2609_08403.entropyIntegralHLU`, `Papers.arxiv_2609_08403.secondPerturb`, `Papers.arxiv_2609_08403.dist_secondPerturb_lt`, `Papers.arxiv_2609_08403.dist_secondPerturb_family_ge`, `Papers.arxiv_2609_08403.prop_second_lower_bound`, `Papers.arxiv_2609_08403.prop_second`, `Papers.arxiv_2609_08403.not_conditionA_wassersteinLip`, `Papers.arxiv_2609_08403.uniformWassersteinLip`, `Papers.arxiv_2609_08403.quadraticWitness` |
