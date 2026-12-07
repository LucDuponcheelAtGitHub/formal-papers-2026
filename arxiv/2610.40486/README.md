# Formalization of `arXiv:2610.40486v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Yijia Fang and Hao Huang, *Average pairwise Hamming distance of a subset in a hypercube*, `arXiv:2610.40486v1`.

None.

## Source & Attribution

- **Title**: *Average pairwise Hamming distance of a subset in a hypercube*
- **Author(s)**: Yijia Fang, Hao Huang
- **Copyright**: Copyright © 2026 Yijia Fang, Hao Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40486 (`arXiv:2610.40486v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, the main theorem, and the concluding conjecture and open questions of Yijia Fang and Hao Huang, *Average pairwise Hamming distance of a subset in a hypercube* (`arXiv:2610.40486v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All proven results in Sections 1 and 2 (including the density-`1/8` level-1 Fourier weight bound, the sharp average pairwise Hamming distance lower bound `(n - 3) / 2`, and the exact `(n - 3)`-dimensional subcube equality characterization) are unconditional. In Section 3 (`ConcludingRemarks.lean`), the conjectured density-`1/16` Rademacher sign-sum bound (`densityOneSixteenthSignSumConjecture`) and the two subcube-minimization questions (`concaveWeightedSubcubeMinQuestion`, `IsAllDimWeightedSubcubeMinimizer`) are defined explicitly as `Prop` predicates, and the conditional density-`1/16` bounds take `(hConj : densityOneSixteenthSignSumConjecture)` explicitly as a hypothesis.

## Module Map

- `Papers/arxiv_2610_40486.lean`: top-level umbrella module exporting the formalization.
- `Papers/arxiv_2610_40486/Basic.lean`: Section 1 definitions (`avgHammingDist`, `minAvgHammingDist`, `IsSubcubeWithDim`), subcube average distance `avgHammingDist_subcube`, indicator and level-1 Fourier weight (`indicatorReal`, `levelOneFourierWeight`), and the Fourier reduction identity (`avgHammingDist_eq_of_density_one_eighth`).
- `Papers/arxiv_2610_40486/CosineProduct.lean`: cosine product inequality (`cosine_product_le`) and equality characterization (`cosine_product_eq_iff`), proved over arbitrary finite index types.
- `Papers/arxiv_2610_40486/PhiLowerBound.lean`: trigonometric potential `phiPotential`, sharp piecewise-linear lower bound (`phiPotential_ge`), and equality characterization (`phiPotential_eq_iff`).
- `Papers/arxiv_2610_40486/RademacherSignSum.lean`: second-moment and characteristic-function identities for independent Rademacher sums (`integral_rademacher_weighted_sum_sq`, `integral_cos_mul_rademacher_weighted_sum`), sign-sum inequality (`rademacher_sign_sum_le`), and equality characterization (`rademacher_sign_sum_eq_iff`).
- `Papers/arxiv_2610_40486/MainTheorem.lean`: density-`1/8` level-1 Fourier weight bound (`levelOneFourierWeight_le_of_density_one_eighth`), main average pairwise Hamming distance theorem (`avgHammingDist_ge_of_density_one_eighth`, `avgHammingDist_ge_of_card_eq_two_pow_sub_three`), exact value `minAvgHammingDist_density_one_eighth`, and concrete `n = 4` equality and strict-inequality witnesses (`subcubeWitnessFour`, `nonSubcubeWitnessFour`).
- `Papers/arxiv_2610_40486/ConcludingRemarks.lean`: Section 3 conjecture (`densityOneSixteenthSignSumConjecture`), conditional density-`1/16` Fourier and average-distance theorems (`levelOneFourierWeight_le_of_density_one_sixteenth`, `avgHammingDist_ge_of_density_one_sixteenth`), weighted Hamming sum `weightedHammingSum` with specializations `weightedHammingSum_id` and `weightedHammingSum_edgeIndicator`, and the open subcube-minimization questions (`concaveWeightedSubcubeMinQuestion`, `IsAllDimWeightedSubcubeMinimizer`, `isAllDimWeightedSubcubeMinimizer_const`).
- `## Formalization Notes`: formalization notes (`None.`).

## Key Declarations (`namespace Papers.arxiv_2610_40486`)

- `avgHammingDist`, `avgHammingDist_eq_sum`, `minAvgHammingDist`, `IsSubcubeWithDim`, `avgHammingDist_subcube`: average pairwise Hamming distance under `Measure.uniformOfFinset`, minimum distance $\beta(n, M)$, and exact average distance $d/2$ on $d$-dimensional subcubes.
- `indicatorReal`, `levelOneFourierWeight`, `avgHammingDist_eq_of_nonempty`, `avgHammingDist_eq_of_density_one_eighth`: Xia–Fu / Fang–Huang Fourier reduction identity.
- `cosine_product_le`, `cosine_product_eq_iff`: sharp bound $12 \prod_i \cos\theta_i \le 1 + \prod_i \cos(2\theta_i)$ on $[0, \pi/2]$ with $\sum_i \theta_i^2 = 3\pi^2/4$.
- `phiPotential`, `phiPotential_ge`, `phiPotential_eq_iff`: sharp potential bound $\Phi(u) \ge 8(|u| - 2)_+$ with equality iff $|u| \in \{1, 3, 5\}$.
- `rademacher_sign_sum_le`, `rademacher_sign_sum_eq_iff`: sharp Rademacher tail expectation bound $\mathbb{E}[(|\sum_i \varepsilon_i a_i| - 2)_+] \le 1/4$ when $|a_i| \le 1$ and $\sum_i a_i^2 = 3$.
- `levelOneFourierWeight_le_of_density_one_eighth`, `levelOneFourierWeight_le_of_integral_eq_one_eighth`: sharp level-1 Fourier weight bound $W_1[1_{\mathcal{F}}] \le 3/64$ at density `1/8`.
- `avgHammingDist_ge_of_density_one_eighth`, `avgHammingDist_ge_of_card_eq_two_pow_sub_three`, `minAvgHammingDist_density_one_eighth`: main theorem $\beta(n, 2^{n-3}) = (n-3)/2$ for $n \ge 3$ with subcube equality iff.
- `subcubeWitnessFour_spec`, `nonSubcubeWitnessFour_spec`: concrete $n = 4$ subcube and non-subcube verification witnesses.
- `densityOneSixteenthSignSumConjecture`, `levelOneFourierWeight_le_of_density_one_sixteenth`, `avgHammingDist_ge_of_density_one_sixteenth`, `weightedHammingSum`, `concaveWeightedSubcubeMinQuestion`, `IsAllDimWeightedSubcubeMinimizer`: Section 3 conjecture, conditional bounds, weighted sum, and open questions.

## Shared Library Dependencies

Built on canonical shared definitions and carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Mathlib.InformationTheory.Hamming` (`hammingDist`)
- `Mathlib.Probability.Distributions.Uniform` (`Measure.uniformOfFinset`)
- `TauCeti.Probability.Distributions.Rademacher.Basic` (`TauCeti.Probability.rademacherMeasure`, `charFun_rademacherMeasure`)
- `TauCeti.Probability.Distributions.Uniform.Finite` (`Finset.uniformOn_coe_finset_eq_uniformOfFinset`)
- `PaperLib.Computability.CommunicationComplexity.BooleanFourier` (`CommunicationComplexity.Hypercube`, `boolSign`, `walshChar`, `fourierCoeff`)
- `PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension` (`Subcube`, `Subcube.dim`, `Subcube.verts`)
- `PaperLib.Combinatorics.SubcubeIsoperimetry.BinaryCube` (`Subcube.exists_dim_eq_and_verts_eq_iff`)
- `PaperLib.Probability.Combinatorics.LittlewoodOfford` (`ProbabilityTheory.uniformBoolCubeMeasure`)
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`SimpleGraph.hypercubeGraph`)
