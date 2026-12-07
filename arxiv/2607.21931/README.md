# Lorenz and Convex Ordering of Parasite Burden Distributions with Density-Dependent Deaths

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Madison Carlton and Ross McVinish, *"Lorenz and convex ordering of parasite burden distributions with density-dependent deaths"* (`arXiv:2607.21931`, submitted `2026-07-24`, compiled from `Arxiv_version.tex`).

## Formalization Notes

1. **Missing `1 / σ(1)` factor in the small-`φ` mean upper bound** — Section 2.1 (`Arxiv_version.tex`, line 119 of `arXiv:2607.21931`):
   - **Compiled source statement**: Under standing assumption `(1)` (`0 < σ(m) ≤ σ(m + 1) < ∞` for `m ≥ 1`), the source states
     $$\mu(\phi, \sigma) = \frac{1}{Z(\phi,\sigma)} \sum_{m=0}^{\infty} \frac{m \phi^m}{m! \prod_{k=1}^m \sigma(k)} \leq \phi \exp(\phi / \sigma(1)).$$
   - **Note**: For `m ≥ 1`, bounding `∏_{k=1}^m σ(k) ≥ σ(1)^m` leaves one factor of `1 / σ(1)` unabsorbed into `∑_{m=1}^∞ (φ / σ(1))^{m-1} / (m - 1)! = exp(φ / σ(1))`, so the sharpest bound obtained by this comparison is `(φ / σ(1)) * exp(φ / σ(1))`. Whenever `0 < σ(1) < 1` and `exp(φ / σ(1)) < 1 / σ(1)`, the stated bound `φ * exp(φ / σ(1))` does not hold; note that the boundary limit `lim_{φ → 0⁺} μ(φ, σ) = 0` deduced from the inequality remains completely valid.
   - **Counterexample (`Papers/arxiv_2607_21931/Model.lean`)**: `Papers.arxiv_2607_21931.exists_isPositiveDensityDependent_not_burdenMean_le_mul_exp` constructs `σ(m) = 1 / 2` (satisfying `IsPositiveDensityDependent σ`) and `φ = 1 / 4`, where `burdenMean (1 / 4) σ = 1 / 2 > (1 / 4) * Real.exp (1 / 2) = φ * Real.exp (φ / σ 1)`.
   - **Formalized statement (`Papers/arxiv_2607_21931/Model.lean`)**: `Papers.arxiv_2607_21931.burdenMean_le_of_isPositiveDensityDependent` proves the amended bound `burdenMean φ σ ≤ (φ / σ 1) * Real.exp (φ / σ 1)` for all `φ ≥ 0` and `IsPositiveDensityDependent σ`.

## Source & Attribution

- **Title**: *Lorenz and convex ordering of parasite burden distributions with density-dependent deaths*
- **Author(s)**: Madison Carlton, Ross McVinish
- **Copyright**: Copyright © 2026 Madison Carlton, Ross McVinish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21931 (`arXiv:2607.21931v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, corollaries, parametric families, and analytical non-monotonicity phenomena in Sections 1 and 2 of `Arxiv_version.tex` are formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms (apart from the single corrected `1 / σ(1)` factor in Section 2.1 documented in `## Formalization Notes`, and leaving the visual Figure 3 remark for discrete Bessel near `(ν, μ) = (0.5, 1)` as an unformalized plot observation).

- **General probabilistic foundations**: `PaperLib.Probability.ConvexOrder.DiscreteTwoCrossing` formalizes log-convex likelihood-ratio two-crossing extraction and discrete two-crossing convex-order criteria on `ℕ`; `PaperLib.Probability.ConvexOrder.Lorenz` formalizes the Lorenz curve, Lorenz stochastic order, scale-normalized equivalence with convex order, zero-atom monotonicity, and the Gini and Pietra indices together with their mean-difference, stop-loss, mean-absolute-deviation representations, and bilateral `P ≤ G ≤ 2P` bounds.
- **Figures**: The three `.eps` contour plot assets referenced in `Arxiv_version.tex` (`CMP_phi_parametrised.eps`, `CMP_mean_parametrised.eps`, `bessel_mean_parametrised.eps`) are not included in the preprint source package. Their stated analytical phenomena are proved formally: fixed-mean monotonicity of Gini and Pietra indices in `ν` for both Conway–Maxwell–Poisson and discrete Bessel laws, strict increase of the CMP Pietra index in `ν > 0` for all fixed small `φ ∈ (0, 1 / 2]`, non-monotonicity of CMP indices in `φ`, `μ`, and in `ν` at fixed `φ`, and non-monotonicity of the discrete Bessel Pietra index in `μ` near `(ν, μ) = (0, 2)` (the visual remark in Section 2.3 regarding `(ν, μ)` near `(0.5, 1)` in Figure 3 is left as an empirical contour observation).

## Section-to-Module Mapping

| Paper Section | Content Formalized | Lean Module |
|:--- |:--- |:--- |
| Umbrella export | Re-exports all paper modules | [Papers/arxiv_2607_21931.lean](Papers/arxiv_2607_21931/) |
| Section 1 & Section 2.1 | Parasite death-rate model, stationary distribution, mean parametrisation bijection, repaired mean upper bound + counterexample, CMP and discrete Bessel families | [Model.lean](Papers/arxiv_2607_21931/Model.lean) |
| Section 2.2 | Convex and Lorenz ordering in death-rate sequences, Poisson comparison, CMP and Bessel ordering, strictness witnesses | [ConvexOrdering.lean](Papers/arxiv_2607_21931/ConvexOrdering.lean) |
| Section 2.3 (part 1) | Zero-burden probability monotonicity, small-`φ` Pietra monotonicity for `φ ∈ (0, 1/2]`, integer-mean collapse, half-integer lower bounds, and non-monotonicity in `μ` and `φ` | [AggregationIndices.lean](Papers/arxiv_2607_21931/AggregationIndices.lean) |
| Section 2.3 (part 2) | Fixed-`φ` large-`ν` limits `1 / (1 + φ)` of CMP indices, fixed-`φ` non-monotonicity in `ν`, and discrete Bessel Pietra non-monotonicity in `μ` near `(0, 2)` | [AggregationNonMonotonicity.lean](Papers/arxiv_2607_21931/AggregationNonMonotonicity.lean) |
| Discrete two-crossing criterion | Discrete two-crossing and log-convex ratio convex-order criteria on `ℕ` | [DiscreteTwoCrossing.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ConvexOrder/DiscreteTwoCrossing.lean) |
| Lorenz order & indices | Lorenz curve, Lorenz order, Lorenz–convex equivalence, Gini and Pietra indices | [Lorenz.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ConvexOrder/Lorenz.lean) |

## Key Formalized Results

- **Mean Parametrisation (`Model.lean`)**:
  - `Papers.arxiv_2607_21931.IsPositiveDensityDependent`, `Papers.arxiv_2607_21931.IsAdmissibleDeathRate`: positive density-dependent death-rate sequences and admissible rate sequences.
  - `Papers.arxiv_2607_21931.burdenPMF`, `Papers.arxiv_2607_21931.burdenMeasure`, `Papers.arxiv_2607_21931.burdenRealMeasure`: stationary distribution on `ℕ` and real pushforward.
  - `Papers.arxiv_2607_21931.burdenMean_le_of_isPositiveDensityDependent`, `Papers.arxiv_2607_21931.exists_isPositiveDensityDependent_not_burdenMean_le_mul_exp`: repaired upper bound `(φ / σ 1) * exp (φ / σ 1)` and concrete counterexample to the unscaled `φ * exp (φ / σ 1)` inequality in `Arxiv_version.tex`.
  - `Papers.arxiv_2607_21931.bijOn_burdenMean`, `Papers.arxiv_2607_21931.invRate`, `Papers.arxiv_2607_21931.burdenMeanRealMeasure`: strict monotonicity, continuity, boundary limits (`0` as `φ → 0⁺`, `∞` as `φ → ∞`), bijectivity onto `(0, ∞)`, and inverse rate `φ(μ, σ)`.
  - `Papers.arxiv_2607_21931.cmpMeasure_one_eq_poissonMeasure`, `Papers.arxiv_2607_21931.normConst_besselRate`, `Papers.arxiv_2607_21931.burdenPMF_besselRate`: Conway–Maxwell–Poisson specialization to Poisson at `ν = 1` and modified Bessel `I_ν(2√φ)` representation of the discrete Bessel law.
- **Convex and Lorenz Ordering (`ConvexOrdering.lean`)**:
  - `Papers.arxiv_2607_21931.burdenMeanRealMeasure_convexOrder_of_ratio_antitone`, `Papers.arxiv_2607_21931.burdenMeanRealMeasure_lorenzOrder_of_ratio_antitone`: convex and Lorenz ordering when `σ₂(m) / σ₁(m)` is non-increasing.
  - `Papers.arxiv_2607_21931.burdenMeanRealMeasure_convexOrder_poisson`, `Papers.arxiv_2607_21931.burdenMeanRealMeasure_lorenzOrder_poisson`: dominance by the equal-mean Poisson distribution under positive density dependence.
  - `Papers.arxiv_2607_21931.cmpMeanRealMeasure_convexOrder_of_le`, `Papers.arxiv_2607_21931.besselMeanRealMeasure_convexOrder_of_le`: monotonic ordering of mean-parametrised Conway–Maxwell–Poisson and discrete Bessel laws in their dispersion parameters.
- **Aggregation Indices and Non-Monotonicity (`AggregationIndices.lean`, `AggregationNonMonotonicity.lean`)**:
  - `Papers.arxiv_2607_21931.strictAntiOn_burdenRealMeasure_singleton_zero`, `Papers.arxiv_2607_21931.not_lorenzOrder_burdenRealMeasure_of_lt`: strict decrease of zero-burden probability in `φ` and resulting direction constraint on Lorenz ordering.
  - `Papers.arxiv_2607_21931.strictMonoOn_pietraIndex_cmpRealMeasure_of_mem_Ioc`: strict increase of the Pietra index in `ν ∈ (0, ∞)` for every fixed small rate `φ ∈ (0, 1 / 2]`.
  - `Papers.arxiv_2607_21931.tendsto_pietraIndex_cmpMeanRealMeasure_natCast`, `Papers.arxiv_2607_21931.tendsto_giniIndex_cmpMeanRealMeasure_natCast`: convergence of Pietra and Gini indices to `0` as `ν → ∞` at integer means `k ≥ 1`.
  - `Papers.arxiv_2607_21931.one_sixth_le_pietraIndex_cmpMeanRealMeasure_three_halves`, `Papers.arxiv_2607_21931.one_div_twentyFour_le_giniIndex_cmpMeanRealMeasure_three_halves`: uniform positive lower bounds at half-integer mean `μ = 3 / 2`.
  - `Papers.arxiv_2607_21931.exists_cmpMeanRealMeasure_indices_nonmonotone`, `Papers.arxiv_2607_21931.exists_cmpRealMeasure_indices_nonmonotone_in_rate`: non-monotonicity of Pietra and Gini indices in `μ` and `φ`, and Lorenz incomparability.
  - `Papers.arxiv_2607_21931.tendsto_pietraIndex_cmpRealMeasure_atTop`, `Papers.arxiv_2607_21931.tendsto_giniIndex_cmpRealMeasure_atTop`, `Papers.arxiv_2607_21931.exists_cmpRealMeasure_indices_nonmonotone_in_dispersion`: large-`ν` fixed-`φ` limits `1 / (1 + φ)` and non-monotonicity of both indices in `ν` at fixed `φ = 10`.
  - `Papers.arxiv_2607_21931.exists_besselMeanRealMeasure_pietraIndex_nonmonotone_near_two`: non-monotonicity of the discrete Bessel Pietra index in `μ` near `(ν, μ) = (0, 2)`.
