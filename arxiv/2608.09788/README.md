# Preferential Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs (`arXiv:2608.09788`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, models, theorems, corollaries, algorithmic characterizations, and derivations from Jason LaRuez and Brendan Rooney, *Preferential Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs* (`arXiv:2608.09788`, `Simpliciality_Hypergraphs.tex`, dated `2026-08-10`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified while formalizing Jason LaRuez and Brendan Rooney, *Preferential Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs* (`arXiv:2608.09788`, staged from `Simpliciality_Hypergraphs.tex`, dated `2026-08-10`).

Routine formalization conventions—such as making nonzero denominators, finiteness of edge sets, or positivity of step expectations explicit, and replacing the heuristic continuous-time approximation $\partial P / \partial t$ in Appendix A with a discrete-time affine contraction convergence proof—are handled quietly in the Lean modules and are not listed below.

---

### 1. Shifted Stirling Exponent in Appendix A (`Power-law tail`)

- **Source location**: `Simpliciality_Hypergraphs.tex`, Appendix A, paragraph **Power-law tail**, lines 465–471 (`arXiv:2608.09788`).
- **Stated form in source**: The text writes Stirling's approximation for Euler's Gamma function as
  $$\Gamma(z) \approx \sqrt{2\pi}\,z^{z + 1/2} e^{-z}$$
  and applies this formula to $\Gamma(d_H)$ and $\Gamma\!\left(\tfrac{1}{1-p} + d_H + 1\right)$ with exponents $d_H + \tfrac{1}{2}$ and $\tfrac{1}{1-p} + d_H + \tfrac{3}{2}$, respectively.
- **Note**: The exponent $z + \tfrac{1}{2}$ corresponds to Stirling's asymptotic for $z! = \Gamma(z + 1)$, whereas $\Gamma(z)$ itself satisfies
  $$\Gamma(z) \sim \sqrt{2\pi}\,z^{z - 1/2} e^{-z} \qquad (z \to \infty).$$
  Consequently, the stated expression `stirlingShiftedApprox z` overestimates $\Gamma(z)$ by a factor of $z$, so $\Gamma(z) / (\sqrt{2\pi}\,z^{z+1/2} e^{-z}) \to 0$ rather than $1$, with $\Gamma(z) < \sqrt{2\pi}\,z^{z+1/2} e^{-z}$ for every real $z \ge 2$ (already at $z = 2$, where $\Gamma(2) = 1$, and less than half the stated approximation for all $z \ge 4$).
- **Effect on main theorems**: Because the extra $+1$ shift appears identically in both the numerator and the denominator of $\Gamma(d_H) / \Gamma\!\left(\tfrac{1}{1-p} + d_H + 1\right)$, the extraneous factor $d_H / \!\left(\tfrac{1}{1-p} + d_H + 1\right)$ tends to $1$ as $d_H \to \infty$. Thus the power-law tail $P(d_H) \propto d_H^{-(1/(1-p)+1)}$ and Theorem 1 are unaffected.
- **Lean witnesses and repairs (`Papers/arxiv_2608_09788/Errata.lean`)**:
  - **Disproofs & finite witnesses**:
    - `Papers.arxiv_2608_09788.stirling_shifted_ratio_tendsto_zero`: $\Gamma(z) / \mathrm{stirlingShiftedApprox}(z) \to 0$ as $z \to \infty$.
    - `Papers.arxiv_2608_09788.stirling_shifted_ratio_ne_tendsto_one`: $\neg\,\mathrm{Tendsto}\,(\Gamma(z) / \mathrm{stirlingShiftedApprox}(z))\,\mathrm{atTop}\,(\mathcal{N}\,1)$.
    - `Papers.arxiv_2608_09788.Gamma_lt_stirlingShiftedApprox_of_two_le`, `Gamma_two_lt_stirlingShiftedApprox`, `Gamma_nat_add_one_lt_stirlingShiftedApprox`, `Gamma_four_lt_half_stirlingShiftedApprox`: strict upper bounds on $\Gamma(z)$ starting at $z = 2$.
  - **Amended asymptotics**:
    - `Papers.arxiv_2608_09788.stirling_correct_ratio_tendsto_one`: $\Gamma(z) / \mathrm{stirlingCorrectApprox}(z) \to 1$ as $z \to \infty$.
    - `Papers.arxiv_2608_09788.Gamma_add_one_div_stirlingShiftedApprox_tendsto_one`: $\Gamma(z+1) / \mathrm{stirlingShiftedApprox}(z) \to 1$ as $z \to \infty$.
  - **Quotient cancellation & Theorem 1 invariance**:
    - `Papers.arxiv_2608_09788.stirling_shifted_quotient_eq_div`, `stirling_shifted_quotient_asymptotic`: exact ratio $z / (z + a) \to 1$.
    - `Papers.arxiv_2608_09788.stationaryDist_div_stirlingShifted_approx_tendsto_one`, `stirlingShifted_dist_div_rpow_tendsto`: the shifted-Stirling quotient still recovers the exact asymptotic prefactor $\Gamma\!\left(\tfrac{1}{1-p}+1\right)/(1-p)$ and exponent $-\left(\tfrac{1}{1-p}+1\right)$ of `stationaryDist p`.

## Source & Attribution

- **Title**: *Preferential Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs*
- **Author(s)**: Jason LaRuez, Brendan Rooney
- **Copyright**: Copyright © 2026 Jason LaRuez, Brendan Rooney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09788 (`arXiv:2608.09788v1`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized mathematical results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

- **Formalized (Sections 1–4, 5.2, 5.3, 7, Appendices A–B)**:
  - Hypergraphs, induced simplicial complexes, downward closure, size-restricted simplicial fraction $\sigma_{SF}$, and correctness of the dynamic programming downward-closure characterization (Sections 1–2).
  - Generalized preferential attachment model with arbitrary step distributions $(X_t, Y_t)$, without-replacement hyperedge attachment PMF, acyclic specialization ($X_t = Y_t - 1$), bounded-new-node specialization ($X_t \le 1$), and degenerate $p = 1$ boundary behavior (Section 3.1, Remark 1).
  - Strong law of large numbers for $|V_t|/t$, $D_t/t$, and $|V_t|/D_t$, node-averaged approximate master equation (AME) identities, discrete-time mean-field AME convergence, closed-form stationary hyperdegree distribution $P(d_H)$, complementary cumulative distribution function $\mathrm{CCDF}(d_H)$, $\xi$-parametrization, power-law tail exponent $\gamma = 1/(1-p)+1 > 2$, probability normalization, finite mean hyperdegree $1/p$, and universality with respect to $p = \overline{X}/\overline{Y}$ (Section 3.2, Theorem 1, Corollary 1, Section 3.3, Section 7, Appendices A–B).
  - Nonlinear preferential attachment (NLPA) probabilities and subset distributions, small-exponent uniform limits ($\alpha \to 0^+$), strict monotonicity of attachment odds in $\alpha$, and large-exponent hub concentration ($\alpha \to \infty$) (Section 4).
  - Backward-stepping parameter extraction for timestamped hypergraphs, isolation equivalence, forward-backward recovery, and sample-mean ratio identity $\hat{p} = \overline{X}/\overline{Y}$ (Section 5.2).
  - Null Model 1–4 identifications and invariants: uniform attachment ($\alpha = 0$), proportional attachment ($\alpha = 1$), exact degree-preserving edge swaps, and size-preserving layer permutations (Section 5.3).
  - Concrete non-vacuity and intended-domain witnesses, plus a complete Lean analysis of a minor Stirling-exponent discrepancy in Appendix A.
- **Excluded empirical and simulation content**:
  - Empirical measurements and summary statistics across the eight real-world datasets (Section 5.1, Table 1, Section 6, Figures 1–9) and Monte Carlo simulation experiments (Section 6, Appendix C, Figure 10) are empirical studies outside deductive theorem proving and are not formalized.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv_2608_09788/Simpliciality.lean` | `inducedSimplicialComplex`, `IsDownwardlyClosed`, `simplicialFraction`, `simplicialFraction_eq_one_iff_edgeSet_eq_inducedSimplicialComplex`, `IsDownwardlyClosedAbove`, `landrySimplicialFraction`, `isDownwardlyClosedAbove_iff_erase`, `dpDownwardClosed`, `dpDownwardClosed_eq_true_iff` |
| Section 3.2, 3.3, Theorem 1, Corollary 1, Appendices A–B | `Papers/arxiv_2608_09788/DegreeDistribution.lean` | `powerLawExponent`, `stationaryDist`, `stationaryDistProduct`, `stationaryDistXi`, `stationaryCCDF`, `SatisfiesStationaryRecursion`, `stationaryDist_satisfiesRecursion`, `stationaryDist_eq_stationaryDistXi`, `powerLawExponent_gt_two`, `tendsto_stationaryDist_div_rpow`, `tendsto_stationaryCCDF_div_rpow`, `hasSum_stationaryDist_one`, `stationaryPMF`, `stationaryCCDF_eq_tsum_tail`, `hasSum_mul_stationaryDist` |
| Section 3.2, Appendix A | `Papers/arxiv_2608_09788/MasterEquation.lean` | `cumVerts`, `cumDegree`, `tendsto_cumVerts_div_nat_ae`, `tendsto_cumDegree_div_nat_ae`, `tendsto_cumVerts_div_cumDegree_infinitePi_ae`, `ameNodeRHS`, `ameAvgStep`, `ameAvgStep_eq_node_average`, `ameAvgStep_rearrangement`, `ame_stationary_recursion`, `meanFieldAME`, `tendsto_of_affine_contraction`, `meanFieldAME_tendsto`, `sum_meanFieldAME_eq_one`, `meanFieldAME_nonneg` |
| Sections 3.1, 4, 5.2, 5.3, Remark 1 | `Papers/arxiv_2608_09788/Model.lean` | `TimestampedHypergraph`, `prefixMulti`, `toHypergraph`, `backwardExtract`, `fittedRatio`, `ofStepChoices`, `backwardExtract_ofStepChoices`, `empiricalDegreeDist`, `isAcyclic_toHypergraph_of_acyclicStep`, `nlpaWeight`, `nlpaProb`, `nlpaProb_ratio_strictMono`, `tendsto_nlpaProb_zero_of_lt_max`, `tendsto_nlpaProb_one_of_strict_max`, `nlpaSubsetPMF`, `nlpaStepPMF`, `swapNodeBetweenEdges`, `layerPermute`, `layerPermute_const_landrySimplicialFraction` |
| End-to-End Integration (Theorem 1, Corollary 1, Universality, Sections 3–7) | `Papers/arxiv_2608_09788/Main.lean` | `meanFieldAME_tendsto_stationaryDist`, `theorem_main_stochastic_ae`, `theorem_main_infinitePi_ae`, `universality_of_mean_ratio`, `meanFieldAME_tendsto_boundary`, `tendsto_nlpaProb_nhdsWithin_zero`, `nlpaSubsetPMF_zero_toMeasure`, `nlpaSubsetPMF_one_apply`, `empiricalDegreeDist_swapNodeBetweenEdges`, `backwardExtract_isolated_iff`, `fittedRatio_eq_empirical_mean_ratio`, `twoPointStepPMF`, `witness_universality_nonvacuous`, `witness_sampleEvolution_stationary` |
| Appendix A (`Power-law tail`) | `Papers/arxiv_2608_09788/Errata.lean` | `stirlingCorrectApprox`, `stirlingShiftedApprox`, `stirling_correct_ratio_tendsto_one`, `stirling_shifted_ratio_tendsto_zero`, `stirling_shifted_ratio_ne_tendsto_one`, `Gamma_lt_stirlingShiftedApprox_of_two_le`, `stirling_shifted_quotient_asymptotic`, `stirlingShifted_dist_div_rpow_tendsto` |
| Umbrella Re-export | `Papers/arxiv_2608_09788.lean` | Publicly re-exports all six submodules above under namespace `Papers.arxiv_2608_09788` |
