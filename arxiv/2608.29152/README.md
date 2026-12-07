# Uniform Statistical Convergence of Empirical Sinkhorn Potentials (`arXiv:2608.29152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Denis Belomestny, *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`), inside `namespace Papers.arxiv_2608_29152`.

## Formalization Notes

**Paper**: Denis Belomestny, *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on the Regularization Parameter*, `arXiv:2608.29152v1` (https://arxiv.org/abs/2608.29152).

None.

## Source & Attribution

- **Title**: *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on the Regularization Parameter*
- **Author(s)**: Denis Belomestny
- **Copyright**: Copyright © 2026 Denis Belomestny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29152 (`arXiv:2608.29152v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, assumptions, lemmas, propositions, theorems, corollaries, and quantitative remarks in `arXiv:2608.29152v1` (Sections 1–6 and Appendix A) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

Compact state spaces are modeled as Borel metric spaces `(X, d_X)` and `(Y, d_Y)`, Sinkhorn potentials modulo additive constants are represented in the quotient Banach space `PotentialQuotient X := C(X, ℝ) ⧸ constSubmodule X` with quotient metric `dist [u] [v] = osc (u - v) / 2`, empirical plug-in potentials are coupled to i.i.d. product laws `(μ^{⊗ n}) × (ν^{⊗ n})`, and covering-number, chaining, sparse entropic optimal transport, and Kullback–Leibler minimax reductions are built directly on `Mathlib`, `TauCeti`, and `PaperLib` foundations.

## Module Structure & Source Correspondence

| Module | Source Sections & Items (`arXiv:2608.29152v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2608.29152/Basic.lean` | Setup, Schrödinger system, Lemma 3.1 (`lem:soft-basic`), Lemma 3.2 (`lem:birkhoff`) | `osc`, `constSubmodule`, `PotentialQuotient`, `norm_mkQ_eq_half_osc`, `dist_mkQ_eq_half_osc`, `anchorAt`, `sinkhornOpY`, `sinkhornOpX`, `sinkhornMap`, `empiricalMeasure`, `IsSchrodingerPair`, `exists_isSchrodingerPair`, `unique_isSchrodingerPair`, `osc_sinkhornOpY_sub_le`, `osc_sinkhornOpX_sub_le`, `osc_sinkhornOpY_sub_le_tanh`, `osc_sinkhornOpX_sub_le_tanh` |
| `Papers/arxiv-2608.29152/EmpiricalProcess.lean` | Normalized Gibbs kernel sections, Lemma 3.5 (`lem:emp-process`) | `normSectionY`, `normSectionX`, `paramSectionX`, `paramSectionY`, `normSectionClassY`, `normSectionClassX`, `paramSectionClassX`, `paramSectionClassY`, `coveringNumber_range_le_of_lipschitzWith`, `dudleyConst`, `empirical_process_sup_bound` |
| `Papers/arxiv-2608.29152/ExponentialRate.lean` | Assumption 3.3 (`ass:metric-entropy`), Lemma 3.4 (`lem:exp-entropy`), Theorem 3.6 (`thm:exp-main`), Corollary 3.7 (`cor:exp-gauge`), Remark 3.8 | `IsBivariateLipschitz`, `MetricEntropyAssumption`, `expEnvBound`, `contractionFactor`, `coveringNumber_normSectionClassY_le`, `coveringNumber_normSectionClassX_le`, `expStatErrorY`, `expStatErrorX`, `exp_rate_bound`, `exp_rate_bound_right`, `exp_gauge_rate_bound`, `inv_one_sub_contractionFactor_sq_eq_cosh_sq` |
| `Papers/arxiv-2608.29152/PolynomialRate.lean` | Assumptions 4.1–4.2 (`ass:poly-complexity`, `ass:poly-stability`), Lemma 4.3 (`lem:uniform-map-perturbation`), Theorem 4.4 (`thm:poly-main`), Proposition 4.5 (`prop:poly-contraction`), Proposition 4.6 (`prop:local-inverse`), Corollary 4.7 (`cor:local-poly`), Lemma 4.8 (`lem:laplace-envelope`) | `quotSinkhornMap`, `quotResidualMap`, `PolyComplexityAssumption`, `PolyStabilityAssumption`, `uniform_map_perturbation`, `polyRateConst`, `poly_rate_bound`, `poly_rate_summary`, `polyStabilityAssumption_of_contraction`, `LocalInverseAssumptions`, `local_inverse_stability`, `local_poly_rate_bound`, `laplace_gibbs_envelope` |
| `Papers/arxiv-2608.29152/WeakInteraction.lean` | Definition 5.1 (`def:poly-interaction-class`), Lemma 5.3 (`lem:cross-centering`), Theorem 5.4 (`thm:verifiable-poly-class`), Corollary 5.5 (`cor:bounded-interaction`) | `IsPolyInteractionModel`, `rectInteractionOsc`, `crossCenterA`, `crossCenterB`, `crossCenterResidual`, `osc_crossCenterResidual_le`, `verifiableComplexityTerm`, `verifiableRateConst`, `verifiable_poly_rate_bound`, `verifiable_poly_gauge_rate_bound`, `boundedInteractionConst`, `bounded_interaction_rate_bound` |
| `Papers/arxiv-2608.29152/DiscreteTightGraph.lean` | Definition 5.6 (`def:tight-graph-model`), edge `I`-projection (`eq:edge-I-projection`), Lemma 5.7 (`lem:edge-jacobian`), Theorem 5.8 (`thm:discrete-poly`) | `tightEdgeSet`, `IsTightGraphModel`, `tightIProjection`, `isMinOn_relEntropy_tightIProjection`, `edgeMarginalMap`, `existsUnique_edge_scaling`, `bijective_fderiv_edgeMarginalMap`, `discrete_tight_graph_rate_bound` |
| `Papers/arxiv-2608.29152/BinaryModel.lean` | Section 6.1–6.2, Lemma 6.1 (`lem:binary-embedding`), Lemma 6.2 (`lem:binary-potential-separation`) | `BinaryEndpoint`, `binaryKappa`, `binaryUnifMeasure`, `binaryTiltedMeasure`, `binaryCost`, `IsBinaryBoundedModel`, `isPolyInteractionModel_binary`, `binarySepSlope`, `binaryTBar`, `binaryPhi`, `binaryPotentialF`, `binaryPotentialG`, `binaryPotentialQuot`, `isSchrodingerPair_binaryPotential`, `dist_binaryPotentialQuot_neg_ge` |
| `Papers/arxiv-2608.29152/BinaryLocalInverse.lean` | Explicit two-point quotient linearization and simultaneous realizations for Section 4 | `exists_joint_polyRate_witness`, `exists_joint_localInverse_witness` |
| `Papers/arxiv-2608.29152/MinimaxLowerBound.lean` | Section 6.3, Theorem 6.3 (`thm:matching-minimax-lower-bound`), Theorem 6.4 (`thm:matching-deviation-lower-bound`), Remark 6.5 (`rem:lower-bound-consequence`) | `BinarySampleSpace`, `binarySampleLaw`, `MeasurableBinaryEstimator`, `binaryRisk`, `klDiv_binaryTiltedMeasure_neg_le`, `klDiv_binarySampleLaw_neg_le`, `binaryMinimaxConst`, `binaryMinimaxSampleThreshold`, `matching_minimax_prob_lower_bound`, `matching_minimax_expected_lower_bound`, `matching_minimax_lower_bound`, `binaryDeviationConst`, `matching_deviation_lower_bound`, `polyInteractionClass_minimax_lower_bound`, `polyInteractionClass_deviation_lower_bound` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_29152'
lake exe axioms --module 'Papers.arxiv_2608_29152'
```
