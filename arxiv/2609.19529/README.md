# Next-token functional estimation (`arXiv:2609.19529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milind Nakul, Vidya Muthukumar, and Ashwin Pananjady, *Next-token
functional estimation* (`arXiv:2609.19529v1`, compiled source `GeneralizedDraft.tex`). All
declarations reside in `namespace Papers.arxiv_2609_19529` and compile with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorem
axioms.

## Source & Attribution

- **Title**: *Next-token functional estimation*
- **Author(s)**: Milind Nakul, Vidya Muthukumar, Ashwin Pananjady
- **Copyright**: Copyright © 2026 Milind Nakul, Vidya Muthukumar, Ashwin Pananjady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19529 (`arXiv:2609.19529v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Formalized scope**: Every mathematical definition, assumption, theorem, corollary, lemma,
  proposition, and worked counterexample (`Example 1`) in `GeneralizedDraft.tex` (Sections 1–4,
  Section 6, Appendix A, and Appendix B) is proved faithfully under standard Lean axioms.
- **Non-theorem sections**: Section 5 (numerical experiments/plots), Section 7 (Discussion), and
  Appendix C (logistic regression MA/AR empirical plots) are prose/simulation plots with no
  formalizable mathematical claims.
- **Boundary generality**: Theorem 1 (`theorem_mse_bound`) holds for all integer window sizes
  `1 ≤ τ ≤ n - 1` (without assuming `τ ∣ n`), and Corollary 4 (`corollary_test_error`) handles
  both `n ≥ 3` and the `n = 2, τ = 1` boundary case for all `1 ≤ τ` and `2 * τ ≤ n`.
- **Formalization notes**: None (`## Formalization Notes`).

## Shared Library Foundations

- `PaperLib.Probability.Coupling.MartonCoupling`: Paulin (2015) Marton couplings
  (`ProbabilityTheory.MartonCoupling`), dependent McDiarmid sub-Gaussian concentration and $L^2$
  variance bound (`ProbabilityTheory.MartonCoupling.variance_le`), uniform-block `(γ, s)`
  Martonizability (`ProbabilityTheory.IsUniformBlockMartonizable`), and `StandardBorelSpace`
  conditional-kernel construction (`ProbabilityTheory.MartonCoupling.ofCondKernelCouplings`).
- Upstream canonical carriers reused: `ProbabilityTheory.IsStationaryProcess`,
  `ProbabilityTheory.probTvDist`, `ProbabilityTheory.HasBoundedDifferences`,
  `IsStochasticMatrix`, `IsProbDist`, `IsStationaryMeasure`, `Matrix.mixingTime`,
  `TauCeti.Probability.markovChainLaw`, `TauCeti.Probability.prefixLaw`,
  `TauCeti.Probability.empiricalMeasureOfFintype`, `InformationTheory.klDiv`,
  `ProbabilityTheory.minimaxRisk`, and `ProbabilityTheory.le_cam_minimaxRisk_lower_bound_of_klDiv_le`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_19529.lean` | Root module re-exporting all 11 paper leaf modules |
| `Papers/arxiv_2609_19529/Defs.lean` | Empirical counting measures, window sets `𝒟_i`/`ℐ_i`, `lwoEstimator`, `betaMixingCoeff`, `IsMartonizableProcess`, `HasDeletionStability`, `HasEstimatorBoundedDiff`, and the four concrete functionals |
| `Papers/arxiv_2609_19529/GeneralBound.lean` | Switching TV bound (`barberSwitchBound`), bias bound (`lwoEstimator_bias_le`), and Theorem 1 (`theorem_mse_bound`) |
| `Papers/arxiv_2609_19529/SurpriseCorollary.lean` | Shared window-partition helpers, `lemma_bdd_surprise`, and Corollary 1 (`corollary_surprise_probability`) |
| `Papers/arxiv_2609_19529/CountSurpriseCorollary.lean` | `lemma_bdd_count_surprise` and Corollary 2 (`corollary_count_surprise_probability`) |
| `Papers/arxiv_2609_19529/NearestSurpriseCorollary.lean` | `lemma_bdd_ns` and Corollary 3 (`corollary_nearest_surprise`) |
| `Papers/arxiv_2609_19529/TestErrorCorollary.lean` | Uniform stability (`IsUniformlyStableAlg`) verification and Corollary 4 (`corollary_test_error`) |
| `Papers/arxiv_2609_19529/BlockMarkovChain.lean` | Spike-and-uniform distribution `π_q`, `lemma_rate_q`, block-counter Markov chain construction, and `lemma_block_mc` |
| `Papers/arxiv_2609_19529/BlockMarkovCombinatorics.lean` | Valid counter paths, block bijection `validTrajEquiv`, and `mc_surprise_representation` |
| `Papers/arxiv_2609_19529/CounterProbabilityBound.lean` | Counter collision probability bound `lemma_probability_bound` and `mc_surprise_separation` |
| `Papers/arxiv_2609_19529/MinimaxLowerBound.lean` | KL factorization `mc_klDiv_eq`, `expected_numBlocks_le`, `klDiv_blockMarkovPrefix_le`, `StationaryFiniteErgodicMC`, `FiniteErgodicMCClass`, and Proposition 1 (`prop_minimax_risk`, `minimaxRisk_ge`) |
| `Papers/arxiv_2609_19529/GoodTuringExample.lean` | Repeated-block chain failure of Good–Turing (`example_good_turing_failure`) |

## Paper-to-Lean Result Index

- Definition 1 (`defn:beta_mixing`): `Papers.arxiv_2609_19529.betaMixingCoeff` (`Defs.lean`)
- Definition 2 (`defn:martonizable`): `Papers.arxiv_2609_19529.IsMartonizableProcess` (`Defs.lean`), backed by `ProbabilityTheory.IsUniformBlockMartonizable` (`MartonCoupling.lean`)
- Assumption 1 (`assmp:stability`): `Papers.arxiv_2609_19529.HasDeletionStability` (`Defs.lean`)
- Assumption 2 (`assmp:bd`): `Papers.arxiv_2609_19529.HasEstimatorBoundedDiff` (`Defs.lean`)
- Theorem 1 (`theorem:MSE_theorem`): `Papers.arxiv_2609_19529.theorem_mse_bound`, `Papers.arxiv_2609_19529.theorem_mse_bound_of_bound` (`GeneralBound.lean`)
- Paulin's Marton McDiarmid (`thm:paulin_mcdiarmid`): `ProbabilityTheory.MartonCoupling.measureReal_abs_sub_integral_ge_le`, `ProbabilityTheory.variance_le_of_isUniformBlockMartonizable` (`MartonCoupling.lean`)
- Corollary 1 & Bounded-Difference Lemma (`corollary:surprise_probability`, `lemma:bdd_lemma_surprise`): `Papers.arxiv_2609_19529.corollary_surprise_probability`, `Papers.arxiv_2609_19529.lemma_bdd_surprise` (`SurpriseCorollary.lean`)
- Proposition 1 (`thm:minimax_risk`): `Papers.arxiv_2609_19529.prop_minimax_risk`, `Papers.arxiv_2609_19529.minimaxRisk_ge`, `Papers.arxiv_2609_19529.exists_finiteErgodicMCClass_risk_ge`, `Papers.arxiv_2609_19529.exists_stationaryFiniteErgodicMC_risk_ge` (`MinimaxLowerBound.lean`; fixed-alphabet intermediate bounds `minimaxRisk_blockMarkov_ge`, `exists_blockMarkov_risk_ge`)
- Lemmas for Proposition 1 (`lemma:rate_q`, `lemma:block_MC`, `lemma:probability_bound`): `Papers.arxiv_2609_19529.lemma_rate_q`, `Papers.arxiv_2609_19529.lemma_block_mc` (`BlockMarkovChain.lean`), `Papers.arxiv_2609_19529.lemma_probability_bound` (`CounterProbabilityBound.lean`)
- Corollary 2 & Bounded-Difference Lemma (`corollary:count_surprise_probability`, `lemma:bdd_lemma_surprise_n`): `Papers.arxiv_2609_19529.corollary_count_surprise_probability`, `Papers.arxiv_2609_19529.lemma_bdd_count_surprise` (`CountSurpriseCorollary.lean`)
- Corollary 3 & Bounded-Difference Lemma (`corollary:nearest_surprise`, `lemma:bdd_lemma_ns`): `Papers.arxiv_2609_19529.corollary_nearest_surprise`, `Papers.arxiv_2609_19529.lemma_bdd_ns` (`NearestSurpriseCorollary.lean`)
- Assumption 3 (`assmp:uniform_stability`) & Corollary 4 (`corollary:test_error`): `Papers.arxiv_2609_19529.IsUniformlyStableAlg` (`Defs.lean`), `Papers.arxiv_2609_19529.corollary_test_error` (`TestErrorCorollary.lean`)
- Appendix B Example 1 (`example:1`): `Papers.arxiv_2609_19529.example_good_turing_failure` (`GoodTuringExample.lean`)
