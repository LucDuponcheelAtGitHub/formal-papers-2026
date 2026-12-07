# Lean 4 Formalization of `arXiv:2609.17947`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Geometric View of Adaptive Cross Approximation via Exterior Algebra*
- **Author(s)**: Trevor Loe, Longxiu Huang, Deanna Needell
- **Copyright**: Copyright © 2026 Trevor Loe, Longxiu Huang, Deanna Needell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17947 (`arXiv:2609.17947v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Content & Verification

All mathematical theorems, lemmas, propositions, corollaries, algorithms, and worked algebraic examples in `arXiv:2609.17947` (Sections 2.1–2.6, Section 3, Appendix A, and Appendix B) are formalized in `Papers/arxiv_2609_17947/` inside `namespace Papers.arxiv_2609_17947` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms. Section 4 (`Numerical experiments`) consists of Julia/CUDA empirical studies rather than mathematical theorems, and Appendix A mentions an unproved numerical conjecture on Hadamard maximization (`‖C_Σ(U, V)‖_F^2 ≤ n^2 / γ`) alongside the proved minimum and stationarity theorem (`thm:min_max_weighted_cos_sym`).

## Section-to-Module Mapping

| Source Section | Formalized Results | Lean Module |
|:--- |:--- |:--- |
| Sec 2.1–2.2 (`thm:basic_res_form`, `lem:k_blade_inner_form`) | Weighted inner product, exterior blade inner product, Cauchy–Binet, Hadamard–Gram, Schur complement residual formula & normalized form | [`WeightedExterior.lean`](Papers/arxiv_2609_17947/WeightedExterior.lean) |
| Sec 2.3 (`lem:exterior_lin_dep`, `thm:k_blade_avg_inner`, `thm:k_blade_inner_bound1`, `corr:sig_k_1_bound`, `corr:zero_M_sing_val`, 4×4 Hadamard example) | Leading-coordinate projection dependence, Gaussian random-blade second moments (`Measure.pi` witness), tail spectral bounds, max-norm CUR estimate, exact row/column annihilation & worked example | [`BladeGeometry.lean`](Papers/arxiv_2609_17947/BladeGeometry.lean) |
| Sec 2.4 (`lem:simple_denom_det_bound`, `lem:denom_lower_bound`) | Universal upper bound `\|det S̄\| ≤ 1`, orthonormal equality attainment, Gershgorin lower bound `δ^k ≤ \|det S̄\|`, concrete 2×2 concentration witness | [`PivotDeterminant.lean`](Papers/arxiv_2609_17947/PivotDeterminant.lean) |
| Sec 2.5 (`thm:diag_pivoting_spd`, 4×4 PSD example, `thm:sym_res_trace`) | PSD diagonal Schur preservation, 4×4 Hadamard counterexample (`ε = 2.9`), spectral-decay diagonal dominance condition, trace error bound & tail-sum optimality | [`PositiveSemidefinite.lean`](Papers/arxiv_2609_17947/PositiveSemidefinite.lean) |
| Sec 2.6, Sec 3, App B (`thm:single_iter_cos_bound`, `corr:cur_res_from_cosines`, `eq:rank-one-frobenius-factorization`, `alg:weight_mass_piv`, `alg:l_closest_gpu`) | Rank-one angle/cosine bounds, Frobenius factorization, `ℓ`-nearest-neighbor insertion search invariants, weighted-mass diagonal ACA & PSD/monotonicity invariants | [`RankOneAndAlgorithms.lean`](Papers/arxiv_2609_17947/RankOneAndAlgorithms.lean) |
| App A (`prop:cos-identity-frame`, `prop:avg_cos_hadamard`, `prop:avg_cos_incoh`, `thm:min_max_weighted_cos_sym`, `prop:cosine-sampling-entry`, `corr:cosine-sampling-incoherent`) | Effective spectral dimension, identity/Hadamard/incoherent cosine Frobenius bounds, orthogonal-group stationarity via `exp(t K) H`, cosine-squared pivot sampling PMF & residual bounds | [`WeightedCosineCoherence.lean`](Papers/arxiv_2609_17947/WeightedCosineCoherence.lean) |
| Entrypoint | Umbrella module re-exporting all six formalization modules | [`arxiv-2609.17947.lean`](Papers/arxiv_2609_17947/) |
