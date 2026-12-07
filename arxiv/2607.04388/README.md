# Optimal Online Discrepancy Minimization in Linear Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Ishaq Aden-Ali,
*Optimal Online Discrepancy Minimization in Linear Time* (`arXiv:2607.04388`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2607_04388` and are exported through
the root umbrella module `Papers/arxiv_2607_04388.lean`.

## Source & Attribution

- **Title**: *Optimal Online Discrepancy Minimization in Linear Time*
- **Author(s)**: Ishaq Aden-Ali
- **Copyright**: Copyright © 2026 Ishaq Aden-Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04388 (`arXiv:2607.04388v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2607_04388/Defs.lean`: Canonical probability space `GaussianTripletSpace d T`
  with product probability measure `gaussianTripletMeasure d T` (two independent standard
  Gaussians $\mathcal{N}(0, I_d)$ and $T$ independent $\mathrm{Uniform}(0, 1)$ draws), the
  $\ell_\infty$ norm `linfNorm`, and the unit-cost real-RAM query signature `RealRAMOp` over
  `Cslib.FreeM`.
- `Papers/arxiv_2607_04388/FixedPointWalk.lean`: Transition probabilities `probPlus`,
  `probMinus`, `probZero`, Proposition 5 (`nice_probs`), detailed-balance identities, Markov
  kernels `fracSignKernel` and `gaussianWalkKernel`, and Proposition 4
  (`gaussianWalkKernel_invariant`, `gaussian_markov_chain`).
- `Papers/arxiv_2607_04388/ThreeWayCoupling.lean`: Algorithm 1 (`threeWayCouplingStep`),
  Lemma 6 (`three_way_coupling`, `three_way_coupling_hasLaw`), and the real-RAM implementation
  `threeWayCouplingProg` with its $O(1)$ operation bound (`≤ 60` primitive operations).
- `Papers/arxiv_2607_04388/TripletWalk.lean`: Algorithm 2 (`tripletState`, `tripletSign`,
  `tripletPrefixSum`), online causality (`tripletSign_eq_of_prefix_eq`), Theorem 1
  (`three_gaussians`), and the real-RAM implementation `gaussianTripletWalkProg` with its
  $O(dT)$ operation bound (`≤ 116 * (d * T)` primitive operations for `1 ≤ d, 1 ≤ T`).
- `Papers/arxiv_2607_04388/Discrepancy.lean`: Prefix subspaces `prefixSubspace`, orthogonal
  projection trace identity `sum_norm_sq_starProjection_single`, the `3`-subgaussian MGF bound
  `prefixSum_hasSubgaussianMGF` / `prefixSum_mgf_le`, the dimension-free tail bound
  `prefixSum_linfNorm_tail_bound`, Theorem 2 (`prefix_discrepancy`), Corollary 3
  (`offline_komlos`), and a non-degenerate intended-domain witness
  `headline_nonvacuity_witness`.
- `Papers/arxiv_2607_04388.lean`: Public umbrella module exporting all five submodules.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_04388` |
| :--- | :--- |
| Theorem 1 (`thm:3gaussians`) | `three_gaussians`, `tripletPrefixSum_eq_sum_tripletState`, `tripletState_hasLaw_stdGaussian`, `tripletSign_eq_of_prefix_eq`, `gaussianTripletWalkProg_countQueries_linear` |
| Theorem 2 (`thm:prefix_discrepancy`) | `prefix_discrepancy`, `prefix_discrepancy_sup'` |
| Corollary 3 (`cor:offline_komlos`) | `offline_komlos`, `offlineKomlosSigns`, `offlineKomlosProg` |
| Proposition 4 (`prop:gaussian_markov_chain`) | `gaussian_markov_chain`, `gaussianWalkKernel_invariant`, `gaussianWalkKernel` |
| Proposition 5 (`prop:nice_probs`) | `nice_probs`, `probPlus`, `probMinus`, `probZero` |
| Lemma 6 (`lem:three-way-coupling`) | `three_way_coupling`, `three_way_coupling_hasLaw` |
| Algorithm 1 (`alg:three-way-coupling`) | `threeWayCouplingStep`, `threeWayCouplingProg`, `threeWayCouplingProg_eval_honest`, `threeWayCouplingProg_countQueries_le` |
| Algorithm 2 (`alg:online-gaussian-coupled-coloring`) | `tripletWalkAux`, `tripletState`, `tripletSign`, `tripletPrefixSum`, `gaussianTripletWalkProg`, `gaussianTripletWalkProg_eval_honest` |

## Upstream Reuse

The formalization directly builds on canonical upstream definitions and theorems:

- **`Mathlib`**: `ProbabilityTheory.stdGaussian`, `charFun_stdGaussian`,
  `charFun_map_add_prod_eq_mul`, `charFun_map_smul`, `Measure.ext_of_charFun`,
  `ProbabilityTheory.Kernel.Invariant`, `ProbabilityTheory.HasSubgaussianMGF` (including
  `HasSubgaussianMGF.add` and `HasSubgaussianMGF.measure_ge_le`), `Submodule.starProjection`,
  `OrthonormalBasis.starProjection_eq_sum_rankOne`, `EuclideanSpace`, and `Matrix.mulVec`.
- **`TauCeti`**: `TauCeti.Probability.stdGaussian_eq_withDensity`,
  `TauCeti.Probability.uniformMeasure`, `TauCeti.lintegral_pi_update`, and
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF`.
- **`Cslib`**: `Cslib.FreeM`, `Cslib.FreeM.eval`, and `Cslib.FreeM.countQueries` for
  structural operation-count verification of Algorithms 1 and 2.
- **`CslibFrontier`**: `ProbabilityTheory.stdGaussian_map_inner` for 1D Gaussian marginals
  of `stdGaussian`.

## Computational Model

Running-time bounds ($O(1)$ for Algorithm 1 and $O(dT)$ for Algorithm 2 and Corollary 3) are
formalized using `Cslib.FreeM RealRAMOp`, where `RealRAMOp` models unit-cost real-RAM
primitives (arithmetic, `exp`, `sqrt`, comparisons, Gaussian/uniform sampling). For every
input and sample point $\omega$, evaluating `threeWayCouplingProg` and
`gaussianTripletWalkProg` under the honest real-RAM semantics `RealRAMOp.honest ω` yields
the exact same outputs as the mathematical definitions `threeWayCouplingStep` and
`(tripletSign, tripletPrefixSum)`, while `Cslib.FreeM.countQueries` bounds the structural
operation count by `≤ 60` per coupling step and `≤ 116 * (d * T)` for the full $T$-step
algorithm (`1 ≤ d, 1 ≤ T`).
