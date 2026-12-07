# A Note on Large Clusters of $E_2$-Numbers (`arXiv:2609.35548`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Genheng Zhao's paper *A note on large clusters of $E_2$-numbers*.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, and theorems in Genheng Zhao, *A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`, `_________.tex`) are formalized without statement discrepancies under the paper's standing hypotheses.

## Source & Attribution

- **Title**: *A note on large clusters of $E_2$-numbers*
- **Author(s)**: Genheng Zhao
- **Copyright**: Copyright © 2026 Genheng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35548 (`arXiv:2609.35548v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All constructions, lemmas, propositions, and theorems from `arXiv:2609.35548` are formalized in `Papers/arxiv_2609_35548/` on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib/NumberTheory/Sieve/SemiprimeSieve/`.

## Module Map

### Shared `SemiprimeSieve` Foundations (`PaperLib`)

| Module | Contents |
|:--- |:--- |
| [`PaperLib/NumberTheory/Sieve/SemiprimeSieve/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/SemiprimeSieve/Defs.lean) | Distinct-prime semiprimes ($E_2$-numbers via `Nat.e2Set 0`), cluster gap liminf $H_\rho(E_2)$, Sono's minorant $\beta_{N,\eta}$, $\mathrm{BV}[\theta, \mathcal{P}]$ and $\mathrm{BV}[\theta, E_2]$, admissible $k$-tuples, $W$-trick modulus and coprime residues |
| [`PaperLib/NumberTheory/Sieve/SemiprimeSieve/Functionals.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/SemiprimeSieve/Functionals.lean) | Simplex $\mathcal{R}_k$, Maynard–Selberg weights, sieve sum $S(N, \rho)$, fibers $A_m, B_{m,\xi}$, and Sono's functionals $I_k, J_k^{(m)}, L_{k,0}^{(m)}, M_{k,0}^{(m)}, \mathcal{E}_{k,\eta}$ |
| [`PaperLib/NumberTheory/Sieve/SemiprimeSieve/MinorantEquidistribution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/SemiprimeSieve/MinorantEquidistribution.lean) | Conductor reduction of $\Delta_\beta(N, \eta; q)$ to primitive-character bilinear sums `bilinearBetaSum`, Siegel--Walfisz small-modulus bounds, and Abelian dyadic prime correction bounds |
| [`PaperLib/NumberTheory/Sieve/SemiprimeSieve/Asymptotics.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/SemiprimeSieve/Asymptotics.lean) | Unconditional prime $\mathrm{BV}[1/2, \mathcal{P}]$ (`bombieri_vinogradov_primes_half`) and Motohashi $E_2$-minorant $\mathrm{BV}[1/2, E_2]$ (`motohashi_bombieri_vinogradov_semiprime_half`), Sono's sieve asymptotic (`sono_sieve_asymptotic`), level-monotone corollaries, and unconditional sharpness/base cases |

### Paper Formalization (`Papers/arxiv_2609_35548/`)

| Module | Paper Section / Result | Main Declarations |
|:--- |:--- |:--- |
| [`OneDimAnsatz.lean`](Papers/arxiv_2609_35548/OneDimAnsatz.lean) | §4, `lem:one-d-asymptotics`, split integral | `IsAnsatzFn`, `slopeR`, `dirichletEnergy`, `massS`, `cutoffTA`, `profileHA`, `weightGA`, `gammaA_eq_integral_exp`, `exists_abs_gammaA_sub_le`, `integralQA_eq_integral_exp`, `exists_abs_integralQA_sub_le`, `meanXA_eq`, `tendsto_meanXA`, `prod_weightGA_sq_simplex_concentration`, `exists_split_integral_profileHA_ge` |
| [`SimplexConcentration.lean`](Papers/arxiv_2609_35548/SimplexConcentration.lean) | §4, `eq:F-product`, `lem:concentration`, `eq:good-region-identity` | `productAnsatz`, `goodRegion`, `goodRegionProdIntegral`, `tendsto_sonoIntegralI_productAnsatz_div`, `eventually_goodRegionProdIntegral_div_approx`, `fiberA_productAnsatz_on_goodRegion`, `fiberB_productAnsatz_on_goodRegion`, `fiberB_sub_fiberA_productAnsatz_on_goodRegion` |
| [`SonoPositivity.lean`](Papers/arxiv_2609_35548/SonoPositivity.lean) | §3, `lem:square`, `eq:square`, continuity in $\theta$ | `tailFiber`, `sonoFunctionalE_eq_square_completion`, `sonoFunctionalE_nonneg`, `continuousAt_sonoFunctionalE_theta` |
| [`SonoCriterion.lean`](Papers/arxiv_2609_35548/SonoCriterion.lean) | §3, `prop:sono-criterion`, `eq:sono-positive` | `exists_delta_sonoFunctionalE_sub_pos`, `exists_cluster_of_sonoSieveSum_pos`, `sono_positivity_criterion`, `clusterGapLimInf_le_tupleDiam_of_sono_pos` |
| [`SonoSmoothing.lean`](Papers/arxiv_2609_35548/SonoSmoothing.lean) | §4, `lem:smoothing` | `tendsto_sonoFunctionalE_of_tendsto_eLpNorm`, `exists_contDiff_interior_sonoApprox`, `exists_contDiff_interior_sonoPositivity`, `exists_contDiff_interior_sonoRatio_gt` |
| [`Variational.lean`](Papers/arxiv_2609_35548/Variational.lean) | §5.1–§5.3, `eq:c-opt`, `lem:variational`, `lem:boundary` | `scaleOptValue`, `isGreatest_scale_quad`, `sharp_variational_w1p`, `dirichlet_neumann_poincare_w1p`, `sharp_variational_extremizer_w1p`, `scaleOptValue_div_sq_lt`, `exists_c2_boundary_layer`, `exists_smooth_scaleOptValue_div_sq_gt` |
| [`PrimeTuple.lean`](Papers/arxiv_2609_35548/PrimeTuple.lean) | §6 explicit prime tuple & Chebyshev diameter | `primeShiftNat`, `primeShiftTuple`, `isAdmissibleTuple_primeShiftTuple`, `nth_prime_le`, `tupleDiam_primeShiftTuple_le` |
| [`ProductTransfer.lean`](Papers/arxiv_2609_35548/ProductTransfer.lean) | §4 `prop:transfer` (`eq:transfer`), §5.1 `eq:ratio-main` | `massS_pos_of_isAnsatzFn`, `productAnsatz_sonoFunctionalE_ge_goodRegion`, `productAnsatz_transfer_ineq`, `exists_smooth_productTransfer`, `exists_smooth_transfer_ratio_ge`, `exists_smooth_transfer_opt_ge` |
| [`MainTheorem.lean`](Papers/arxiv_2609_35548/MainTheorem.lean) | §1 & §6, `thm:main` | `main_theorem_conditional`, `main_theorem_unconditional` |
| [`Papers/arxiv_2609_35548.lean`](Papers/arxiv_2609_35548/) | Root export | Public re-export of all nine modules above |
