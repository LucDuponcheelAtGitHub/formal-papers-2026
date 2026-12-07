# Two nodally bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two nodally bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion problems*
- **Author(s)**: Jie Shen, Zuodong Wang
- **Copyright**: Copyright © 2026 Jie Shen, Zuodong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.13588 (`arXiv:2611.13588v1`, math.NA, cs.NA)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Entrypoint**: `Papers/arxiv_2611_13588.lean`

## Scope

All analytical results from **Sections 2–5** of `arXiv:2611.13588v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Included**: Reaction–diffusion weak formulation, broken polynomial spaces on conforming simplicial meshes, weighted SIPG bilinear form, Step-1 prediction and Step-2 dG-energy / $L^2$ correction schemes, well-posedness, variational inequality and KKT/Lagrange multiplier characterizations, the PDAS solver (Algorithm 1), optimal structure-preserving candidate construction and convergence, Céa-type and optimal a priori energy estimates for the dG-correction scheme, a posteriori reliability, global efficiency, and patchwise local efficiency (for dG, $L^2$, and arbitrary discrete corrections), Aubin–Nitsche dual $L^2$ prediction bound, and optimal a priori $L^2$ and dG-energy bounds for the $L^2$-correction scheme.
- **Out of scope**: Section 6 (numerical experiments, tables, and convergence plots).
- **Non-vacuity**: `Papers/arxiv_2611_13588/Witness.lean` (`exists_nondegenerate_witness`) constructs an explicit heterogeneous, anisotropic 2D two-triangle mesh with mixed nonempty Dirichlet and Neumann boundary facets, a non-constant exact weak solution `u` with `0 ≤ u ≤ 1` and `∫_Ω u = 1/2`, and unique prediction, dG-correction, and $L^2$-correction solutions.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| §2.1–2.2 Problem, SIPG bilinear form, schemes, estimators | `Papers/arxiv_2611_13588/Defs.lean` | `ReactionDiffusionData`, `BrokenDGSpace`, `IsWeakSolution`, `IsPredictionSol`, `IsDGEnergyCorrectionSol`, `IsL2CorrectionSol`, `etaDGSq`, `etaL2Sq` |
| §2.2 Well-posedness, VI & KKT / Lagrange multipliers | `Papers/arxiv_2611_13588/WellPosedness.lean` | `existsUnique_dgEnergyCorrectionSol`, `existsUnique_l2CorrectionSol`, `isDGEnergyCorrectionSol_iff_vi`, `isL2CorrectionSol_iff_vi`, `exists_kkt_admissibleBoundMassSet`, `exists_l2Correction_lagrange_multiplier` |
| §2.3 Practical PDAS solver (Algorithm 1) | `Papers/arxiv_2611_13588/PDAS.lean` | `pdasRun`, `pdas_step_mass_conserving`, `pdas_fixed_point_iff_kkt`, `pdasRun_converged_spec`, `pdas_dg_converged_spec` |
| §3.1 Optimal bound- & mass-preserving candidate | `Papers/arxiv_2611_13588/OptimalCandidate.lean`, `OptimalCandidateLinfty.lean`, `OptimalCandidateConvergence.lean` | `optimalCandidate`, `optimalCandidate_mem_admissibleBoundMassSet`, `exists_optimalCandidate_linfty_approx`, `exists_optimalCandidate_sobolev_approx` |
| §3.2 Coercivity, Céa estimate & dG-correction a priori (`thm_apriori_energy`) | `Papers/arxiv_2611_13588/AprioriEnergy.lean` (+ `AprioriBilinear`, `AprioriNorm`, `AprioriCea`) | `exists_dgBilinear_coercive_bounded`, `lemma_dG_convergence`, `lemma_optimization_convergence`, `thm_apriori_energy` |
| §4 A posteriori estimates for dG & general corrections (`thm_aposteriori`) | `Papers/arxiv_2611_13588/Aposteriori.lean` (+ `Aposteriori*`, `PredictionBestApprox*`) | `cor_arbitrary_correction`, `thm_aposteriori` |
| §5.1 Dual Aubin–Nitsche $L^2$ prediction bound | `Papers/arxiv_2611_13588/L2PredictionBound.lean` (+ `L2DualInterpolant*`) | `l2_error_prediction_le` |
| §5.1–5.2 A priori & a posteriori estimates for $L^2$ correction (`thm_apriori_l2`, `cor_apriori_l2`, `thm_aposteriori_l2`, `cor_other_correction`) | `Papers/arxiv_2611_13588/L2Scheme.lean` | `thm_apriori_l2`, `cor_apriori_l2`, `thm_aposteriori_l2`, `cor_other_correction` |
| Joint non-vacuity witness | `Papers/arxiv_2611_13588/Witness.lean` | `exists_nondegenerate_witness` |
