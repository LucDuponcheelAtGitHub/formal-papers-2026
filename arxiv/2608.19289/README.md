# Existence of Periodic Solutions for Hamiltonian Inclusion Systems Using Clarke Duality (`arXiv:2608.19289`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the preprint *"Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality"* (`arXiv:2608.19289`).

## Source & Attribution

- **Title**: *Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality*
- **Author(s)**: Stefania M. Demaria, Fernando D. Mazzone
- **Copyright**: Copyright © 2026 Stefania M. Demaria, Fernando D. Mazzone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19289 (`arXiv:2608.19289v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2608.19289` (`SistHamiltoniano.tex`).
- **Scope**: Every compiled definition, lemma, proposition, remark, and theorem in Sections 1–4 of `SistHamiltoniano.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2608_19289`, including the Clarke duality theorem (`teodifacciondual`), the main existence and dual-action minimization theorem (`teominimoacciondual`), and a concrete non-degenerate witness (`teominimoacciondual_quadratic_witness`) showing `u ≠ 0` on a time-dependent convex Hamiltonian system.
- **Carriers**: Built on `Mathlib`, `TauCeti` (convex analysis, Fenchel–Moreau duality, subdifferentials), and `PaperLib` (anisotropic $G$-functions, symplectic $G$-functions, anisotropic Orlicz and periodic Orlicz–Sobolev spaces, duality, weak* compactness, and Clarke variational calculus).

## Module Map

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_19289.lean` | Sections 1–4 | Umbrella module re-exporting all submodules below |
| [`Defs.lean`](Papers/arxiv_2608_19289/Defs.lean) | Sections 1–4 | `PhaseSpace`, `symplecticJ`, `IsSymplecticGFunction`, `IsSemiSymplecticGFunction`, `IsSymplecticBanachSpace`, `IsSymplecticTransformation`, `orliczFiniteSubspace`, `orliczOpenHull`, `CaratheodoryConvexHamiltonian`, `HamiltonianLowerBound`, `HamiltonianUpperBound`, `HamiltonianCoercive`, `hamiltonianConjEReal`, `hamiltonianConj`, `dualAction`, `dualActionEReal`, `perturbedHamiltonian`, `perturbedDualAction`, `IsPeriodicHamiltonianSolution` |
| [`AuxLemmas.lean`](Papers/arxiv_2608_19289/AuxLemmas.lean) | Sections 1–3 | `symplecticQuadBound_of_const_integrableOn`, `exists_symplecticQuadBound`, `exists_symplecticQuadBound_of_delta2`, `exists_symplecticQuadBound_ereal`, `periodicSobolev_norm_equiv`, `quadG_isSymplectic_iff`, `blockDiag_isSymplectic`, `sepSymplecticG_isSymplectic`, `quadG_nFunction_growth`, `symplecticEmbedding_norm_le`, `holder_inner_le`, `anisoOrlicz_isSymplecticBanachSpace`, `prop_cota1`, `aniso_poincare_wirtinger`, `dual_norm_characterization_ruf`, `orliczFiniteSubspace_eq_top_of_delta2` |
| [`DualActionSplit.lean`](Papers/arxiv_2608_19289/DualActionSplit.lean) | Section 3 | `caratheodory_ae_forall_bound_of_forall_ae`, `hamiltonianConj_aestronglyMeasurable_comp`, `integrableOn_of_mem_orliczOpenHull`, `integrableOn_realGConj_of_mem_orliczOpenHull`, `quadAction`, `quadActionDeriv`, `convAction`, `convAction_locallyLipschitz_and_clarkeDirDeriv_le` |
| [`ClarkeDuality.lean`](Papers/arxiv_2608_19289/ClarkeDuality.lean) | Section 3 | `dualAction_locallyLipschitz_and_clarkeSubdiff_subset`, `clarke_duality_critical_point`, `teodifacciondual` |
| [`PerturbedBounds.lean`](Papers/arxiv_2608_19289/PerturbedBounds.lean) | Section 4 (Step 1) | `integrableOn_smul_of_delta2`, `integrableOn_hamiltonian_comp_of_bdd`, `perturbation_step1_bounds` |
| [`PerturbedAction.lean`](Papers/arxiv_2608_19289/PerturbedAction.lean) | Section 4 (Steps 2–4) | `perturbation_step2_minimizer`, `perturbation_step3_uniform_bound`, `perturbation_step4_u_bound` |
| [`MainTheorem.lean`](Papers/arxiv_2608_19289/MainTheorem.lean) | Sections 1 & 4 (Step 5, Final Step) | `teominimoacciondual`, `teominimoacciondual_quadratic_witness` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_19289'
lake exe axioms --module 'Papers.arxiv_2608_19289'
```
