# Discrepancy and Fisher information (`arXiv:2605.13107`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov and Roman Vershynin, *Discrepancy and Fisher information* (`arXiv:2605.13107`).

## Source & Attribution

- **Title**: *Discrepancy and Fisher information*
- **Author(s)**: Gleb Smirnov, Roman Vershynin
- **Copyright**: Copyright © 2026 Gleb Smirnov, Roman Vershynin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13107 (`arXiv:2605.13107v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, equations, lemmas, theorems, propositions, and corollaries from Sections 1–3 of the source preprint are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Fisher information and online Metropolis algorithm (Sections 1.2–1.3 & 2)**: defines the density probability measure `piMeasure`, Fisher information matrix `fisherInfoMatrix`, quadratic form `fisherQuad`, and causal online Metropolis walk (`metroAcceptProb`, `metroWalkState`, `metroOnlineAcceptVec`, `metroOnlineAcceptSign`); proves deterministic $2K$ confinement (`metroOnline_acceptedSum_mem_two_smul`), step stationarity (`metroStep_invariant_of_symm`), single-step rejection identity (`integral_one_sub_metroAcceptProb_eq`), $L^1$ shift-gradient bound (`integral_abs_sub_le_sqrt_fisherQuad`), and both the randomized and Fubini-derandomized online discrepancy bounds (`theorem_main_online_metropolis`, `theorem_main_deterministic_online`).
- **Information capacity (Section 1.4)**: proves the operator-norm bound `fisherQuad_le_fisherInfoOpNorm_mul_norm_sq`, defines `informationCapacity`, proves existence of admissible smooth densities in $\mathrm{int}(K)$ (`exists_smooth_density_supported_in`), and proves the optimal causal online bound (`exists_online_discard_le_informationCapacity`).
- **Dirichlet eigenvalues and isotropic random walks (Section 1.5)**: computes $\mathcal{I}_{\psi^2}$ and $\mathrm{tr}\,\mathcal{I}_{\psi^2} = 4\int \|\nabla\psi\|^2$ via level-set gradient vanishing, defines the variational first Dirichlet eigenvalue `dirichletFirstEigenvalue` and equates it with the spectral Dirichlet eigenvalue `TauCeti.PDE.firstDirichletEigenvalue` (`dirichletFirstEigenvalue_eq_firstDirichletEigenvalue`), verifies the classical PDE trace identity (`trace_fisherInfoMatrix_eigenfunction_eq_of_pde`), and proves **Corollary 1.2** (`corollary_isotropic_random_walk`) directly in $W_0^{1,2}(K)$ without requiring smooth boundary regularity on $K$.
- **Cube discrepancy (Section 1.6)**: formalizes $K = [-T, T]^d$ (`cube`, `cubeOpenBox`), computes $\lambda_1((-T, T)^d) = \lambda_1([-T, T]^d) = \frac{\pi^2 d}{4T^2}$ (`firstDirichletEigenvalue_cubeOpenBox`, `dirichletFirstEigenvalue_cube`), constructs the first Dirichlet eigenfunction `cubeEigenfunction` (`cubeEigenfunction_satisfies_pde_trace`) and $C^1$ product cosine density `cubeDensity` with $\mathcal{I}_\pi = \frac{\pi^2}{T^2} I_d$ (`fisherInfoMatrix_cubeDensity`), and proves **Corollary 1.3** (`corollary_cube_discrepancy`, `corollary_cube_online_metropolis`) and the $T = 16$ unit-vector $10\%$ discard bound (`corollary_cube_ten_percent`).
- **Combinatorial and probabilistic lower bound (Section 1.7 & Section 3)**: defines $s$-valid subsequences `IsSValid` and `maxSValidLen`, proves starting-point invariance (`maxSValidLen_zero_le_add_abs`), lexicographic optimality of the reflected walk (`reflectedWalkSubseq_is_lex_min_longest`), stationary uniform counts on $[-M, M] \cap \mathbb{Z}$ (`reflectedWalkState_uniform_count`, `reflectedWalk_expected_discards`), and both deterministic and randomized versions of **Proposition 1.4** (`proposition_lower_bound_deterministic`, `proposition_lower_bound_deterministic_of_signs`, `proposition_lower_bound_deterministic_ae`, `proposition_lower_bound_randomized`).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2605_13107.lean`](Papers/arxiv_2605_13107/) | Re-exports all five submodules |
| Sections 1.2–1.4, 2 (Theorem 1.1) | [`MetropolisOnline.lean`](Papers/arxiv_2605_13107/MetropolisOnline.lean) | `piMeasure`, `fisherInfoMatrix`, `fisherQuad`, `fisherInfoOpNorm`, `metroAcceptProb`, `metroOnlineAcceptVec`, `metroStep_invariant_of_symm`, `integral_abs_sub_le_sqrt_fisherQuad`, `theorem_main_online_metropolis`, `theorem_main_deterministic_online` |
| Section 1.4 (Information capacity) | [`InformationCapacity.lean`](Papers/arxiv_2605_13107/InformationCapacity.lean) | `informationCapacity`, `exists_smooth_density_supported_in`, `exists_online_discard_le_informationCapacity` |
| Section 1.5 (Dirichlet eigenvalues, Corollary 1.2) | [`DirichletEigenvalue.lean`](Papers/arxiv_2605_13107/DirichletEigenvalue.lean) | `fisherInfoMatrix_sq_eq`, `trace_fisherInfoMatrix_sq_eq`, `trace_fisherInfoMatrix_sq_eq_of_interior`, `dirichletFirstEigenvalue`, `dirichletFirstEigenvalue_eq_firstDirichletEigenvalue`, `trace_fisherInfoMatrix_eigenfunction_eq_of_pde`, `corollary_isotropic_random_walk`, `nonvacuity_isotropic_random_walk_unitSquare2` |
| Section 1.6 (Cube discrepancy, Corollary 1.3) | [`CubeDiscrepancy.lean`](Papers/arxiv_2605_13107/CubeDiscrepancy.lean) | `cube`, `cubeOpenBox`, `firstDirichletEigenvalue_cubeOpenBox`, `dirichletFirstEigenvalue_cube`, `cubeEigenfunction`, `cubeEigenfunction_satisfies_pde_trace`, `cubeDensity`, `fisherInfoMatrix_cubeDensity`, `corollary_cube_online_metropolis`, `corollary_cube_discrepancy`, `corollary_cube_ten_percent`, `cube_nonvacuity_d2_n2` |
| Sections 1.7, 3 (Proposition 1.4, Lemmas 3.2–3.3) | [`LowerBound.lean`](Papers/arxiv_2605_13107/LowerBound.lean) | `IsSValid`, `maxSValidLen`, `maxSValidLen_zero_le_add_abs`, `reflectedWalkSubseq`, `reflectedWalkSubseq_is_lex_min_longest`, `reflectedWalkState_uniform_count`, `proposition_lower_bound_deterministic`, `proposition_lower_bound_randomized`, `reflectedDiscard_satisfies_hypotheses` |
