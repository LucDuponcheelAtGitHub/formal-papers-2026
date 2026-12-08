# A Formalization of the Mean-Field Derivation of the Vlasov Equation (`arXiv:2607.08986v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the kinetic-theory theorems in Joseph K. Miller,
*A Formalization of the Mean-Field Derivation of the Vlasov Equation*
(`arXiv:2607.08986v2`; source file `PAPER.tex`).

## Source & Attribution

- **Title**: *A Formalization of the Mean-Field Derivation of the Vlasov Equation*
- **Author(s)**: Joseph K. Miller
- **Copyright**: Copyright © 2026 Joseph K. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08986 (`arXiv:2607.08986v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Source version**: `arXiv:2607.08986v2` (`PAPER.tex`, compiled up to
  `\end{document}` at line 1577).
- **Compiled TeX coverage**: Formalizes all kinetic-theory definitions, regularity assumptions,
  propositions, lemmas, theorems, and corollaries in Sections 1.3, 3.1–3.4, and Appendix A,
  including global Cauchy–Lipschitz well-posedness of the $N$-particle Newton ODE system
  (`newtonSystem_wellPosedness`), exact weak Vlasov evolution of the $N$-particle empirical measure
  under `AssW`, dual and primal Wasserstein-1 metrics and Kantorovich–Rubinstein duality
  (`wasserstein1_eq_coupling`), Dobrushin stability (`dobrushinOn`, `dobrushin`), global forward
  well-posedness at arbitrary gradient Lipschitz constant $L \ge 0$ (`vlasovWellPosedness`) and
  per-window uniqueness (`vlasovWellPosedness_uniqueness`), the mean-field limit from initial
  particle data (`meanFieldLimit`, `meanFieldLimit_exists`, `meanFieldLimit_nonvacuous`), and the
  short-window superposition principle under `AssW2` (`weak_isLagrangianVlasovSolutionOn`).
- **Meta-methodological definitions in Section 2**: Section 2 (Definitions 2.1 and 2.2) defines
  informal evaluation criteria (*win condition* and *self-contained layer*) describing Lean
  proof-assistant development workflows rather than kinetic-theory statements; those
  meta-methodological definitions are outside the kinetic-theory formalization scope.
- **Hypothesis generalizations**: Four statements strictly generalize Appendix A by dropping
  redundant or extra hypotheses:
  - [`dobrushinOn`](Papers/arxiv_2607_08986/DobrushinStability.lean) requires only `LipschitzWith L gradW` without needing
    `gradW = gradient W` or evenness of $W$.
  - [`dobrushin`](Papers/arxiv_2607_08986/DobrushinStability.lean) derives the Lipschitz constant `L` directly from
    `[AssW W]` via `AssW.exists_lipschitzWith_gradient`, omitting the redundant caller-supplied
    `L` and `hL` binders (matching Theorem 1.5 verbatim).
  - [`vlasovWellPosedness_uniqueness`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) likewise derives `L` directly from
    `[AssW W]`, omitting `L`, `hL`, `(0 : ℝ) < L`, and the redundant initial moment binder `hf₀`
    (already implied by `hf_mom 0`), holding for all $L \ge 0$.
  - [`meanFieldLimit`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) and [`meanFieldLimit_exists`](Papers/arxiv_2607_08986/MeanFieldLimit.lean)
    derive `L` directly from `[AssW W]`, discharge the $N$-particle Newton ODE solution hypothesis
    from initial particle data $(x_0^N, v_0^N)$ via
    [`isNewtonSolution_newtonFlow_of_assW`](Papers/arxiv_2607_08986/NewtonFlow.lean), weaken `hf_sol` from global
    `IsLagrangianVlasovSolution` to windowed `IsLagrangianVlasovSolutionOn`, and discharge the
    uniform Dobrushin estimate internally at rate $C = 2\max(1, L)$ via
    [`dobrushinOn`](Papers/arxiv_2607_08986/DobrushinStability.lean) (while
    [`meanFieldLimit_of_dobrushinStabilityEstimate`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) preserves the conditional
    corollary interface for general rate `C` and
    [`meanFieldLimit_of_isNewtonSolution`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) /
    [`dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution`](Papers/arxiv_2607_08986/MeanFieldLimit.lean)
    preserve the arbitrary-solution interface).

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2607_08986.lean`](Papers/arxiv_2607_08986/).

| Source section & label | Content | Formal declarations & modules |
| :--- | :--- | :--- |
| Section 1.3 (`line 317`) | Physical space $\mathbb{R}^d$, phase space $\mathbb{R}^d \times \mathbb{R}^d$, and $\mathcal{P}_1$ finite first moment | [`PhysSpace`](Papers/arxiv_2607_08986/Defs.lean), [`PhaseSpace`](Papers/arxiv_2607_08986/Defs.lean), [`HasFiniteFirstMoment`](Papers/arxiv_2607_08986/Defs.lean), [`hasFiniteFirstMoment_iff_hasFiniteMoment_one`](Papers/arxiv_2607_08986/Defs.lean) |
| Section 1.3 (Assumptions 1 and 2), Section 3.4 (`lines 965–971`) | $C^{1,1}$ and $C^2$ even potential regularity classes and quadratic potential instantiation | [`AssW`](Papers/arxiv_2607_08986/Defs.lean), [`AssW2`](Papers/arxiv_2607_08986/Defs.lean), [`AssW.gradient_neg`](Papers/arxiv_2607_08986/Defs.lean), [`AssW.gradient_zero`](Papers/arxiv_2607_08986/Defs.lean), [`quadPotential`](Papers/arxiv_2607_08986/Defs.lean), [`instAssWQuadPotential`](Papers/arxiv_2607_08986/Defs.lean), [`instAssW2QuadPotential`](Papers/arxiv_2607_08986/Defs.lean) |
| Section 1.3 (Definition 1.1), Section 3.1 (`lines 784–791`), Appendix A (`lines 1236–1242`) | Spatial marginal, force convolution, weak evolution equation, and weak Vlasov solutions | [`spatialMarginal`](Papers/arxiv_2607_08986/Defs.lean), [`convolveFunctionMeasure`](Papers/arxiv_2607_08986/Defs.lean), [`vlasovField`](Papers/arxiv_2607_08986/Defs.lean), [`WeakEvolutionEq`](Papers/arxiv_2607_08986/Defs.lean), [`WeakEvolutionEqOn`](Papers/arxiv_2607_08986/Defs.lean), [`IsVlasovSolution`](Papers/arxiv_2607_08986/Defs.lean), [`IsVlasovSolutionOn`](Papers/arxiv_2607_08986/Defs.lean) |
| Section 1.3 (Definition 1.2), Appendix A (`lines 1248–1255`) | Characteristic flows and Lagrangian Vlasov solutions | [`IsCharacteristicFlow`](Papers/arxiv_2607_08986/Defs.lean), [`IsCharacteristicFlowOn`](Papers/arxiv_2607_08986/Defs.lean), [`IsLagrangianVlasovSolution`](Papers/arxiv_2607_08986/Defs.lean), [`IsLagrangianVlasovSolutionOn`](Papers/arxiv_2607_08986/Defs.lean) |
| Section 3.1 (`lines 754–806`) | $N$-particle Newton system, Hamiltonian conservation, empirical measure, diagonal remainder, and exact weak Vlasov evolution | [`IsNewtonSolution`](Papers/arxiv_2607_08986/Defs.lean), [`newtonHamiltonian`](Papers/arxiv_2607_08986/Defs.lean), [`empiricalMeasure`](Papers/arxiv_2607_08986/Defs.lean), [`empiricalMeasureCurve`](Papers/arxiv_2607_08986/Defs.lean), [`empiricalDiagonalRemainder`](Papers/arxiv_2607_08986/Defs.lean), [`exists_nonzero_contDiff_top_hasCompactSupport`](Papers/arxiv_2607_08986/NewtonEvolution.lean), [`hasDerivAt_newtonHamiltonian_eq_zero`](Papers/arxiv_2607_08986/NewtonEvolution.lean), [`weakEvolutionEmpiricalMeasure`](Papers/arxiv_2607_08986/NewtonEvolution.lean), [`empiricalMeasureSolvesVlasov`](Papers/arxiv_2607_08986/NewtonEvolution.lean) |
| Section 1.3 (Equation (1)), Section 3.1 (`lines 754–778`) | Global Cauchy–Lipschitz well-posedness of the $N$-particle Newton ODE system, constructed Newton flow, Hamiltonian conservation, and empirical weak Vlasov evolution | [`NewtonPhaseSpace`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonVectorField`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`lipschitzWith_newtonVectorField`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonFlow`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonX`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonV`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`isNewtonSolution_newtonFlow`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`isNewtonSolution_newtonFlow_of_assW`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`eq_newtonFlow_of_isNewtonSolution`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`existsUnique_isNewtonSolution`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonSystem_wellPosedness`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonEmpiricalMeasureCurve`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`hasDerivAt_newtonHamiltonian_newtonFlow`](Papers/arxiv_2607_08986/NewtonFlow.lean), [`newtonEmpiricalMeasureCurve_solvesVlasov`](Papers/arxiv_2607_08986/NewtonFlow.lean) |
| Section 1.3 (Definition 1.4), Section 2.1 (Table 1), Section 3.2 | Couplings, dual and primal Wasserstein-1 distances, truncated cost $\overline{W}$, and pseudometric/Lipschitz properties | [`IsCoupling`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wassersteinCost`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wasserstein1`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wassersteinBar`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wassersteinCost_coupling`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wasserstein1_coupling`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wasserstein1_triangle`](Papers/arxiv_2607_08986/OptimalTransport.lean), [`wasserstein1_lipschitz`](Papers/arxiv_2607_08986/OptimalTransport.lean) |
| Section 1.3 (Definition 1.4), Section 2.1 (Table 1), Section 3.2 | Measure-gluing triangle inequality, weak duality, finite-support duality, strong Kantorovich–Rubinstein duality, and pushforward estimates | [`wassersteinCost_coupling_triangle`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wasserstein1_le_wasserstein1_coupling`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`finiteRange_transportation_dual`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wassersteinCost_coupling_le_dual_of_finiteRange`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wasserstein1_eq_coupling`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wasserstein1_eq_zero_iff`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wasserstein1_pushforward_le_iInf`](Papers/arxiv_2607_08986/KantorovichDuality.lean), [`wasserstein1_dirac_dirac`](Papers/arxiv_2607_08986/KantorovichDuality.lean) |
| Section 1.3 (Definition 1.2), Section 3.3 (`lines 870–876`) | Global characteristic flow, Lipschitz and moment propagation bounds, pushforward weak/Lagrangian theorem, and empirical Lagrangian solution | [`charFlow`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`charX`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`charV`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`dist_of_isCharacteristicFlowOn_le`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`hasFiniteFirstMoment_map_of_isCharacteristicFlowOn`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`isLagrangianVlasovSolution_empiricalMeasureCurve`](Papers/arxiv_2607_08986/CharacteristicFlow.lean), [`isLagrangianVlasovSolution_newtonEmpiricalMeasureCurve`](Papers/arxiv_2607_08986/CharacteristicFlow.lean) |
| Section 1.3 (Theorem 1.5), Section 3.3 (`lines 900–934`), Appendix A (`lines 1281–1294`) | Mild trajectory difference bound, integral Grönwall estimate, and windowed/global Dobrushin stability | [`flow_difference_mild_bound`](Papers/arxiv_2607_08986/DobrushinStability.lean), [`gronwall_mild_le`](Papers/arxiv_2607_08986/DobrushinStability.lean), [`dobrushinOn`](Papers/arxiv_2607_08986/DobrushinStability.lean), [`dobrushin`](Papers/arxiv_2607_08986/DobrushinStability.lean), [`dobrushin_uniform`](Papers/arxiv_2607_08986/DobrushinStability.lean) |
| Section 1.3 (Theorem 1.3), Section 3.3 (`lines 878–897`), Appendix A (`lines 1259–1278`) | Global forward well-posedness for arbitrary $L \ge 0$, per-window uniqueness, and $L = 2$ quadratic instantiation | [`vlasovWellPosedness`](Papers/arxiv_2607_08986/WellPosedness.lean), [`vlasovWellPosedness_uniqueness`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`vlasovWellPosedness_at_L_eq_two`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) |
| Section 1.3 (Corollary 1.6), Section 3.3 (`lines 935–942`), Appendix A (`lines 1298–1313`) | Moment propagation, Dobrushin stability estimate predicate, discharged mean-field limit from initial particle data, and non-vacuity witness | [`hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`DobrushinStabilityEstimate`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`dobrushinStabilityEstimate_empiricalMeasureCurve`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`meanFieldLimit_of_dobrushinStabilityEstimate`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`meanFieldLimit_of_isNewtonSolution`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`meanFieldLimit`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`meanFieldLimit_exists`](Papers/arxiv_2607_08986/MeanFieldLimit.lean), [`meanFieldLimit_nonvacuous`](Papers/arxiv_2607_08986/MeanFieldLimit.lean) |
| Section 1.3 (Theorem 1.7), Section 3.4, Appendix A (`lines 1316–1338`) | Short-window buffer, two-parameter flow, linearized variational equation, Dyson propagator, mollification to $C^1_c$, diagonal chain rule, superposition theorem, and non-vacuity witness | [`LocalSmallness_PL_buffer`](Papers/arxiv_2607_08986/TwoParamFlow.lean), [`twoParamFlow`](Papers/arxiv_2607_08986/TwoParamFlow.lean), [`norm_twoParamFlow_le_of_localSmallness`](Papers/arxiv_2607_08986/TwoParamFlow.lean), [`clampedVlasovFDeriv`](Papers/arxiv_2607_08986/VariationalEquation.lean), [`fundamentalMatrix`](Papers/arxiv_2607_08986/VariationalEquation.lean), [`charFlow_hasFDerivAt_in_initialPoint`](Papers/arxiv_2607_08986/VariationalEquation.lean), [`charFlow_hasDerivAt_in_initialTime`](Papers/arxiv_2607_08986/VariationalEquation.lean), [`charFlow_inverse_joint_contDiff`](Papers/arxiv_2607_08986/VariationalEquation.lean), [`transportedTestFunction`](Papers/arxiv_2607_08986/Superposition.lean), [`transport_identity`](Papers/arxiv_2607_08986/Superposition.lean), [`weakEvolutionEqOn_of_contDiff_one`](Papers/arxiv_2607_08986/Superposition.lean), [`diagonal_chain_rule`](Papers/arxiv_2607_08986/Superposition.lean), [`dual_transport_uniqueness`](Papers/arxiv_2607_08986/Superposition.lean), [`weak_isLagrangianVlasovSolutionOn`](Papers/arxiv_2607_08986/Superposition.lean), [`weak_isLagrangianVlasovSolutionOn_nonvacuous`](Papers/arxiv_2607_08986/Superposition.lean) |

## Related formalizations

- **Companion Lean formalization (Joseph K. Miller)** ([https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization](https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization)) — Original Lean formalization referenced in arXiv:2607.08986; this Lean 4 package is an independent AI-generated formalization from the paper.
