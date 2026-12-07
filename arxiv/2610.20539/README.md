# Formalization of `arXiv:2610.20539`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Damilola Fasiku and Wentao Tang, *"A Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization"* (`arXiv:2610.20539`).

All definitions, intermediate constructions, lemmas, propositions, theorems, appendix procedures, and non-vacuity witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Formalization Notes

Source: Damilola Fasiku and Wentao Tang, *"A Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization"*, `arXiv:2610.20539` (`main.tex`).

- **Deterministic curvature bound for sample-dependent models (`ProbabilisticValidity.lean`, Theorem 1)**: In `main.tex` (Section 4.1, Eq. (34) and Theorem 1, `main.tex:1017-1024, 1271-1318`), the residual gradient Lipschitz constant $H = L + \|\nabla^2 m\|_2$, the fill-distance threshold $h_\omega = 2\omega / [H(\Gamma_0^2 + 1)]$, and the resulting failure probability bound $\delta(\omega, N_s)$ are treated as deterministic constants even though the fitted convex quadratic underestimator $m$ depends on the random coupling samples $\xi$. In `probabilistic_formulation_two_validity`, this implicit deterministic-$H$ assumption is made explicit via `hm_bound : ∀ ξ : Ω, L + (m ξ).hessianOpNorm ≤ H`, ensuring `hOmega H Γ₀ ω` bounds the sample-dependent threshold `hOmega (L + (m ξ).hessianOpNorm) Γ₀ ω`. The paper's implicit assumption that coupling dimension $d_{s_k} \ge 1$ is not needed in the formalization and is omitted from `probabilistic_formulation_two_validity`.

## Source & Attribution

- **Title**: *A Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization*
- **Author(s)**: Damilola Fasiku, Wentao Tang
- **Copyright**: Copyright © 2026 Damilola Fasiku, Wentao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20539 (`arXiv:2610.20539v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Verified scope**: Every compiled mathematical formulation, assumption, lemma, proposition, theorem, algorithm state transition, appendix pruning/bound argument, and benchmark objective structure in `main.tex` is formalized in `namespace Papers.arxiv_2610_20539` on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace`, `Metric.fillDistance`, `TauCeti.HasLipschitzGrad`, `MeasureTheory.Measure`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, `Filter.Tendsto`, `WithTop`/`WithBot`).
- **Numerical experiments**: Empirical solver runtimes, plots (Figures 4–5), and numerical tables reported in Section 5 are computational experiments rather than mathematical theorems; the underlying mathematical formulations of the Section 3.1 three-block problem, CUTEst benchmark functions (Appendix C, Table 2), and Section 5.2 NLME--ODE and kinetic ODE parameter-estimation objectives are formalized in `Examples.lean`.
- **Formalization notes**: See `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_20539/Defs.lean` | Hypercube box domains, partially separable objectives, separable convex quadratic models, Formulations 1–2, and sample geometry (`B^raw`, `d_N`, `α_i`, `κ_i`, `κ`, `GeomAccepted`). |
| `Papers/arxiv_2610_20539/ResidualBounds.lean` | Local `C^{1,1}` smoothness (`HasLipschitzGradOn`), $C^{1,1}$ Taylor descent bound, Lemma 1, Proposition 1, and Lemma 2. |
| `Papers/arxiv_2610_20539/ProbabilisticValidity.lean` | Product fill-distance identity $h^2 = h_X^2 + h_S^2$, sub-hypercube covering union bound, and Theorem 1. |
| `Papers/arxiv_2610_20539/LowerBounding.lean` | Closed-form 1D/box quadratic minimization, private-variable elimination, partition-combination equivalence, Proposition 2, and Appendix A dominance pruning and auxiliary branch-and-bound bounds. |
| `Papers/arxiv_2610_20539/DomainRefinement.lean` | Longest-interval coordinate bisection diameter decay (Assumption 2) and private/local domain refinement (Proposition 3). |
| `Papers/arxiv_2610_20539/BranchAndBound.lean` | Algorithm 2 state machine (`OuterNode`, `AlgoState`, `AlgoStepData`, `ValidAlgoTrace`), prefix-free active-tree invariants, and lower/upper bound invariants. |
| `Papers/arxiv_2610_20539/Convergence.lean` | Assumptions 2–4 and Theorem 2 (global convergence of `LB^*`, `UB^*`, optimality gap, finite termination for `ε > 0`, and `ε`-global optimality). |
| `Papers/arxiv_2610_20539/ConvergenceWitness.lean` | Concrete non-degenerate joint non-vacuity witness (`nonvacuity_convergence`) for Theorem 2. |
| `Papers/arxiv_2610_20539/Examples.lean` | Section 3.1 three-block example, CUTEst benchmarks (`ARWHEAD`, `LIARWHD`, `NONDIA`, `EG2`), Section 5.2 NLME--ODE and kinetic ODE objectives, and joint non-vacuity witnesses for Section 4.1 and Proposition 2. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2610_20539` |
|:--- |:--- |
| Section 1.2 / 3.1 | `PartiallySeparableObj`, `PartiallySeparableObj.eval`, `boxSet`, `boxProd` (`Defs.lean`) |
| Algorithm 1 | Conceptual spatial branch-and-bound baseline instantiated and generalized by Algorithm 2 (`BranchAndBound.lean`) |
| Section 2.2 / 3.2 | `SeparableQuadModel`, `SeparableQuadModel.convexOn_eval`, `UnderestimatesOn`, `ddcuResidualSum`, `ddcuResidualSum_nonneg`, `exists_underestimatesOn_separableQuadModel` (`Defs.lean`) |
| Formulation 1 | `formulationOneLB`, `reducedPartitionFn_formulationOneLB` (`Defs.lean`, `LowerBounding.lean`) |
| Formulation 2 | `residual`, `safetyFactor`, `formulationTwoLB`, `rawResidualSlope`, `maxNeighborDist`, `dirAlignment`, `dirAmplification`, `maxDirAmplification`, `GeomAccepted` (`Defs.lean`) |
| Section 3.2 (Eq. (23)–(29)) | `quad1DMinimizer`, `isMinOn_quad1DMinimizer`, `separableQuadBoxMin`, `reducedModel`, `reducedPartitionFn_eq_reducedModel`, `nodeLowerBound_eq_partition_combination_quad` (`LowerBounding.lean`) |
| Assumption 1 | `HasLipschitzGradOn`, `residual_hasLipschitzGradOn` (`ResidualBounds.lean`) |
| Lemma 1 (Appendix B.1) | `sample_gradient_bound`, `sampled_residual_bound` (`ResidualBounds.lean`) |
| Proposition 1 | `deterministic_validity_cond_iff`, `formulationTwo_deterministic_valid` (`ResidualBounds.lean`) |
| Lemma 2 (Appendix B.2) | `hOmega`, `sufficient_fill_distance_valid` (`ResidualBounds.lean`) |
| Section 4.1 (coverage union bound) | `fillDistance_boxProd_sq`, `jOmega`, `deltaBound`, `coverage_failure_prob_le` (`ProbabilisticValidity.lean`) |
| Theorem 1 (Appendix B.3) | `probabilistic_formulation_two_validity` (`ProbabilisticValidity.lean`) |
| Proposition 2 | `blockEnvelope_le_blockFun`, `reduced_lb_validity`, `reduced_lb_validity_sInf`, `reduced_lb_validity_of_continuousOn`, `reduced_lb_validity_quad` (`LowerBounding.lean`) |
| Assumption 2 | `LongestBisectionSeq`, `longest_bisection_diam_tendsto_zero`, `ExhaustiveBranching`, `exhaustiveBranching_of_longestCoord` (`DomainRefinement.lean`, `Convergence.lean`) |
| Proposition 3 | `partitionResolution`, `tendsto_partitionResolution_atTop`, `private_diameter_decay`, `local_domain_diameter_decay`, `local_domain_diameter_decay_of_longestBisection` (`DomainRefinement.lean`) |
| Algorithm 2 | `OuterNode`, `AlgoState`, `AlgoStepData`, `ValidAlgoTrace`, `global_minimizer_dichotomy`, `lbStar_le_globalMinVal_of_not_terminated` (`BranchAndBound.lean`) |
| Assumptions 3–4 | `ExhaustiveNodeRefinement`, `LBConsistency` (`Convergence.lean`) |
| Theorem 2 | `epsilon_global_optimality`, `global_convergence`, `finite_termination_of_pos_tol` (`Convergence.lean`) |
| Appendix A | `dominance_of_min_nonneg`, `nodeLowerBound_erase_of_min_nonneg`, `auxBBBound_le_completion`, `auxBB_prune`, `auxBB_prune_of_best_evaluated`, `auxBBBound_le_completion_quad`, `auxBB_prune_of_best_evaluated_quad` (`LowerBounding.lean`) |
| Section 3.1, Section 5 & Appendix C (Eq. (8), Table 2) | `threeBlockExample`, `arwheadObj`, `arwheadObj_convex`, `liarwhdObj`, `liarwhdObj_min_at_ones`, `nondiaObj`, `nondiaObj_min_at_ones`, `eg2Obj`, `nlmeCompartmentSol`, `nlmeObj`, `kineticOdeRHS`, `kineticObj` (`Examples.lean`) |
| Joint non-vacuity witnesses | `witness_sample_gradient_bound`, `witness_sampled_residual_bound`, `witness_reduced_lb_validity`, `witness_geomAccepted`, `witness_probabilistic_formulation_two_validity` (`Examples.lean`), `nonvacuity_convergence` (`ConvergenceWitness.lean`) |
