# Formalization of `arXiv:2610.30300`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, algorithms, and proofs from:

> Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly solvable differential inclusions"* (`arXiv:2610.30300`, `arXiv math.OC`, October 2026).

All declarations live in `namespace Papers.arxiv_2610_30300` and are exported through [`Papers/arxiv_2610_30300.lean`](Papers/arxiv_2610_30300/).

## Formalization Notes

Statement discrepancies noted while formalizing `sections/A_appendix_definitions.tex` (`arXiv:2610.30300`, Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon). Each item below is backed by a compiling counterexample on canonical Euclidean-space carriers satisfying all standing assumptions of the paper, together with the repaired characterization used throughout the formalization.

1. **Sequential lower semicontinuity restricted to $\mathrm{dom}\, f$ (`sections/A_appendix_definitions.tex`, lines 33–35 vs. `\label{def:char_fun}`, line 78).**
   - *Source wording*: Definition `def:lsc_f` defines a proper function $f \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ to be lower semicontinuous if it is sequentially lower semicontinuous at every $\boldsymbol{x} \in \mathrm{dom}\, f$ rather than at every $\boldsymbol{x} \in \mathbb{R}^n$.
   - *Counterexample*: Under the $\mathrm{dom}\, f$-restricted condition, the characteristic indicator $\chi_U$ of the open interval $U = (0, 1) \subset \mathbb{R}^1$ is proper, convex, and lower semicontinuous at every point of $\mathrm{dom}\,\chi_U = (0, 1)$, yet fails global lower semicontinuity at $0 \notin (0, 1)$ (contradicting `\label{def:char_fun}` line 78, which states that $\chi_C \in \Gamma_0(\mathbb{R}^n)$ if and only if $C$ is closed and convex).
   - *Formalized counterexample & repair*: [`not_lowerSemicontinuous_erealIndicator_openInterval`](Papers/arxiv_2610_30300/AppendixBackground.lean) proves `TauCeti.IsProper f ∧ (∀ x ∈ effDom f, LowerSemicontinuousAt f x) ∧ ¬ LowerSemicontinuous f` for $f = \chi_{(0, 1)}$; global lower semicontinuity over all $\boldsymbol{x} \in \mathbb{R}^n$ (`LowerSemicontinuous f`) is characterized sequentially in [`lowerSemicontinuous_iff_seq`](Papers/arxiv_2610_30300/AppendixBackground.lean).

2. **Omission of monotonicity on extending mappings in maximal monotonicity (`sections/A_appendix_definitions.tex`, line 70).**
   - *Source wording*: Definition `def:mmm` states that a monotone set-valued mapping $F$ is maximal if "no other set-valued mapping strictly contains the graph of $F$", omitting the requirement that the extending mapping also be monotone. Without the monotonicity condition on extensions, no proper monotone mapping (including $\partial f$ for $f \in \Gamma_0(\mathbb{R}^n)$) can satisfy maximality, conflicting with the succeeding sentence citing Rockafellar–Wets Theorem 12.17.
   - *Counterexample*: On $\mathbb{R}^1$, the convex quadratic potential $f(\boldsymbol{x}) = \frac{1}{2}\|\boldsymbol{x}\|_2^2$ lies in $\Gamma_0(\mathbb{R}^1)$ with maximal monotone subdifferential $\partial f$, yet the constant set-valued mapping $G(\boldsymbol{x}) = \mathbb{R}^1$ strictly extends $\mathrm{graph}(\partial f)$ while failing monotonicity.
   - *Formalized counterexample & repair*: [`exists_inGamma0_subdifferential_strict_nonmonotone_extension`](Papers/arxiv_2610_30300/Defs.lean) constructs $(f, G)$ witnessing `VariationalAnalysis.InGamma0 f`, `MonotoneOperator.IsMaximalMonotone ∂f`, `graph(∂f) ⊂ graph(G)`, and `¬ MonotoneOperator.IsSetMonotone G`; maximality with respect to monotone extensions is formalized in [`isMaximalMonotone_iff_no_strict_monotone_extension`](Papers/arxiv_2610_30300/AppendixBackground.lean).

## Source & Attribution

- **Title**: *Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly solvable differential inclusions*
- **Author(s)**: Gabriel P. Langlois, Akwum Onwunta, Jérôme Darbon
- **Copyright**: Copyright © 2026 Gabriel P. Langlois, Akwum Onwunta, Jérôme Darbon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30300 (`arXiv:2610.30300v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope vs. non-theorem numerical benchmarks**: All mathematical definitions, lemmas, propositions, theorems, remarks, and algorithms in Sections 1–5, Appendices A–B, and the optimization formulations of Section 6 (`sections/4_numerics.tex`: `eq:limiter_qp`, `eq:oc_discrete`, `eq:oc_reduced`) are formalized. Empirical MATLAB/Gurobi/MOSEK/HiGHS solver timing and residual tables (`tab:num_synth`, `tab:num_dg`, `tab:num_oc3d`, `tab:num_oc3d_acc`, `tab:num_oc2d`, `tab:num_oc2d_acc`), synthetic grid parameters (`eq:synthetic_data`), optimality residual formulas (`eq:oc_residuals`), and the continuous/semidiscrete PDE models prior to algebraic discretization (`eq:fokker_planck`, `eq:fokker_planck_exact`, `eq:oc_continuous`) in Section 6 are non-theorem numerical experiments outside the formal Lean theorem scope.
- **Minor notation note**: In `sections/A_appendix_definitions.tex` (`\label{def:subgrad}` item (ii), line 58), the preamble introduces an unused function $f \in \Gamma_0(\mathbb{R}^n)$; `inGamma0_comp_matrix_of_range_inter_ri_nonempty` and `subdifferential_comp_matrix_eq_of_range_inter_ri_nonempty` omit that unused hypothesis. Two further definitional discrepancies in Appendix A are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2610_30300`)

| Module | Source Coverage | Key Contents |
|:--- |:--- |:--- |
| [`AppendixBackground.lean`](Papers/arxiv_2610_30300/AppendixBackground.lean) | Appendix A | Convex/polyhedral cones, `Γ₀(ℝⁿ)`, Rockafellar differentiability, relative-interior subdifferential rules, maximal monotonicity, projection & normal/tangent cones |
| [`Defs.lean`](Papers/arxiv_2610_30300/Defs.lean) | Sections 1–2 (`2_preliminaries.tex`), App. A | QP setup (`qpPolyhedron`, `quadFun`, `qpPotential`), KKT & attainment (`exists_isQPOptimal_iff_no_recession_ray`), Moreau decomposition, `thm_msp`, uniqueness |
| [`NNLSDirection.lean`](Papers/arxiv_2610_30300/NNLSDirection.lean) | Section 2.4–2.5, §3.1, §5.1, App. B.2.1 | NNLS optimality (`IsLINNLSSolution`), `nullProj`, `compressedHessian`, KKT, `(SCC)`, `grazingSet`, `deltaFeas`, `msdStep`, cone lemmas |
| [`ExactPolyhedralAlg.lean`](Papers/arxiv_2610_30300/ExactPolyhedralAlg.lean) | Algorithm 1, §4.3, §6.1 | Exact trajectory & `≤ 2^m - 1` termination for `Q = t I`, KKT/unboundedness (`thm_finite_tI`), positivity-preserving limiter QP (`eq:limiter_qp`) |
| [`LocalPropagator.lean`](Papers/arxiv_2610_30300/LocalPropagator.lean) | Section 3.1–3.2 (`3_main-results_I.tex`) | `prop_descent_direction`, `lem_active_set`, `prop_evolution_rule`, matrix-exponential propagator `expNegNullProjQ` & `candidateCurve` |
| [`LocalDynamics.lean`](Papers/arxiv_2610_30300/LocalDynamics.lean) | Section 3.2–3.4 (`3_main-results_I.tex`) | Local `(SCC)` solution (`thm_local_solution`), continuation jump (`prop_continuation`), closed-form `Q = t I` breakpoint (`deltaTI`) |
| [`GrazingStage.lean`](Papers/arxiv_2610_30300/GrazingStage.lean) | Appendix B.1 | Grazing-constraint stage recursion (`grazingCommit`, `grazingDrop`), stabilization, Final-Set Identity (`lem_final_set`) |
| [`GrazingPiece.lean`](Papers/arxiv_2610_30300/GrazingPiece.lean) | Section 3.5, App. B.1 | Candidate normal part (`grazingNormalPart`), breakpoint times (`grazingTauStar`), multipliers & series expansions |
| [`GrazingBounds.lean`](Papers/arxiv_2610_30300/GrazingBounds.lean) | Appendix B.1 | Active-piece constraint signs (`eq_active_piece`), small-time multiplier positivity, `0 < grazingTauStar` |
| [`GrazingLocal.lean`](Papers/arxiv_2610_30300/GrazingLocal.lean) | Section 3.5, App. B.1 | Local solution without `(SCC)` (`thm_scc_local`), reduction to `thm:local_solution` under `(SCC)` (`scc_local_reduces_to_scc`) |
| [`GlobalPiece.lean`](Papers/arxiv_2610_30300/GlobalPiece.lean) | Section 4.1 (`3_main-results_II.tex`), App. B.2.2 | Global piecewise iteration (`globalX`, `globalTau`, `eq_global_solution`), piece dynamics & event dichotomy (`lem_pieces_flow`) |
| [`GlobalEvents.lean`](Papers/arxiv_2610_30300/GlobalEvents.lean) | Appendix B.2.2 | Enter/leave event tags (`EventTag`), tail event selection (`exists_tail_event_selection`), event-exclusion lemma (`lem_events_flow`) |
| [`AsymptoticDirection.lean`](Papers/arxiv_2610_30300/AsymptoticDirection.lean) | Appendix B.2.3 | Limit direction `limitDir` (`d^s`), shifted problem `(C₀, f₀, V₀)`, `lem_ds`, asymptotic convergence (`prop_limit_direction`) |
| [`SharedTail.lean`](Papers/arxiv_2610_30300/SharedTail.lean) | Appendix B.2.1 | Continuous driven-integral bound (`lem_driven_shared`), alignment (`lem_alignment_shared`), sign dichotomy (`lem_sign_shared`) |
| [`NoFiniteAccumulation.lean`](Papers/arxiv_2610_30300/NoFiniteAccumulation.lean) | Appendix B.2.4 | Limit velocity (`lem_limit_velocity_flow`), deviation (`lem_deviation_flow`), exclusion of finite accumulation (`prop_no_finite_accum`) |
| [`DirectionFlow.lean`](Papers/arxiv_2610_30300/DirectionFlow.lean) | Appendix B.2.5 | Subspace projection `projWKer`, piecewise ODE vanishing, spectral directional stabilization & deflation (`lem_direction_flow`) |
| [`GlobalTermination.lean`](Papers/arxiv_2610_30300/GlobalTermination.lean) | Section 4.2, App. B.2.5–B.2.6 | `lem_late_flow`, `prop_no_infinite_accum`, global finite termination & classification (`thm_finite_general`), SPD corollary (`rem_finite_general_spd`) |
| [`BlockedTail.lean`](Papers/arxiv_2610_30300/BlockedTail.lean) | Section 5.1 (`3_main-results_III.tex`), App. B.3.1–B.3.2 | MSD sufficient decrease (`lem_sufficient_decrease`), blocking walls, `lem_tail_extraction`, `lem_residual_growth`, `prop_limit_velocity` |
| [`BlockedTailExclusion.lean`](Papers/arxiv_2610_30300/BlockedTailExclusion.lean) | Appendix B.3.2 | Recurring walls (`lem_recurring_walls`), discrete deviation (`lem_deviation`), `lem_discrete_tail`, no blocked tails (`thm_no_blocked_tail`) |
| [`DescentDichotomy.lean`](Papers/arxiv_2610_30300/DescentDichotomy.lean) | Section 5.1, App. B.3.3 | Eigenvalue decrease, perturbed KKT & Hoffman bound (`lem_hoffman_error_bound`), `prop_descent_dichotomy`, `rem_unbounded_detection` |
| [`DescentConvergence.lean`](Papers/arxiv_2610_30300/DescentConvergence.lean) | Section 5.2, App. B.3.4, §6.2 | Finite-length (`lem_finite_length`), identification (`prop_identification`), Kantorovich rate (`thm_descent_convergence`), PDECO reduced QP (`eq:oc_reduced`) |

### Upstream Reusable Library Contributions

Two paper-independent modules were added to `PaperLib`:
- [`PaperLib.Optimization.MonotoneOperator.SubdifferentialFlow`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/MonotoneOperator/SubdifferentialFlow.lean): Hilbert-space subdifferential gradient flows, Brézis–Komura `EVI₀` equivalence, minimal selection principle, right-continuity/Lipschitz regularity, and Bruck–Brézis asymptotics.
- [`PaperLib.Optimization.FirstOrder.KantorovichRate`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/KantorovichRate.lean): weighted discrete/operator Kantorovich–Schweitzer inequalities and range-restricted PSD steepest-descent contraction rates.

## Source Correspondence Summary

- **Section 2 & Appendix A**: `AppendixBackground.lean`, `Defs.lean`, `NNLSDirection.lean` formalize all background definitions, optimality/attainment equivalences, `thm_msp`, and NNLS KKT / `(SCC)` characterizations.
- **Section 3 & Appendix B.1**: `LocalPropagator.lean`, `LocalDynamics.lean`, `GrazingStage.lean`, `GrazingPiece.lean`, `GrazingBounds.lean`, `GrazingLocal.lean` formalize `prop_descent_direction`, `lem_active_set`, `prop_evolution_rule`, `thm_local_solution`, `prop_continuation`, `lem_final_set`, and `thm_scc_local`.
- **Section 4 & Appendix B.2**: `GlobalPiece.lean`, `GlobalEvents.lean`, `AsymptoticDirection.lean`, `SharedTail.lean`, `NoFiniteAccumulation.lean`, `DirectionFlow.lean`, `GlobalTermination.lean`, `ExactPolyhedralAlg.lean` formalize the global slow trajectory, `prop_no_finite_accum`, `prop_no_infinite_accum`, `thm_finite_general`, `rem_finite_general_spd`, and `thm_finite_tI` (`\label{thm:finite_tI}`, Algorithm 1).
- **Section 5 & Appendix B.3**: `BlockedTail.lean`, `BlockedTailExclusion.lean`, `DescentDichotomy.lean`, `DescentConvergence.lean` formalize `lem_sufficient_decrease`, `prop_descent_dichotomy`, `rem_unbounded_detection`, `thm_no_blocked_tail`, `lem_hoffman_error_bound`, `lem_finite_length`, `prop_identification`, and `thm_descent_convergence` (`\label{thm:descent_convergence}`, Algorithm 2 MSD).
- **Section 6 (`4_numerics.tex`)**: `ExactPolyhedralAlg.lean` proves `eq:limiter_qp` convergence to the exact water-filling projection (`limiter_alg1_converges_to_waterFilling`); `DescentConvergence.lean` proves equivalence and convergence for the discrete PDECO reduced problem (`ocDiscrete_eq_ocReduced`, `pdeco_reduced_qp_convergence`).
