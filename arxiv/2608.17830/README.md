# A Single Loop Method for Quadratic Minmax Optimization (`arXiv:2608.17830`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Stefano Cipolla, Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax optimization* (`arXiv:2608.17830v2`, submitted 2026-08-27).

## Formalization Notes

The notes below record mathematical discrepancies encountered between the compiled LaTeX source (`MinMax.tex`, `arXiv:2608.17830v2`, submitted 2026-08-27) and the Lean 4 formalization in `Papers/arxiv_2608_17830/`. Every counterexample below satisfies all standing assumptions of the paper and is machine-checked without `sorry` under standard Lean axioms.

### 1. Missing Multiplier Sign Condition in `cor:ndcrit` (`MinMax.tex:899-901`)

- **Source statement**: Corollary `cor:ndcrit` (`MinMax.tex:899-901`) states that for `x̄ ∈ X` and inner non-degenerate `ȳ ∈ S(x̄)`, `z̄ = (x̄, ȳ)` is a non-degenerate critical point of `f` on `Ω` if and only if `z̄` is a critical point and `x̄` is outer non-degenerate.
- **Note**: Criticality (`def:criticalpoint`, `MinMax.tex:780-792`) imposes no sign constraint on `σ = (-s_O, s_I)`, whereas stationarity and outer non-degeneracy (`def:outernd`, `MinMax.tex:725-727`) require `s_O, s_I ≥ 0`.
- **Counterexample**: In [`SaddleExamples.lean`](Papers/arxiv_2608_17830/SaddleExamples.lean), `corNdcritCounterexampleProblem` (`n = m = 2`, `p = q = 1`) and `cor_ndcrit_counterexample` exhibit `x̄ = (0, 1) ∈ X`, inner non-degenerate `ȳ = (1, 0) ∈ S(x̄)`, and critical multipliers `λ = (0, -1)`, `σ = (1, 0, 0, 1)` where `z̄` is a non-degenerate critical point, yet the unique multiplier vector `s_O = (-1, 0)` violates `s_O ≥ 0` and `x̄` is not stationary.
- **Formalized statement**: `SaddlePoints.isNonDegenerateCriticalPointWith_nonneg_iff_isOuterNonDegenerate` proves the equivalence under `0 ≤ s_O` and `0 ≤ s_I` (with `SaddlePoints.isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate` characterizing the unsigned case via `|s_O|`).

### 2. Linear Index `LI` Sign Convention in Section 2.4 (`MinMax.tex:923, 954`)

- **Source statement**: With `Ψ(z, λ, σ) = Q z + c + Aᵀ λ + σ = 0` (`eq:Psi`, `MinMax.tex:785-789`), Lemma `lem:statcrit` (`MinMax.tex:803-815`) maps stationary multipliers to `σ = (-s_O, s_I)` with `s_O, s_I ≥ 0`. `MinMax.tex:923` then defines the linear index `LI` as the number of negative entries of `σ_{I_{z̄}}`, states that a non-degenerate critical point is a local minimum iff `LI = 0` and `QI = 0`, and Theorem `the:ndsaddle` (`MinMax.tex:927`) asserts `LI = |I_{ȳ}|`, claiming at `MinMax.tex:954` that the first `|I_{x̄}|` entries of `σ_{I_{z̄}}` are positive and the remaining `|I_{ȳ}|` entries are negative.
- **Note**: Because `σ = (-s_O, s_I)` has `-s_{O,i} < 0` for `i ∈ I_{x̄}` and `+s_{I,j} > 0` for `j ∈ I_{ȳ}` (under `OSCS`/`ISCS`), counting `σ_k < 0` on `I_{z̄}` produces `|I_{x̄}|` rather than `|I_{ȳ}|` (`SaddlePoints.card_activeZ_neg_sigma_eq_activeX`). This swaps the roles of `I_{x̄}` and `I_{ȳ}` at `MinMax.tex:954` and makes the literal negative-entry count vanish at a non-degenerate local saddle point whenever `I_{x̄} = ∅`.
- **Counterexample**: In [`SaddleExamples.lean`](Papers/arxiv_2608_17830/SaddleExamples.lean), `linearIndexLiteralCounterexampleProblem` and `linearIndexLiteral_counterexample` (`n = m = 2`, `p = q = 1`, `x̄ = (1, 1)`, `ȳ = (1, 0)`) construct a non-degenerate local saddle point with `I_{x̄} = ∅`, `|I_{ȳ}| = 1`, and `QI = 0`, where the literal negative count `linearIndexLiteral` is `0` while `linearIndexPos` is `1`. Similarly, `runningExample_sigma_signs` verifies `σ (.inl 1) < 0` and `0 < σ (.inr 1)` in Example 2.26 (`ex:running5`).
- **Formalized statement**: `SaddlePoints.linearIndexPos` counts positive entries `0 < σ_k` on `I_{z̄}` (corresponding to negative entries of `-σ`, matching standard KKT sign `-λ_I`, `s`), under which `localMin_iff_linearIndexPos_zero_and_quadraticIndex_zero`, `localMax_iff_linearIndexPos_eq_card_and_quadraticIndex_max`, and `nd_saddle_index_formula` (`the:ndsaddle`) hold.

### 3. Centering Upper Bound `σ_k < σ_max` and `ε < 1` in Algorithm 1 and Theorem 3.8 (`MinMax.tex:1512-1542, 1653-1666`)

- **Source statement**: Algorithm 1 (`alg:ipm`, `MinMax.tex:1512-1542`) requires `γ ∈ (0, 1)`, `β ≥ 1`, `σ_min < σ_max < 1` (note positivity `0 < σ_min` is omitted at `MinMax.tex:1512`, and `(3.13)` prose at `MinMax.tex:1501` writes `β > 1` while `alg:ipm` writes `β ≥ 1`), chooses `σ_k ∈ [σ_min, σ_max]`, and accepts steps satisfying the Armijo condition `μ(α) ≤ (1 - (1 - σ_max)α) μ_k` (`MinMax.tex:1541`). Theorem 3.8 (`th:polynomial_conv`, `MinMax.tex:1653-1666`) asserts `K = O((n + m)² |log ε|)` iterations to reach `μ^k ≤ ε` for any `ε > 0`.
- **Discrepancies**:
  1. When `σ_k = σ_max`, Lemma 3.6 (`MinMax.tex:1555`) gives `μ(α) = (1 - (1 - σ_max)α)μ_k + α² (Δz^k ⬝ᵥ Δs^k) / (n + m)`, so whenever `Δz^k ⬝ᵥ Δs^k > 0`, the Armijo inequality `(3.16)` fails for every `α > 0`, forcing `α_k = 0` and stalling `μ^k = μ^0 > ε`.
  2. When `ε ≥ 1` (in particular `ε = 1`), `|log ε| = 0`, collapsing the iteration bound `M (n + m)² |log ε|` to `0` even when `μ^0 > ε`.
- **Counterexamples**: In [`PolynomialConvergence.lean`](Papers/arxiv_2608_17830/PolynomialConvergence.lean), `polyConv_sigmaMax_stall_counterexample` (`decoupledBoxTestProblem` with `A_I = 0`, `σ_max = 1 / 4`, starting at `(2e, 0, 2e)` where `Δz ⬝ᵥ Δs = 2 > 0`) stalls with `μ^k = 4 > 1 / 2` for all `k` (while `exists_polynomial_convergence_witness` exhibits a solution `(z*, λ*, s*)` with `‖(z*, s*)‖ = 2 ≤ ζ` on the same problem); `polyConv_eps_ge_one_counterexample` shows no `K ≤ M (n + m)² |log 1|` satisfies `μ^k ≤ 1` for all `k ≥ K`.
- **Formalized statement**: `IsAlg1StepNInfWithSigmaBound` restricts `σ_k ∈ [σ_min, σ_mid]` with `0 < σ_min ≤ σ_mid < σ_max < 1`; `polynomial_convergence_AI_eq_zero` proves `K ≤ M (n + m)² |log ε|` for `0 < ε ≤ 1/2`, and `polynomial_convergence_AI_eq_zero_of_lt_one` extends this to `K ≤ M₁ (n + m)² |log ε| + M₂ (n + m)²` for all `0 < ε < 1`.

### 4. Centering Upper Bound `σ_k < σ_max` in Theorems 3.11 and 3.13 (`MinMax.tex:1737-1747, 1855-1900`)

- **Source statement**: Theorem 3.11 (`th:IPM_well_definitness`, `MinMax.tex:1737-1747`) and Theorem 3.13 (`th:convergence`, `MinMax.tex:1855-1900`) rely on `(σ_max - σ) > 0` (`MinMax.tex:1797-1799, 1885-1893`) while invoking Algorithm 1 (`σ_k ∈ [σ_min, σ_max]`).
- **Note**: Allowing `σ_k = σ_max` in the coupled case `A_I ≠ 0` permits `Δzᵀ Δs > 0`, preventing Armijo decrease for every `α > 0`. Additionally, the local convergence radius proof requires `σ_mid μ_0 < μ*`.
- **Counterexample**: In [`LocalConvergence.lean`](Papers/arxiv_2608_17830/LocalConvergence.lean), `coupledWellDef_sigmaMax_counterexample` constructs an explicit `2 × 2` (`A_I ≠ 0`) instance in `𝒩(γ̄, γ̲, γ_p, γ_d)` at `σ = σ_max = 1 / 4` where `Δz ⬝ᵥ Δs = 1 / 2 > 0` and `IsArmijoStep` fails for every `α > 0`.
- **Formalized statement**: `coupledStep_well_defined_of_sigma_lt` assumes `0 < σ < σ_max`, and `localConvergence_coupled` assumes `0 < σ_min ≤ σ_k ≤ σ_mid < σ_max < 1` and `σ_mid μ_0 < μ*`.

### 5. Min-Cost Flow Adversarial Attack Recast (`MinMax.tex:2058-2099, 2615-2647`)

- **Objective factor-2 discrepancy**: Substituting the matrices `Q_{12} = [-1/2 diag(w); 0]` and `Q_{22} = diag(w)` from `MinMax.tex:2089-2098` into `(1.1)` (`MinMax.tex:61-73`) gives `(1/2)` coefficients on `yᵀ diag(w) x` and `yᵀ diag(w) y`, whereas `(4.1)` (`MinMax.tex:2059`) and Appendix E (`MinMax.tex:2641`, with outer/inner sign flip) carry unit coefficients. In [`MinCostFlow.lean`](Papers/arxiv_2608_17830/MinCostFlow.lean), `recastObj_sub_flowObj41_eq` and `minCostFlow_factorTwo_mismatch_witness` exhibit this mismatch on a feasible 2-vertex, 1-edge network; replacing them with `harmonizedQ12 = [-diag(w); 0]` and `harmonizedQ22 = 2 diag(w)` yields exact equality (`minCostFlow_obj_eq_harmonized`).
- **Row-count condition `q < m`**: For `|V| ≥ 2`, the unpadded inner equality matrix `B_I` (`MinMax.tex:2079-2085`) has `q = (|V| - 2) + 1 + |E| > |E|` rows (`unpadded_row_count_gt_E`), violating the blanket assumption `q < m` (`MinMax.tex:82`) when `m = |E|`. Padding `y` with `|V|` zero-cost, zero-coupled slack coordinates (`m = |E| + |V|`) restores `q < m` (`flowRowCount_lt_E_add_V`).
- **Failure of blanket inner solvability `(1.5)`**: In `(4.1)–(4.2)`, `(x, z) ≥ 0` with `eᵀ x = a_b` leaves `z` unconstrained above in `X`, so for every network with `0 ≤ a_b` (in particular under `a_b > 0` at `MinMax.tex:2630`), taking `(x, z) ∈ X` with `z > p` yields `Y(x, z) = ∅` (`minCostFlow_nonempty_S_obstruction`, `not_nonempty_S_of_nonneg_budget`). Consequently, `(4.2)` admits no `QuadraticMinMaxProblem` instance satisfying `(1.5)` for any `a_b ≥ 0` (`not_exists_quadraticMinMaxProblem_of_nonneg_budget`) without modifying the formulation's constraints, and [`MinCostFlow.lean`](Papers/arxiv_2608_17830/MinCostFlow.lean) formalizes the unconditional recast matrices, PSD properties, padded objective identities, feasibility equivalences, mismatch witnesses, and obstruction theorem directly.
- **Minor notation slips**: `MinMax.tex:2062, 2080, 2638, 2644` alternate between `P^{s,t}` and `P_{s,t}`, `MinMax.tex:2635` writes `P^{s,t} y = b` vs `0` at `2062, 2644`, and `MinMax.tex:2623` introduces `u` for the edge capacity vector denoted `p` at `2628`.

### 6. Appendix A Typos and Redundant `(OLICQ)` in Theorem A.2 (`MinMax.tex:2173-2457`)

- **Epi-regularity scaling (`MinMax.tex:2173-2175`)**: The definition writes `t w(t) → 0`, omits `d` in `ψ''(x̄; w(t))`, and writes `o(t)` instead of `t⁻¹ • path(t) → 0` and `o(t²)` needed for Lemma A.1 (`EpiRegularity.lean`).
- **Matrix sign in `Q̄` (`MinMax.tex:2337`)**: Writes `-A_Iᵀ` instead of `+A_Iᵀ`, contradicting `(A.5)` (`MinMax.tex:2295`) and `φ''` (`MinMax.tex:2331-2332`); `ValueExpansion.lean` uses `+A_Iᵀ λ_I`.
- **Outer constraint indexing (`MinMax.tex:2411, 2425, 2451-2453`)**: Writes `j = 1, ..., q` and `λ_O ∈ ℝ^q` instead of `k = 1, ..., p` and `λ_O ∈ ℝ^p` for the `p` outer equality constraints `A_O x = b_O`.
- **Redundant `(OLICQ)` hypothesis (`MinMax.tex:2225, 2456`)**: Theorem A.2 (`theo:PreciseMeaningfulness`) assumes `(OLICQ)` to ensure `κ ≠ 0` in the dual problem `(A.11)–(A.12)`. However, `OuterKKT` already furnishes an explicit dual feasible simplex point with `κ = 1 / S > 0` (`AlternativeMeaningfulness.exists_pos_le_secondOrderDirectionalDeriv_psiUnconstrained`), so `isStrictLocalOptimal_of_preciseMeaningfulness` strictly generalizes Theorem A.2 by dropping `(OLICQ)` (`nonSCSExample` also satisfies `(OLICQ)`, verified in `nonSCSExample_hasOLICQ`).

## Source & Attribution

- **Title**: *A single loop method for quadratic minmax optimization*
- **Author(s)**: Stefano Cipolla, Oliver Stein, Alain Zemkoho
- **Copyright**: Copyright © 2026 Stefano Cipolla, Oliver Stein, Alain Zemkoho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17830v2 (`arXiv:2608.17830v2`, submitted 2026-08-27, updated 2026-08-28); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers/arxiv_2608_17830/` is proved without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with all declarations confined to `namespace Papers.arxiv_2608_17830`.
- **Theoretical coverage**: Covers all mathematical definitions, lemmas, propositions, theorems, corollaries, concrete running examples, and diagram implications (`fig:implications`) across Sections 1–3, Section 4.4, and Appendices A–E of `MinMax.tex` (`arXiv:2608.17830v2`, submitted 2026-08-27).
- **Amended hypotheses and generalizations**: Six source statement discrepancies are documented in `## Formalization Notes` with compiling Lean counterexamples and amended theorem statements:
  1. `cor:ndcrit` adds multiplier nonnegativity `s_O, s_I ≥ 0`.
  2. Section 2.4 linear index `LI` counts `0 < σ_k` under the `eq:Psi` sign convention `σ = (-s_O, s_I)` rather than `σ_k < 0`.
  3. Algorithm 1 and Theorems 3.8, 3.11, and 3.13 restrict the centering parameter to `0 < σ_min ≤ σ_k ≤ σ_mid < σ_max < 1` (preventing Armijo stalling at `σ_k = σ_max`), and Theorem 3.8 requires `ε < 1` (`0 < ε ≤ 1/2`, extended to `0 < ε < 1`).
  4. The Section 4.4 / Appendix E min-cost flow recast (`MinCostFlow.lean`) documents the factor-2 difference against `(4.1)` alongside harmonized matrices matching `(4.1)` identically, the row-count overflow `q > |E|` before slack padding, and the proof that `(4.2)` violates blanket inner solvability `(1.5)` for every network with `a_b ≥ 0` unless the constraints are modified.
  5. Appendix A corrects epi-regularity scaling (`t⁻¹ • path t → 0`, `o(t²)`), the `-A_Iᵀ λ_I` sign in `Q̄`, and outer index `p` vs `q` typos, while Theorem A.2 (`theo:PreciseMeaningfulness`) is proved cleanly without requiring the redundant `(OLICQ)` assumption.
- **Experimental plots**: The empirical benchmark experiments and figures in Sections 4.1–4.3 (`Figures 1–5`) and Appendix E correlation plots (`Figures 6–8`) are Python numerical evaluations outside the formal theorem scope; the mathematical min-cost flow attack model `(4.1)–(4.2)` itself is formalized in `MinCostFlow.lean`.

## Canonical Shared Foundations

The formalization builds on `Mathlib`, `TauCeti`, and shared `PaperLib` optimization and matrix theory modules:

- `PaperLib.Optimization.NonlinearProgramming.{QuadraticProgram,QuadraticAttainment,SecondOrder}`
- `PaperLib.Optimization.InteriorPoint.{InfeasibleComplexity,StandardFormQP}`
- `PaperLib.LinearAlgebra.Matrix.{SchurComplement,SymmetricSignature}`
- `PaperLib.KnotTheory.TristramLevine.Nullity`
- `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`, `TauCeti.LinearAlgebra.Matrix.Rank`

## Module Map

| Module | Paper Section(s) | Key Formalized Items |
|:--- |:--- |:--- |
| [`../arxiv_2608_17830.lean`](Papers/arxiv_2608_17830/) | Root export | Exports all 18 submodules below |
| [`Basic.lean`](Papers/arxiv_2608_17830/Basic.lean) | §1 | `QuadraticMinMaxProblem`, `outerSet`, `innerSet`, `obj`, `innerOptSet`, `optimalValue`, `IsLocalOptimal` (`Def. 1.1`), `InnerKKT`, `OuterKKT`, `JointKKT`, `IsStationary` (`Def. 1.2`), `mem_innerOptSet_iff_exists_innerKKT`, `runningExample` (`Ex. 1.3`) |
| [`AuxiliaryQP.lean`](Papers/arxiv_2608_17830/AuxiliaryQP.lean) | §2.1 | Wolfe dual `dualObj`, `lem:Wolfe`, Propositions 2.2–2.3 (`thm:GlobalRelationshipTo(QP)`, `thm:LocalRelationshipTo(QP)`), Remark 2.4 (`rem:AI=0`), Corollary 2.5 (`theo:NecessaryOptCond-withoutCQ`), bi-dual witness |
| [`Inertia.lean`](Papers/arxiv_2608_17830/Inertia.lean) | §2.3 | `kerBasisMatrix`, `inertia_fromBlocks_saddle`, `isUnit_saddleBlock_iff` (`lem:inertia`), empty-kernel `Fin 0` remark (`rem:emptymatrix`) |
| [`NonDegeneracy.lean`](Papers/arxiv_2608_17830/NonDegeneracy.lean) | §2.3 | `HasOLICQ`, `HasILICQ`, `HasOuterStrictCompl`, `HasInnerStrictCompl`, `HasISOSC`, `HasOSOSC`, `HasOSORC`, `reducedHessian`, `IsInnerNonDegenerate`, `lem:ynd`, `rem:innerlinear`, `IsOuterNonDegenerate`, `the:ndstat`, `ex:running4` |
| [`Meaningfulness.lean`](Papers/arxiv_2608_17830/Meaningfulness.lean) | §2.2, `fig:implications` | `IsStrictLocalOptimal`, inner IFT (`rem:isc_suff_cond`), `contDiffAt_euclidOptimalValue`, `hessianMatrix_euclidOptimalValue_eq`, outer critical cone remark, Theorem 2.7 (`the:ndmeaningfulness`), `ex:running2` |
| [`SaddlePoints.lean`](Papers/arxiv_2608_17830/SaddlePoints.lean) | §2.4, `fig:implications` | `IsCriticalPoint`, `IsLocalSaddlePoint` (`def:criticalpoint`), `lem:statcrit`, `lem:DPhiDPsi`, repaired `cor:ndcrit`, `HasASCS`, `HasJointLICQ`, `linearIndexPos`, `quadraticIndex`, Theorem 2.24 (`the:ndsaddle`), Corollary 2.25 (`cor:ndstat2`) |
| [`SaddleExamples.lean`](Papers/arxiv_2608_17830/SaddleExamples.lean) | §2.4 | `corNdcritCounterexampleProblem` / `cor_ndcrit_counterexample`, `linearIndexLiteralCounterexampleProblem` / `linearIndexLiteral_counterexample`, `runningExample_sigma_signs`, `runningExample_localSaddlePoint` (`ex:running5`) |
| [`CentralPath.lean`](Papers/arxiv_2608_17830/CentralPath.lean) | §§3.1–3.2, App. B | `IPMVec`, `dualityMeasure`, `barrierObj`, `ipmF`, `ipmHatF`, `ipmH`, `centralPath`, `HasNonSingularityHyp` (`hyp:non_singularity`), Lemma 3.2, Lemma 3.3 (`lem:uniform_boundedness`), Theorem 3.4 (`Th:IFT`), Remark 3.5 (`rema:Local_Positivity`), `deltaStar`, `muStar` |
| [`IPMAlgorithm.lean`](Papers/arxiv_2608_17830/IPMAlgorithm.lean) | §3.2 | `residualB`, `residualC`, `InNInfNbhd`, `InCoupledNbhd`, `IsIPMNewtonStep`, `IsArmijoStep`, `maxAlphaNInf`, `maxAlphaCoupled`, Lemma 3.6 (`lemma:reductions_in_IPM`), Remark 3.7 (`rem:ipm-convergence-complexity`) |
| [`DecoupledBounds.lean`](Papers/arxiv_2608_17830/DecoupledBounds.lean) | §3.3.1, App. C | Lemma 3.8 (`lme:crucial_lemma`), `isUnit_dHatF_pos_of_AI_eq_zero`, global central path on `[0, ∞)`, `(E1)`–`(E2)` and `(N1)`–`(N2)` estimates |
| [`PolynomialConvergence.lean`](Papers/arxiv_2608_17830/PolynomialConvergence.lean) | §3.3.1, App. C | `minPolyStepsize`, `polynomial_convergence_AI_eq_zero` (`th:polynomial_conv`, `0 < ε ≤ 1/2`), `polynomial_convergence_AI_eq_zero_of_lt_one` (`0 < ε < 1`), `residuals_le_of_dualityMeasure_le_eps` (Remark 3.9), `exists_polynomial_convergence_witness`, `polyConv_sigmaMax_stall_counterexample`, `polyConv_eps_ge_one_counterexample` |
| [`LocalConvergence.lean`](Papers/arxiv_2608_17830/LocalConvergence.lean) | §3.3.2, App. D | Lemmas 3.9–3.10 (`fullNewton_bounds_near_centralPath`, `dampedNewton_bounds_near_centralPath`), Theorem 3.11 (`coupledStep_well_defined_of_sigma_lt`), `coupledWellDef_sigmaMax_counterexample`, Corollary 3.12 (`uniformBoundedness_coupled_newtonRhs`), Theorem 3.13 (`localConvergence_coupled`) |
| [`MinCostFlow.lean`](Papers/arxiv_2608_17830/MinCostFlow.lean) | §4.4, App. E | `DirectedFlowNetwork`, `(4.1)–(4.2)` recast matrices, `recastObj_sub_flowObj41_eq`, `minCostFlow_obj_eq_harmonized`, `minCostFlow_factorTwo_mismatch_witness`, `unpadded_row_count_gt_E`, `minCostFlow_nonempty_S_obstruction`, `not_nonempty_S_of_nonneg_budget`, `not_exists_quadraticMinMaxProblem_of_nonneg_budget` |
| [`EpiRegularity.lean`](Papers/arxiv_2608_17830/EpiRegularity.lean) | App. A | `HasSecondOrderGrowthOn` (`eq:SecondOrderGrowth`), `HasDirectionalDerivAt`, `HasSecondOrderDirectionalDerivAt`, `IsSecondOrderEpiRegularAt`, Lemma A.1 (`hasSecondOrderGrowthOn_of_epiRegular`) |
| [`AlternativeCones.lean`](Papers/arxiv_2608_17830/AlternativeCones.lean) | App. A | `innerCriticalCone`, `HasISOSCPrime` (`(ISOSC')`), `outerCriticalConeAlt`, `innerSecondOrderTangentSet`, `HasOSOSCPrime` (`(OSOSC')`) |
| [`InnerStability.lean`](Papers/arxiv_2608_17830/InnerStability.lean) | App. A | Local attainment and Lipschitz upper-semicontinuity `innerOptSet_lipschitz_bound` under `(ILICQ)` and `(ISOSC')` without `(ISCS)` |
| [`ValueExpansion.lean`](Papers/arxiv_2608_17830/ValueExpansion.lean) | App. A | Extended-real inner value `phiExt` and `isSecondOrderEpiRegularAt_phiExt` (`eq:NablaPhi`, `eq:Varphi2Primes`) |
| [`AlternativeMeaningfulness.lean`](Papers/arxiv_2608_17830/AlternativeMeaningfulness.lean) | App. A | Unconstrained max-function `psiUnconstrained`, LP weak duality, Theorem A.2 (`isStrictLocalOptimal_of_preciseMeaningfulness`), `nonSCSExample`, `alternativeMeaningfulness_nonSCS_example` |

### Relationship Diagram (`fig:implications`)

The five implications summarized in `fig:implications` (`MinMax.tex:1031-1085`) are established across:

- `x̄` local optimal for `(P_O)` ⇒ `x̄` stationary: `AuxiliaryQP.isStationary_of_isLocalOptimal`
- `x̄` stationary + `(Req2)` ⇒ `x̄` strictly locally optimal: `Meaningfulness.isStrictLocalOptimal_of_isNonDegenerateLocalMinimalPt`
- `x̄` local optimal for `(P_O)` ⇒ `(x̄, ȳ, λ̄_I, s̄_I)` local optimal for `(QP)`: `AuxiliaryQP.isAuxQPLocalOpt_of_isLocalOptimal`
- `(x̄, ȳ, λ̄_I, s̄_I)` local optimal for `(QP)` + `(Req1)` ⇒ `x̄` local optimal for `(P_O)`: `AuxiliaryQP.isLocalOptimal_of_isAuxQPLocalOpt_of_innerSemicontinuous`
- `x̄` stationary + `(Req3)` ⇒ `(x̄, ȳ)` local saddle point: `SaddlePoints.isLocalSaddlePoint_of_ososc`
