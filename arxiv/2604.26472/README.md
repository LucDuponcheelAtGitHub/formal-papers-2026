# Lean 4 Formalization of *Order-Sensitive Sequential Interventions on Ideal Lattices* (`arXiv:2604.26472`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices* (`arXiv:2604.26472`, `nipsreal.tex`), four mathematical discrepancies were identified in Sections 5–6 and Appendices C–D. Each discrepancy is witnessed below by a compiling Lean 4 counterexample on genuine ideal-lattice carriers together with the corresponding repaired formalization.

1. **Middle-face sign convention in cube consistency** (`nipsreal.tex` Section 5, Definition of Cube consistency, lines 339–348; Appendix C, proof of Proposition 5.3, lines 1010–1029)

   - **Literal source statement**: On a three-cube $(I; u, v, w)$ with $u <_\tau v <_\tau w$, the cube-consistency definition writes
     $$
     \kappa(I; u, v) - \kappa(I \cup \{w\}; u, v) + \kappa(I; u, w) - \kappa(I \cup \{v\}; u, w) + \kappa(I; v, w) - \kappa(I \cup \{u\}; v, w) = 0,
     $$
     and the expansion in the proof of Proposition 5.3 repeats this middle-pair sign. Under this literal convention (formalized as `IsSourceCubeConsistent` in `Papers/arxiv-2604.26472/Integrability.lean`), edge terms such as $g(I, u)$ appear with coefficient $-2$ rather than cancelling, so neither Proposition 5.3 nor the existence claim of Theorem 5.5 holds literally. Meanwhile, the induction step in the proof of Theorem C.2 (`nipsreal.tex` line 1131) implicitly uses the reversed middle-pair signs $-\kappa(K; u, b) + \kappa(K \cup \{v\}; u, b)$.
   - **Counterexamples (`Integrability.lean`)**: On `Bool × Bool × Bool` (`bool3LinearExt`, `bool3Cube`), `not_isSourceCubeConsistent_curvatureField_bool3` proves $\neg\,\mathrm{IsSourceCubeConsistent}(\kappa_g)$ for the edge field `bool3ErratumEdgeField`, and `exists_isSourceCubeConsistent_not_realizable_bool3` exhibits a diamond field `bool3ErratumDiamondField` satisfying `IsSourceCubeConsistent` yet realized by no edge field.
   - **Repair (`Integrability.lean`)**: `IsCubeConsistent` flips the middle face pair to $-\kappa(I; u, w) + \kappa(I \cup \{v\}; u, w)$, matching `nipsreal.tex` line 1131; with this sign convention, `discrete_bianchi`, `zero_gauge_integrability`, `integrability_with_gauge`, and `realizable_iff_isCubeConsistent` hold without extra hypotheses.

2. **Reduced-state outcome sufficiency in the endpoint $g$-formula** (`nipsreal.tex` Section 6, Theorem 6.7, lines 501–511; Appendix D, lines 1301–1304)

   - **Literal source statement**: Theorem 6.7 writes the terminal factor inside the longitudinal $g$-formula as the endpoint-conditioned expectation $\mathbb{E}[R \mid Z_L = z_L, A_0 = a_0, \dots, A_{L-1} = a_{L-1}, Z_0 = z_0]$ (`obsOutcomeReg`), whereas the backward induction in Appendix D evaluates the conditional expectation given the full trajectory $(Z_0, A_0, \dots, A_{L-1}, Z_L)$ (`trajOutcomeReg`) and the backward-induction identity in Appendix D equates the terminal $b = L$ conditional expectation with $\mathbb{E}[R \mid Z_L, A_0, \dots, A_{L-1}, Z_0]$ without asserting that intermediate states $(Z_1, \dots, Z_{L-1})$ are superfluous for $R$ given $(Z_L, A_{<L}, Z_0)$.
   - **Counterexample (`CausalErrata.lean`)**: On the two-element chain `Fin 2`, `not_gFormula_without_outcome_sufficiency` constructs a `LongitudinalCausalModel` satisfying **C1** (`IsConsistent`), pointwise **C2** (`HasReducedStateIgnorability`), joint trajectory ignorability (`condIndep_traj`), and **C3** (`IsSupportedPath`) at a mass-$1$ initial state $(\bot, \mathrm{false})$ where $Q_{z_0}(\gamma) = 1/2$ differs from the endpoint-only $g$-formula `gFormulaValue` $= 3/4$.
   - **Repair (`Causal.lean`, `CausalIdentification.lean`)**: `IsMarkovReducedState.condExp_R_obs_eq` captures reduced-state outcome sufficiency $\mathbb{E}[R_L \mid Z_L, A_{<L}, Z_0] = \mathbb{E}[R_L \mid \mathrm{traj}_L, A_{<L}]$ a.e.; under `IsMarkovReducedState`, `trajGFormula_ae` reduces to `gFormula_ae` and `gFormula_of_pos`.

3. **Trajectory-level sequential ignorability vs. pointwise C2** (`nipsreal.tex` Section 6, Assumption **C2**, lines 410–415; Appendix D, lines 1315–1330)

   - **Literal source statement**: Assumption **C2** states only the pointwise marginal conditional independence $A_b \perp\!\!\!\perp \{R^{\gamma'}\} \mid Z_b$ (`HasReducedStateIgnorability`), whereas the step from stage $b$ to stage $b+1$ in Appendix D conditions $R^{\gamma_{b+1:L-1}}$ simultaneously on $(Z_{b+1}, A_b, Z_b)$ and invokes **C2** to drop $A_b$ alongside intermediate trajectory information when passing from $p_b^\gamma(\cdot \mid z_0)$ to $p_{b+1}^\gamma(\cdot \mid z_0)$.
   - **Counterexample (`CausalErrata.lean`)**: On the three-element discrete antichain `ThreeAct` ($\{u, v, w\}$), `not_gFormula_of_pointwise_ignorability_only` constructs a `LongitudinalCausalModel` satisfying **C1**, pointwise **C2** (`HasReducedStateIgnorability`), **C3** (`IsSupportedPath`), and reduced-state outcome sufficiency (`condExp_R_obs_eq`) at a mass-$1$ initial state $(\bot, ())$, yet having $Q_{z_0}(\gamma) = 1/2 \ne 1 = \mathrm{gFormulaValue}(\gamma, z_0)$.
   - **Repair (`Causal.lean`, `CausalIdentification.lean`)**: `IsMarkovReducedState.condIndep_traj` strengthens pointwise **C2** to trajectory-level ignorability $A_b \perp\!\!\!\perp (\mathrm{traj}_b, R^\gamma) \mid Z_b$ (which implies `HasReducedStateIgnorability` via `IsMarkovReducedState.hasReducedStateIgnorability`), under which `trajGFormula_ae`, `gFormula_ae`, and `QValue_identified_ae` hold.

4. **Reachable prefix-paired diamond support vs. unprefixed diamond support** (`nipsreal.tex` Section 6, Theorem 6.8(3), lines 530–540; Corollary 6.9, line 558)

   - **Literal source statement**: Theorem 6.8(3) and Corollary 6.9 state that each diamond $d_m$ appearing in a rewrite from $\rho_{I,J}$ to $\gamma$ is "two-sided supported at $z = (I, x)$", using the same phrase defined earlier only when $d_m.\mathrm{base} = I$ (unprefixed support at $(d_m.\mathrm{base}, x)$). For a rewrite of length $\ge 3$, intermediate swap diamonds satisfy $d_m.\mathrm{base} \ge I$ and can have $d_m.\mathrm{base} \ne I$; unprefixed two-sided support at $(d_m.\mathrm{base}, x)$ does not constrain whether the prefix leading from $I$ to $d_m.\mathrm{base}$ is supported together with both local orders from $z = (I, x)$.
   - **Counterexample (`CausalErrata.lean`)**: On `ThreeAct`, `not_identified_without_reachable_diamond_support` exhibits two models $M_1, M_2$ satisfying **C1**, pointwise **C2**, `IsMarkovReducedState`, and **C4** with identical observational law (`obsLaw M₁ = obsLaw M₂`), positive mass at both $(\bot, ())$ and $(d.\mathrm{base}, ())$, supported reference path $\rho_{\bot, \top}$, and unprefixed two-sided support at $(d.\mathrm{base}, ())$, yet differing values $Q_{(\bot, ())}^{M_1}(\gamma) = 0 \ne 1 = Q_{(\bot, ())}^{M_2}(\gamma)$ along the swapped path $\gamma = (u, w, v)$.
   - **Repair (`Causal.lean`, `SupportSeparation.lean`)**: `IsReachableTwoSidedSupportedDiamond M z d` requires an admissible prefix $\alpha$ from $z.1$ to $d.\mathrm{base}$ for which both $\alpha \cdot d.\mathrm{lowerPath}$ and $\alpha \cdot d.\mathrm{upperPath}$ are supported from $z$. `support_separation_full_decomposition[_ae]` and `optimal_policy_identified[_ae]` hold under this hypothesis (and coincide with `IsTwoSidedSupportedDiamond` via `support_separation_full_decomposition_of_twoSided` when every swap diamond has $d_m.\mathrm{base} = z.1$).

## Source & Attribution

- **Title**: *Order-Sensitive Sequential Interventions on Ideal Lattices*
- **Author(s)**: Dmitry Pasechnyuk-Vilensky
- **Copyright**: Copyright © 2026 Dmitry Pasechnyuk-Vilensky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26472 (`arXiv:2604.26472v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes every mathematical definition, lemma, proposition, theorem, and corollary in Sections 2–7 and Appendices A–E of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices* (`arXiv:2604.26472`, `nipsreal.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Four mathematical discrepancies discovered during formalization—the sign of the middle pair in cube consistency (Section 5, Definition of Cube consistency), reduced-state outcome sufficiency in the endpoint $g$-formula (Theorem 6.7), trajectory-level sequential ignorability vs. pointwise **C2** (Section 6, Assumption **C2**), and reachable prefix-paired diamond support in support separation (Theorem 6.8(3) and Corollary 6.9)—are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

Section 8 (Experiments) and the three accompanying empirical summary tables (`table_main_family_summary_compact.tex`, `table_dp_exhaustive_summary_compact.tex`, `table_main_policy_summary_compact.tex`) report empirical measurements on an external event log (`reviewing`) rather than mathematical theorems, and lie outside the formal Lean 4 scope.

## Module Structure & Source Correspondence

- **`Papers/arxiv-2604.26472.lean`**: Root umbrella module re-exporting all 11 leaf modules below inside `namespace Papers.arxiv_2604_26472`.
- **`Papers/arxiv-2604.26472/StateSpace.lean`** (Section 2, Appendix A):
  - `LowerSet S` (`Mathlib`), `predSet`, `admissibleAdditions`, `insertAdmissible`, `AdmissibleEdge`: prerequisite ideals $J(P)$, predecessor sets $\mathrm{Pred}(a)$, admissible additions $\mathcal{A}(I)$, and admissible edges.
  - `lowerSetUnion`, `booleanInterval_eq`, `booleanIntervalOrderIso`, `booleanIntervalOrderIsoFinset` (Lemma A.1): Boolean interval characterization $[I, I \cup A] \simeq_{\mathrm{o}} \mathcal{P}(A)$.
  - `LinearExt`, `exists_linearExt`, `AdmissiblePath`, `AdmissiblePath.Bounded`, `AdmissiblePath.BoundedFrom`, `referencePath` (Lemma A.2), `EdgeField`, `pathValuation` (Section 2), `admissiblePathEquivLinearExt` (Lemma A.3, reusing `Equiv.IsLinearExtension` from `PaperLib.Order.Extension.LinearExtension`), and non-degenerate witness `boolProd_distinct_paths_witness`.
- **`Papers/arxiv-2604.26472/Diamonds.lean`** (Section 3, Appendix A):
  - `Diamond` (`Diamond.top`, `Diamond.lowerPath`, `Diamond.upperPath`), `pathChain`, `Diamond.boundaryChain` (formal $1$-chains in `FreeAbelianGroup (AdmissibleEdge S)`).
  - `IsDiamondSwap`, `DiamondSwapSeq`, `AdmissiblePath.adjacentSwap`, `adjacentSwap_isDiamondSwap` (Proposition A.5), `adj_swap_connectivity`, `adj_swap_connectivity_linearExt` (Lemma A.4), `diamondSwapSeqOfPaths`, and `diamond_representation` (Theorem 3.2), with witness `boolProd_isDiamondSwap`.
- **`Papers/arxiv-2604.26472/Curvature.lean`** (Section 4, Appendix B):
  - `diamondCurvature` (Section 4), `swap_sum_identity` (Lemma B.1), `path_independence_tfae` (Theorem 4.2), `potentialOfZeroCurvature`.
  - `referenceScore` (Section 4), `reference_decomposition`, `exists_reference_decomposition` (Theorem 4.4), and `mobiusCoords`, `mobius_parameterization`, `mobius_parameterization_of_zero_curvature` (Corollary 4.5, reusing `IncidenceAlgebra.moebius_inversion_bot_iff` from `PaperLib.Order.MobiusInversion.Inversion`), with witnesses `boolProd_curvature_decomposition_witness` and `boolProd_flat_mobius_witness`.
- **`Papers/arxiv-2604.26472/Integrability.lean`** (Section 5, Appendix C):
  - `DiamondField`, `curvatureField`, `ThreeCube`, repaired `IsCubeConsistent` vs. literal source `IsSourceCubeConsistent` (Section 5), and `discrete_bianchi` (Proposition 5.3).
  - `maxElem`, `peelMax` (`LowerSet.eraseMax` from `PaperLib.Order.UpperLower.Covering`), `treeEdge`, `ReferenceTreeGauge`, `hasseDigraph`, `referenceTree`, `referenceTree_isRootedTree` (Lemma C.1, reusing `Digraph.IsRootedTree` from `PaperLib.Combinatorics.Digraph.RootedForest`).
  - `zeroGaugeField`, `zero_gauge_integrability` (Theorem C.2), `treeIntegrationPotential`, `tree_integration` (Lemma C.3), `gradientShift`, `curvature_gradient_shift` (Lemma C.4), `integrability_with_gauge`, and `realizable_iff_isCubeConsistent` (Theorem 5.5), plus witnesses `bool3_integrability_witness`, `bool3_not_realizable_witness` and formalization note counterexamples `not_isSourceCubeConsistent_curvatureField_bool3`, `exists_isSourceCubeConsistent_not_realizable_bool3`.
- **`Papers/arxiv-2604.26472/Causal.lean`** (Section 6):
  - `Traj`, `stepKernel`, `LongitudinalCausalModel`, `LongitudinalCausalModel.QValue` (Section 6), `localOrderEffect` (Section 6), `causalReferenceScore`, `reachableOrderEffect`, `obsLaw`, `obsEndKey`, `obsOutcomeReg`, `trajOutcomeReg`, `gFormulaValue`, `optimalBoundedPaths`.
  - Assumptions `IsConsistent` (**C1**), `HasReducedStateIgnorability` (pointwise **C2**), `IsMarkovReducedState` (trajectory ignorability + reduced-state outcome sufficiency), `pathInducedStateKernel` / `pathInducedStateLaw` (Section 6), `IsSupportedPath` (**C3**, Section 6), `IsTwoSidedSupportedDiamond`, `IsReachableTwoSidedSupportedDiamond`, `HasAdditiveStructuralMean` (**C4**, Section 6), and observational-law invariance (`propensity_ae_eq_of_obsLaw_eq`, `obsOutcomeReg_ae_eq_of_obsLaw_eq`, `stepKernel_ae_eq_of_obsLaw_eq`).
- **`Papers/arxiv-2604.26472/CausalPaths.lean`** (Section 6, Appendix D):
  - `pathPrefixTrajSet`, `pathPrefixEvent`, `pathInducedTrajKernel`, `pathInducedTrajLaw`, `prefixWeight`, `prob_pathEvent_eq_lintegral_pathCondStateSubLaw`, and `non_identifiability_unsupported_order` / `non_identifiability_unsupported_order_of_pathCondProb` (Proposition 6.6).
- **`Papers/arxiv-2604.26472/CausalIdentification.lean`** (Section 6, Appendix D):
  - `prefixWeight_pos_ae`, `absolutelyContinuous_pathInducedTrajLaw`, `trajGFormulaValue`, `trajGFormula_ae`, `gFormula_ae`, `gFormula_of_pos`, `QValue_identified_ae`, and `QValue_identified_of_pos` (Theorem 6.7).
- **`Papers/arxiv-2604.26472/SupportSeparation.lean`** (Section 6, Appendix D):
  - `support_separation_refScore[_ae]`, `support_separation_localOrderEffect[_ae]`, `support_separation_reachableOrderEffect[_ae]`, `support_separation_full_decomposition[_ae]`, `support_separation_full_decomposition_of_twoSided` (Theorem 6.8), and `optimalPolicyOfOrder`, `optimalPolicy`, `optimal_policy_identified[_ae]` (Corollary 6.9).
- **`Papers/arxiv-2604.26472/CausalWitnesses.lean`**:
  - Reusable finite-sample-space causal model toolkit (`mkCountableKernel`, `twoPointMeasure`, `finUnif`, `mkTwoCoinCausalModel`) and joint intended-domain witness `boolProdCausalModel_joint_witness` on `Bool × Bool`.
- **`Papers/arxiv-2604.26472/CausalErrata.lean`**:
  - Concrete finite ideal-lattice (`Fin 2` and `ThreeAct`) counterexamples `not_gFormula_without_outcome_sufficiency`, `not_gFormula_of_pointwise_ignorability_only`, and `not_identified_without_reachable_diamond_support`.
- **`Papers/arxiv-2604.26472/Planning.lean`** (Section 7, Appendix E):
  - `relInversionCount`, `inversion_bound_linearExt` (Lemma E.1), `minDiamondSwaps`, `minDiamondSwaps_le_relInversionCount`, `minDiamondSwaps_le_choose`.
  - `IsDiamondReachableWithin`, `order_insensitivity_bound_edgeField`, `order_insensitivity_bound`, `order_insensitivity_bound_of_reachableDiamond` (Theorem 7.1).
  - `truncatedHasseDigraph`, `truncatedHasseDigraph_finite_and_acyclic`, `dpValueRem`, `dpStageValue`, `dpStageValue_terminal`, `dpStageValue_step`, `dpOptimalPath`, `dp_main` (Theorem 7.2), and witness `boolProd_planning_witness`.
