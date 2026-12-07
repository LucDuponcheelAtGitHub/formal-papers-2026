# Fold and Cusp Bifurcations in Mass Action Networks via Dual Equations (`arXiv:2609.07265v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265v1`, `FoldCusp.tex`).

Every definition, construction, lemma, proposition, theorem, corollary, and worked example in the compiled manuscript is formalized inside `namespace Papers.arxiv_2609_07265` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s, zero external megatheorems, and zero open-conjecture or preprint hypotheses. Four source discrepancies identified during verification have machine-checked counterexamples and adjusted formulations or corrected characterizations documented in `## Formalization Notes` (Proposition 11(b), Proposition 27 converse, Example 2 line 164, and Appendix A.4 Claim 3 sub-identities).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual equations"* (`FoldCusp.tex`, `arXiv:2609.07265v1`). Each discrepancy below has a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a verified sharp formulation or repair; no main theorems were omitted.

### 1. Proposition 11(b) (`FoldCusp.tex:558, 567`): Diagonal Scaling on Kernels

- **Printed statement and proof**: Line 558 states literal kernel equality $\ker J^{(g)}(x_0, \kappa_0) = \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$, and the proof at line 567 writes $D_{\kappa_0^{\widehat{G}}} J^{(g)}(x_0, \kappa_0) = M(\kappa_0) J^{(\hat{g})}(y_0, \hat{\kappa}_0)$.
- **Mathematical note**: Differentiating the conjugacy identity $D_{\kappa_0^{\widehat{G}}} g(x, \kappa_0) = M(\kappa_0) \hat{g}(D_{\kappa_0^{\widehat{G}}} x, \kappa_0^W)$ with respect to $x$ at $x_0$ yields an extra right chain-rule factor $D_{\kappa_0^{\widehat{G}}}$:
  $$D_{\kappa_0^{\widehat{G}}} J^{(g)}(x_0, \kappa_0) = M(\kappa_0) J^{(\hat{g})}(y_0, \hat{\kappa}_0) D_{\kappa_0^{\widehat{G}}}.$$
  Consequently, $\ker J^{(\hat{g})}(y_0, \hat{\kappa}_0) = D_{\kappa_0^{\widehat{G}}}(\ker J^{(g)}(x_0, \kappa_0))$ rather than literal set equality.
- **Machine-checked counterexample**: `Papers.arxiv_2609_07265.prop_natural_b_literal_ker_eq_counterexample` (`NaturalCoordinates.lean`) evaluates Example 4 (revisited) at $x_0 = (1, 1, 1)$, $\kappa_0 = (3, 3, 2, 1, 1, 1)$ (a positive equilibrium satisfying Condition B0), where $q = (2, -1, 1) \in \ker J^{(g)}(x_0, \kappa_0)$ but $q \notin \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$, while $D_{\kappa_0^{\widehat{G}}} q \in \ker J^{(\hat{g})}(y_0, \hat{\kappa}_0)$.
- **Verified transport**: Exact image map, linear isomorphism, and kernel-dimension equality are formalized in `Papers.arxiv_2609_07265.prop_natural_b_ker_map`, `Papers.arxiv_2609_07265.prop_natural_b_ker_equiv`, and `Papers.arxiv_2609_07265.prop_natural_b_satisfiesB0`. Parts (a), (c), and (d) of Proposition 11 hold verbatim (`Papers.arxiv_2609_07265.prop_natural`).

### 2. Proposition 27 (`FoldCusp.tex:1175–1191`): Converse Requires $\partial_\mu f_2 \neq 0$

- **Printed statement**: Proposition 27 states that for a $\mathcal{P}$-toric, quadratic $(n, m, n-1)$ network (with trivial partition $\mathcal{P}$) at a simply degenerate point $(x_0, \kappa_0)$ of $\tilde{g}_K$, the network has a nondegenerate cusp bifurcation unfolded by its parameters if and only if $f_1$ satisfies Conditions B2, B4, and B5 at $(\alpha_0, \kappa_0)$.
- **Mathematical note**: The forward implication holds unconditionally (`Papers.arxiv_2609_07265.thmPtoricquad_forward`), so Corollary 29 holds without change (`Papers.arxiv_2609_07265.propnnn1`). In Situation (iii), however, both $\partial_\alpha f_1(\alpha_0, \kappa_0)$ and $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$ are singular while $\ker J^{(f)}$ remains one-dimensional; as shown at `FoldCusp.tex:1184–1189`, $\partial_\mu f_2 = 0$ forces Condition B4 to fail for $\tilde{g}_K$ even when the subsystem $f_1$ satisfies Conditions B2, B4, and B5 on its own. Hence the converse requires the nonsingularity hypothesis $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) \neq 0$ (Situation (i)).
- **Machine-checked counterexample**: `Papers.arxiv_2609_07265.thmPtoricquad_converse_counterexample` (`PToricQuadCounterexample.lean`) constructs a genuine loopless, distinct-complex $(5, 8, 4)$ integer quadratic network (`ce584Network`) with trivial partition $\mathcal{P}$, conservation matrix $Z = (1, 2, -1, -1, -1)$ ($K = 0$), positive equilibrium $x_0 = (1, 1, 1, 1, 1)$, $\kappa_0 = (8, 2, 4, 4, 1, 8, 1, 1)$, and cross-section `ce584CS`, where $\tilde{g}_K$ satisfies `SatisfiesB1`, `solvabilityMap` $f_1$ exhibits an unfolded cusp bifurcation (satisfying B2, B4, and B5), $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$, and $\tilde{g}_K$ admits neither a nondegenerate nor an unfolded cusp bifurcation.
- **Sharp characterization**: Formalized with `paramDerivSnd ... ≠ 0` in `Papers.arxiv_2609_07265.thmPtoricquad_iff_of_paramDeriv_snd_ne_zero` (and Remark 28 generalization `Papers.arxiv_2609_07265.thmPtoricquad_general_iff`).

### 3. Example 2 (`FoldCusp.tex:164`): Exponent in Rate Constant $\kappa_4$

- **Printed formula**: Line 164 prints $\kappa_4 = \frac{8\gamma}{\alpha^2 \beta^2}$.
- **Mathematical note**: From $\theta_2 = \kappa_1^2/(\kappa_2 \kappa_3)$, $\theta_3 = \kappa_2/\kappa_4 = \alpha^3 \theta_2 / 8$ (`FoldCusp.tex:158, 160`), and $z = \alpha^2 \beta (2 - \alpha)/8$ (`FoldCusp.tex:168`), substitution of $\kappa_1 = \frac{2\gamma}{(1-3\alpha)\beta}$, $\kappa_2 = \frac{\gamma}{\beta}$, and $\kappa_3 = \frac{4\gamma}{(1-3\alpha)^2 \beta^2}$ yields $\theta_2 = \beta/\gamma$, $\theta_3 = \frac{\alpha^3 \beta}{8\gamma}$, and hence $\kappa_4 = \frac{8\gamma}{\alpha^3 \beta^2}$.
- **Machine-checked counterexample**: `Papers.arxiv_2609_07265.ex342b_printed_line164_counterexample` (`Example342b.lean`) checks at $(\alpha, \beta, \gamma) = (1/4, 1, 1)$ that the printed formula gives $\kappa_0 = (8, 1, 64, 128)$ and $x_0 = (3/64, 3/64, 7/512)$ with `massActionMap ex342bNetwork (x₀, k₀) ≠ 0`.
- **Amended characterization**: Using $\kappa_4 = \frac{8\gamma}{\alpha^3 \beta^2}$, the complete iff cusp characterization is proved in `Papers.arxiv_2609_07265.ex342b_cusp_iff`.

### 4. Appendix A.4, Claim 3 (`FoldCusp.tex:1343`, Proof Sketch of Proposition 9): $B^{(\Psi)}$ Cross-Terms

- **Printed sub-identities**: The proof sketch writes $C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q)$ and $B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h)$ separately before forming $C^{(\hat{f})}(q, q, q) - 3 B^{(\hat{f})}(q, h)$.
- **Mathematical note**: For $\hat{f}(y, \beta) = \Psi(F(y, \beta), \beta) - \Psi(G(y, \beta), \beta)$ with $F(p_0) = G(p_0)$, $M_0 = \Psi_y$, and $q \in \ker J^{(f)}$, differentiating produces second-order $\Psi_{yy}$ cross-terms:
  $$C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q) + 3 B^{(\Psi)}(F_y q, B^{(f)}(q, q)), \qquad B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h) + B^{(\Psi)}(F_y q, J^{(f)} h)$$
  (`Papers.arxiv_2609_07265.diffeoBothSides_cubicForm_diag`, `Papers.arxiv_2609_07265.diffeoBothSides_quadForm_right`). When $J^{(f)} h = B^{(f)}(q, q)$, those two $B^{(\Psi)}$ terms cancel identically in $C^{(\hat{f})}(q, q, q) - 3 B^{(\hat{f})}(q, h) = M_0[C^{(f)}(q, q, q) - 3 B^{(f)}(q, h)]$ (`Papers.arxiv_2609_07265.diffeoBothSides_cuspDiff`), so Proposition 9 holds without modification (`Papers.arxiv_2609_07265.diffeoBothSides_fold_cusp`).
- **Machine-checked counterexample**: `Papers.arxiv_2609_07265.diffeoBothSides_claim3_subidentities_counterexample` (`DiffeoBothSides.lean`) constructs smooth quadratic maps on $\mathbb{R}^2$ satisfying all hypotheses of Proposition 9 for which both individual sub-identities fail while the cusp combination holds.

### 5. Minor Editorial Notes (Do Not Affect Claim Validity)

- **Condition B5 parameter index bound (`FoldCusp.tex:316`)**: Prints $i, j \in \{1, \ldots, n\}$ where parameter indices run over $1, \ldots, m$ (`i j : Fin m` in `BifurcationConditions.lean`).
- **Example 3 coefficient indices (`FoldCusp.tex:203`)**: Prose refers to $p_1, \ldots, p_4$ instead of $p_0, \ldots, p_3$ defined at line 201 (`ex664P0`–`ex664P3` in `Example664AltEq.lean`).
- **Example 4 (revisited) internal cross-reference (`FoldCusp.tex:586`)**: Cites Proposition 11(b) when referring to the parameter-count obstruction of Proposition 11(d) (`ex363_no_unfolded_cusp` via `prop_natural_d_cusp` in `ExamplesHigherDim.lean`).
- **Appendix A.2, Claim 9 (`FoldCusp.tex:1299`)**: Prose notes $h_2 = B^{(\phi)}(q_1, q_1) + \phi_x h_1$, whereas $g(x, y, \beta) = y - \phi(x, \beta)$ gives $h_2 = \phi_x h_1 - B^{(\phi)}(q_1, q_1)$; this sign cancels identically in the combination $C^{(F)}(q, q, q) - 3 B^{(F)}(q, h)$ (`elimination_cuspDiff_triangular` in `EliminationClaims.lean`).

## Source & Attribution

- **Title**: *On the computation of fold and cusp bifurcations in mass action networks via dual equations*
- **Author(s)**: Murad Banaji
- **Copyright**: Copyright © 2026 Murad Banaji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07265v1 (`arXiv:2609.07265v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers

The formalization reuses shared carriers and calculus/matrix infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`:
- `ODE.MassActionNetwork`, `ODE.powerLawMonomial`, `ODE.powerLawRate`, `ODE.powerLawDrift` (`PaperLib.Analysis.ODE.MassAction`, `PaperLib.Analysis.ODE.PowerLawKinetics`)
- `Matrix.IsInnerInverse`, `Matrix.IsMoorePenroseInverse` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`)
- Higher-order Fréchet derivative composition, symmetric multilinear forms, Banach-space implicit function existence, and $4 \times 4$ characteristic polynomial / rank lemmas (`Mathlib`, `TauCeti.Analysis.Calculus.*`, `TauCeti.LinearAlgebra.Matrix.*`).

## Module Guide

All 26 submodules are publicly re-exported by [`Papers/arxiv_2609_07265.lean`](Papers/arxiv_2609_07265/):

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `TaylorDefs` | §3.2 Derivatives and Taylor coefficients | `stateJac`, `paramDeriv`, `paramPartial`, `dirParamDeriv`, `quadForm`, `cubicForm`, `dirParamStateJac` |
| `BifurcationConditions` | §3.4 Conditions B0–B5, remarks, fold/cusp predicates | `SatisfiesB0`–`SatisfiesB5`, `HasNondegenerateFoldAt`, `HasUnfoldedFoldAt`, `IsPotentialCuspPointAt`, `HasNondegenerateCuspAt`, `HasUnfoldedCuspAt` |
| `Reparameterisation` | §3.3 Proposition 1 | `reparam_bifurcationFun`, `reparam_satisfiesB0`–`reparam_satisfiesB5`, `reparam_fold_cusp` |
| `LinearPrefactor` | §3.5 Proposition 8 & App. A.3 | `prefactorSlice_satisfiesB0`–`B5`, `prefactor_fold_cusp`, `scalarPrefactor_fold_cusp` |
| `DiffeoBothSides` | §3.5 Proposition 9 & App. A.4 | `diffeoBothSides_cuspDiff`, `diffeoBothSides_fold_cusp`, `diffeoBothSides_claim3_subidentities_counterexample` |
| `CoordChange` | CLM invariance, §3.5 Proposition 6 & App. A.1 | `clmEquiv_satisfiesB0`–`B5`, `coord_satisfiesB0`–`B5`, `coord_fold_cusp` |
| `EliminationClaims` | §3.5 existence & App. A.2 Claims 1–5, 7–10 | `elimReduced`, `elimGraph`, `elimTriangular`, `exists_implicit_elimination`, `elimination_cuspDiff_triangular` |
| `VariableElimination` | §3.5 Proposition 7 & App. A.2 Claim 6 | `elimination_reduced_satisfiesB0`–`B5`, `elimination_fold_cusp`, `elimination_fst_fold_cusp` |
| `MassActionDefs` | §3.1, §4.1, §5.1 (`g` derivatives), Remark 10 | `PosOrthant`, `massActionMap`, `stoichRestrictedMap`, `posStoichClass`, `IsDegenerateEquilibrium`, `HasRank`, `IsFullRankNetwork`, `IsQuadraticNetwork`, `IsBimolecularNetwork` |
| `PartitionsAndMatrices` | §4.2 partitions/matrices, `IsPOverdetermined`, §4.4 Lemma 13 | `ReactionPartition`, `NetworkFactorsOver`, `IsSolvabilityMatrix`, `IsSourceKernelMatrix`, `IsAugGenInverse`, `IsConservationMatrix`, `IsPToric` |
| `NaturalCoordinates` | §4.3 Equation (9), Proposition 11(a)–(d), Example 4 formalization note | `augGenInvAndW`, `naturalCoordMap`, `naturalOuterMatrix`, `naturalInnerODE`, `prop_natural`, `prop_natural_b_literal_ker_eq_counterexample` |
| `FluxAndAltDefs` | §4.4 flux cone, cross-sections, `F`, `f_K` | `posFluxCone`, `FluxCrossSection`, `exists_fluxCrossSection`, `equilibriumParam`, `solvabilityMap`, `altEqBlockMap`, `altEqMap`, `altEq_dim_eq` |
| `AlternativeDerivatives` | §4.4 & §5.1 derivatives of `F` and `f_K` | `stateJac_altEqBlockMap`/`Map`, `dirParamStateJac_altEq*`, `quadForm_altEq*`, `cubicForm_altEq*` |
| `AlternativeEquations` | §4.4 Theorem 14 & Remark 15 | `equilibriumParam_bijOn`, `ker_stateJac_altEqBlockMap_equiv`, `satisfiesB0_stoichRestrictedMap_iff_altEqMap`, `IsPIndependentSources` |
| `SubspaceLemmas` | §5.1–5.2 shorthand vectors, subspaces, Lemma 19 | `vHatOf`, `vOf`, `wOf`, `subspaceA`, `subspaceY`, `subspaceZ`, `subspaceM`, `lemM1M2M3` |
| `TransferAndFoldLemmas` | §5.2–5.3 Lemmas 20–23 | `lembasic`, `lemtransfer`, `lemB2_equiv`, `lemB2`, `lemB3_equiv`, `lemB3` |
| `CuspBifurcationLemmas` | §5.3 Lemmas 24–25 | `lemB4_equiv`, `lemB4`, `lemB5_fst`, `lemB5_snd`, `lemB5` |
| `MainTheorem` | §5 Theorem 16 | `lemB2_altEqMap`–`lemB5_altEqMap`, `foldcuspmain_altEqBlockMap`, `foldcuspmain_altEqMap`, `foldcuspmain` |
| `FullRankCorollaries` | §6.1 Proposition 26(i)–(iii) | `fullRank_stoichRestrictedMap_fold_cusp`, `propfull1_i`, `propfull1_ii`, `propfull1_iii`, `propfull1` |
| `PToricQuadCorollaries` | §6.2 Proposition 27, Remark 28, Corollary 29 | `paramDerivSnd`, `thmPtoricquad_forward`, `thmPtoricquad_iff_of_paramDeriv_snd_ne_zero`, `propnnn1_i`, `propnnn1_ii`, `propnnn1` |
| `PToricQuadCounterexample` | §6.2 Situation (iii) converse sharpness | `ce584Network`, `paramDerivSnd_ce584_eq_zero`, `thmPtoricquad_converse_counterexample` |
| `ExamplesPlanarAndThreeDim` | §2 & §4.4 Example 1, Bogdanov–Takens remark | `ex1Network`, `ex1AltPoly`, `ex1_equilibria_dichotomy`, `ex1_unfolded_fold_iff` |
| `Example342b` | §2 Example 2 cusp parameterization & line 164 formalization note | `ex342bNetwork`, `ex342b_satisfiesB1_of_degenerate`, `ex342bPoly`, `ex342b_cusp_iff`, `ex342b_printed_line164_counterexample` |
| `ExamplesHigherDim` | §2 & §4.3 Example 3 `SatisfiesB1`, Example 4, Example 5 | `ex664Network`, `ex664Z`, `ex664_satisfiesB1_of_degenerate`, `ex363Network`, `ex363_no_unfolded_cusp`, `ex5Network`, `ex5_no_unfolded_cusp` |
| `Example664AltEq` | §2 Example 3 dual setup, Equation (3), cubic reduction | `ex664Partition`, `ex664CS`, `ex664Theta`, `ex664AltEq`, `ex664MuPhi`, `ex664Cubic`, `ex664Cubic_conditions_iff`, `ex664Cubic_auto_unfolding` |
| `Example664Reduction` | §2 Example 3 equilibrium reduction & numerical witnesses | `ex664_altEq_fold_cusp_iff`, `ex664_cubic_fold_cusp_iff`, `ex664_equilibrium_reduction_iff`, `ex664_posEquilibrium_to_cubic`, `ex664_unfolded_cusp_witness`, `ex664_unfolded_fold_witness` |

## Source Notes & Discrepancies

Full mathematical details, verified counterexamples, and amended statements are recorded in `## Formalization Notes`:
- **Proposition 11(b)** (`FoldCusp.tex:558, 567`): literal kernel equality has a counterexample formalized in `Papers.arxiv_2609_07265.prop_natural_b_literal_ker_eq_counterexample`; the exact diagonal-scaling transport is proved in `Papers.arxiv_2609_07265.prop_natural_b_ker_map` and `Papers.arxiv_2609_07265.prop_natural_b_ker_equiv`.
- **Proposition 27** (`FoldCusp.tex:1175–1191`): the forward direction holds unconditionally (`Papers.arxiv_2609_07265.thmPtoricquad_forward`), while the converse fails in Situation (iii) ($\partial_\mu f_2 = 0$), as witnessed in `Papers.arxiv_2609_07265.thmPtoricquad_converse_counterexample`; the sharp equivalence under `paramDerivSnd ... ≠ 0` is proved in `Papers.arxiv_2609_07265.thmPtoricquad_iff_of_paramDeriv_snd_ne_zero`.
- **Example 2** (`FoldCusp.tex:164`): the printed rate $\kappa_4 = 8\gamma/(\alpha^2\beta^2)$ fails equilibrium at $(1/4, 1, 1)$ (`Papers.arxiv_2609_07265.ex342b_printed_line164_counterexample`); the corrected formula $\kappa_4 = 8\gamma/(\alpha^3\beta^2)$ yields the complete cusp characterization `Papers.arxiv_2609_07265.ex342b_cusp_iff`.
- **Appendix A.4 Claim 3** (`FoldCusp.tex:1343`): the intermediate separate identities omit $B^{(\Psi)}$ cross-terms (`Papers.arxiv_2609_07265.diffeoBothSides_claim3_subidentities_counterexample`), which cancel identically in $C^{(\hat{f})}(q,q,q) - 3 B^{(\hat{f})}(q,h)$ (`Papers.arxiv_2609_07265.diffeoBothSides_cuspDiff`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_07265
lake exe axioms --module Papers.arxiv_2609_07265
```
