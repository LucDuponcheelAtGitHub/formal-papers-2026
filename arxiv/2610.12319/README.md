# Lean 4 Formalization of `arXiv:2610.12319v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Brian Hennessy, Nikola Popović, and Zak Sattar, *"A minimal model for rate-induced tipping to extinction"* (`arXiv:2610.12319v1`, compiled source `main.tex`).

## Source & Attribution

- **Title**: *A minimal model for rate-induced tipping to extinction*
- **Author(s)**: Brian Hennessy, Nikola Popović, Zak Sattar
- **Copyright**: Copyright © 2026 Brian Hennessy, Nikola Popović, Zak Sattar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12319 (`arXiv:2610.12319v1`); arXiv q-bio.PE / math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2610_12319`.
- Every theorem, proposition, lemma, corollary, and proof is verified with zero `sorry`s under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero additional conjecture axioms or external axiomatized theorems.
- **Proof-step note (Proposition 8, item 1)**: In the proof of Proposition 8, item 1 (`main.tex:548, 552`), the manuscript asserts $\phi_{\min,\delta} > \phi^*(a, r)$ for $r < r_{\mathrm{crit}}(a, \delta)$, which does not hold near $r_{\mathrm{crit}}(a, \delta)$. We formalize a real-carrier counterexample witness (`erratum_prop5_proof_phiMinDelta_lt_phiStar`) and prove Proposition 8, item 1 (`prop5_tracking`) unconditionally via a two-stage separatrix-plus-fold argument. See [Formalization Notes](#formalization-notes).
- **Contextual & numerical discussions**: Empirical numerical simulations, MATLAB/bisection illustrations ($\beta(r)$ in Eq. (20) at $a = 0.5$, $\delta = 0.05$, $\varepsilon = 0.001$ in Figures 1–5), and the heuristic Section 5/6 discussion of maximal canards $\Gamma_\varepsilon$ for $\varepsilon > 0$ (citing Szmolyan–Wechselberger, `main.tex:365`) are contextual narrative rather than proved claims in the manuscript; all formal definitions, theorems, propositions, corollaries, asymptotic formulas, and mathematical remarks in `main.tex` are formalized.
- **Identifier naming convention**: In `main.tex`, `prop`, `lemma`, `remark`, and `cor` share a single numbering counter, so the compiled theorem numbers are Lemma 1, Remark 2, Proposition 3, Proposition 4, Remark 5, Proposition 6, Proposition 7, Proposition 8, Remark 9, and Corollary 10. Some Lean declaration prefixes (`prop1_*`–`prop5_*`) follow the source LaTeX label numbering; the correspondence table below maps every compiled paper number to its Lean declarations.

## Module Map

| Module | File | Content |
| --- | --- | --- |
| Umbrella | [`Papers/arxiv_2610_12319.lean`](Papers/arxiv_2610_12319/) | Re-exports all 10 submodules |
| Model | [`Model.lean`](Papers/arxiv_2610_12319/Model.lean) | Dimensional ODE Eq. (2), nondimensionalization to Eqs. (3) and (6), quadrant invariance, Eqs. (4), (5), and (7), $S_0^0, S_0^1$, $F$, $O, P_1, P_2, S$ |
| GeometricAnalysis | [`GeometricAnalysis.lean`](Papers/arxiv_2610_12319/GeometricAnalysis.lean) | Lemma 1, Proposition 3 (Eq. (8)), Proposition 4, Remarks 2 and 5 (degeneracy/bifurcation remarks), 2D slow/fast bistability |
| RampedSystem | [`RampedSystem.lean`](Papers/arxiv_2610_12319/RampedSystem.lean) | Extended 3D ramped systems (Eqs. (9)–(12)), Proposition 6 (Eq. (13)), Eq. (14), Proposition 7 root classification |
| FoldedSaddle | [`FoldedSaddle.lean`](Papers/arxiv_2610_12319/FoldedSaddle.lean) | $FS_{\phi,r}$ second-order $r \to 0^+$ asymptotics (Eq. (15)), $O(r^3)$ refinements, monotonicity, continuity |
| FoldedSaddleSpectral | [`FoldedSaddleSpectral.lean`](Papers/arxiv_2610_12319/FoldedSaddleSpectral.lean) | Desingularized Jacobian $J$, saddle instability, eigenvalues $\lambda_\pm$ (Eq. (16)), eigenvectors $\mathbf{v}_\pm$ (Eq. (17)) |
| FoldedSaddleSeparatrix | [`FoldedSaddleSeparatrix.lean`](Papers/arxiv_2610_12319/FoldedSaddleSeparatrix.lean) | Stable manifold $W^s(FS_{\phi,r}) = \Gamma_0$ (`sepPhi`), global continuation past $u = 1$, `phiCross` |
| CanardCrossing | [`CanardCrossing.lean`](Papers/arxiv_2610_12319/CanardCrossing.lean) | Finite-time crossing of $\Gamma_0$ across $F_\phi$ from $S_{0,\phi}^{1,a}$ onto $S_{0,\phi}^{1,r}$ (`HasCanardCrossing`) |
| SeparatrixAsymptotics | [`SeparatrixAsymptotics.lean`](Papers/arxiv_2610_12319/SeparatrixAsymptotics.lean) | Strict monotonicity, continuity, and quadratic $r \to 0^+$ expansion of $\phi_{\mathrm{cross}}(a, r)$ |
| TippingThresholds | [`TippingThresholds.lean`](Papers/arxiv_2610_12319/TippingThresholds.lean) | `rCrit`, `cor_critical_rate` (Corollary 10, Eq. (19)), `rCrit_asymptotic` (Eq. (18)), fold expansion (`main.tex:550`), `erratum_prop5_proof_phiMinDelta_lt_phiStar`, Remark 9 & Section 5 remarks |
| RateInducedTipping | [`RateInducedTipping.lean`](Papers/arxiv_2610_12319/RateInducedTipping.lean) | Proposition 8: `prop5_tracking`, `prop5_canard`, `prop5_tipping`, `prop5_fast_fiber_to_critManifold0`, `prop5_extinction_on_critManifold0`, `prop5_critical_rate` |

## Source Correspondence

| Compiled Source Statement / Equation (`main.tex`) | Primary Lean Declaration(s) |
| --- | --- |
| Eqs. (2), (3), (6) (dimensional & dimensionless slow/fast systems) | `dimVecField`, `slowVecField`, `fastVecField`, `nondimEquiv_of_dimSol`, `dimEquiv_of_nondimSol` |
| Eqs. (4), (5), (7) (reduced problem, critical manifold, layer problem) | `layerVecField`, `critManifold0`, `critManifold1`, `foldPoint`, `eqO`, `eqP1`, `eqP2`, `eqS` |
| Lemma 1 | `lem1_normalHyperbolicity`, `lem1_foldPoint_globalMax` |
| Proposition 3 (Eq. (8)) | `prop1_reducedFlow_critManifold0`, `prop1_reducedFlow_critManifold1`, `prop1_lift_critManifold1` |
| Proposition 4 | `prop2_stability_O`, `prop2_stability_P1`, `prop2_stability_P2`, `prop2_stability_S` |
| Remarks 2 & 5 (Sec. 3) & 2D bistability | `remark_intersection_outside_nonneg`, `remark_degenerate_case`, `remark_Pi_ne_foldPoint`, `remark_eqS_foldPoint_iff`, `remark_eqS_eq_eqP2_iff`, `slowVecField_bistable`, `fastVecField_bistable` |
| Eqs. (9)–(12) (extended 3D ramped slow, reduced, fast, and layer systems) | `rampedSlowVecField`, `rampedFastVecField`, `rampedLayerVecField`, `rampedFast_of_rampedSlow_sol`, `rampedSlow_of_rampedFast_sol` |
| Proposition 6 (Eq. (13)) | `rampedReducedPreyFlow`, `rampedReducedFlow`, `prop3_rampedReducedFlow`, `prop3_lift_critManifold1` |
| Eq. (14) & Proposition 7 (Eqs. (15)–(17)) | `desingVecField`, `desing_rescaling_relation`, `prop4_foldedSaddle_classification`, `fsUPlus_asymptotic`, `fsPhiPlus_asymptotic`, `fsLambda_properties`, `fsVecMinus_eigenvector`, `fsVecPlus_eigenvector`, `prop4_foldedSaddle_asymptotics_and_linearization` |
| $W^s(FS_{\phi,r}) = \Gamma_0$ & $\phi_{\mathrm{cross}}$ | `IsSeparatrixGraph`, `sepPhi`, `phiCross`, `canardCrossing_reducedFlow`, `exists_canardCrossing_extCritManifold1`, `phiCross_asymptotic2` |
| Proposition 8 (Eq. (18)) | `rCrit`, `prop5_tracking`, `prop5_canard`, `prop5_tipping`, `prop5_fast_fiber_to_critManifold0`, `prop5_extinction_on_critManifold0`, `prop5_critical_rate` |
| Corollary 10 (Eq. (19)) | `rCritApprox2`, `rCrit_sub_approx2_bound`, `cor_critical_rate` |
| Remark 9 (Sec. 5) & Appendix A.6 proof-step note (`main.tex:361, 420, 550, 552`) | `remark_totalBiomass_max_at_phiMin`, `remark_tipping_as_a_to_one`, `prop5_fold_perturbation_asymptotic`, `erratum_prop5_proof_phiMinDelta_lt_phiStar` |

## Formalization Notes

This section logs mathematical details and proof-step adjustments identified while formalizing Brian Hennessy, Nikola Popović, and Zak Sattar, *"A minimal model for rate-induced tipping to extinction"* (`arXiv:2610.12319v1`, compiled source `main.tex`).

### Case 1: Minor Proof-Step Inequality in the Proof of Proposition 8, Item 1 (`main.tex:548, 552`)

- **Location**: `main.tex`, lines `548` and `552` (Appendix A.6, *Proof of Proposition 8*, item 1; `arXiv:2610.12319v1`).
- **Source Claim**: When arguing that for $0 < r < r_{\mathrm{crit}}(a, \delta)$ the reduced trajectory $\gamma_I$ initiated at $I = (1, (1 - \phi_{\min,\delta})(1 - a), \phi_{\min,\delta})$ stays bounded away from the fold line $F_\phi$, the text states:
  - Line `548`: *"For $r<r_{\rm crit}$, $I$ lies ``above'' $W^{\rm s}(FS_{\phi,r})$, with $\phi>\phi^\ast$."*
  - Line `552`: *"the term in curly brackets is zero for $\phi=\phi^\ast$ and negative for $\phi>\phi^\ast$; in particular, since $r<r_{\rm crit}$, $\phi_{\rm min,\delta}>\phi^\ast$. Therefore, $\dot{u}|_{u=u_F{(\phi)+\rho}}>0$"*.
- **Discrepancy**: The inequality $\phi_{\min,\delta} > \phi^*(a, r)$ does not hold for $r < r_{\mathrm{crit}}(a, \delta)$ close to $r_{\mathrm{crit}}(a, \delta)$. On $S_{0,\phi}^{1,a}$, the folded-saddle stable manifold $W^{\rm s}(FS_{\phi,r})$ has strictly negative slope $d\phi/du < 0$, so its crossing at $u = 1$ lies strictly below the folded saddle coordinate:
  $$\phi_{\mathrm{cross}}(a, r) < \phi^*(a, r)$$
  (proved in `Papers.arxiv_2610_12319.phiCross_bounds`). At $r = r_{\mathrm{crit}}(a, \delta)$, $\phi_{\min,\delta} = \phi_{\mathrm{cross}}(a, r_{\mathrm{crit}}(a, \delta)) < \phi^*(a, r_{\mathrm{crit}}(a, \delta))$. By continuity of $r \mapsto \phi^*(a, r)$ (`fsPhiPlus_continuousOn`), there exists a non-empty open interval $(r_0, r_{\mathrm{crit}}(a, \delta)) \subset (0, r_{\mathrm{crit}}(a, \delta))$ on which
  $$\phi_{\min,\delta} < \phi^*(a, r) \quad\text{and}\quad Q(a, r, \phi_{\min,\delta}) > 0,$$
  where $Q(a, r, \phi) = (1 - a\phi)(1 - (2 - a)\phi) + 2r(1 + a\phi)$ is the curly-bracket factor at line `550`, so the $\rho^{-1}$ coefficient of $\dot{u}|_{u=u_F(\phi)+\rho}$ near $\phi = \phi_{\min,\delta}$ is actually negative rather than positive.
- **Formalized Counterexample Witness**:
  - `Papers.arxiv_2610_12319.erratum_prop5_proof_phiMinDelta_lt_phiStar` (`Papers/arxiv_2610_12319/TippingThresholds.lean`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves that for every $a \in (0, 1)$ and $\delta \in (0, \delta_{\mathrm{crit}}(a))$, there exists $r_0 \in [0, r_{\mathrm{crit}}(a, \delta))$ such that for every $r \in (r_0, r_{\mathrm{crit}}(a, \delta))$, one has $0 < r < r_{\mathrm{crit}}(a, \delta)$, $\phi_{\min,\delta} < \phi^*(a, r)$, and `0 < foldPerturbFactor a r (phiMinDelta a δ)`.
- **Truthful Repair**: Proposition 8, item 1 itself remains completely true. Because $r < r_{\mathrm{crit}}(a, \delta)$ implies $\phi_{\min,\delta} > \phi_{\mathrm{cross}}(a, r)$, the initial condition $I$ lies strictly above the invariant separatrix $W^{\rm s}(FS_{\phi,r})$, which keeps $\gamma_I$ bounded away from $F_\phi$ across $[\phi_{\min,\delta}, \phi^*(a, r)]$ until $\phi$ reaches $\phi_{\mathrm{join}} = \max(\phi_{\min,\delta}, \phi^*(a, r))$; beyond $\phi^*(a, r)$, the fold-perturbation repulsion (`rampedReducedPreyFlow_pos_near_fold`) takes over. This complete repaired proof is formalized in `Papers.arxiv_2610_12319.prop5_tracking` (`Papers/arxiv_2610_12319/RateInducedTipping.lean`).
