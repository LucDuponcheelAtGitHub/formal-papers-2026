# Long Time Behaviour of the Two-Component Becker--Döring System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jens Scholten's paper *Long Time Behaviour of the Two-Component Becker--Döring System* (`arXiv:2609.29891v2`), carried out completely inside `namespace Papers.arxiv_2609_29891` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Long Time Behaviour of the Two-Component Becker--Döring System*
- **Author(s)**: Jens Scholten
- **Copyright**: Copyright © 2026 Jens Scholten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29891 (`arXiv:2609.29891v2`, arXiv `math.AP`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Compiled source coverage (`arXiv:2609.29891v2`)**:
  - Formalizes every definition, notation, lemma, proposition, theorem, corollary, and concrete example compiled from `paper.tex` (`Introduction.tex`, `DissipationEstimates.tex`, `LogSobolevInequality.tex`, `mInfty.tex`, `Supercriticality.tex`, `MainTheorem.tex`, `appendix.tex`, and their compiled `\input` subfiles).
  - External results cited by the paper for the two-component Cauchy problem, entropy dissipation inequality, steady-state variational selection, minimizing sequences, relative-entropy semicontinuity, and Slemrod's one-component convergence theorem (Theorems 1.2, 1.3, 1.5, 1.7, Lemma 2.15, and Theorem 3.10) are proved from first principles within this formalization rather than assumed as hypotheses.
  - **Heuristic remarks and figures**: Continuous heuristic calculations in Remarks `hardy` (`remarks/hardy.tex`) and `eresContinuous` (`remarks/eresContinuous.tex`) motivate the discrete arguments; their rigorous discrete counterparts are formalized (`TreePoincare.hardyInequality` for Theorem 2.8, and `Appendix.pathVisitProb` together with `pathVisitProb_backward_step`, `pathVisitProb_forward_step`, `sum_omegaEq_pathVisitProb`, and `pathVisitProb_adjoint_identity` for the path visit kernel). Remark `straightLineIsNotGood` (`remarks/straightLineIsNotGood.tex`) is formalized both in its continuous rate form (`linearEdgeRate_sign_change_of_crit`, `exists_concave_linearEdgeRate_gt_one`) and in its discrete spanning-tree blowup form (`straightLineIsNotGood`, `exists_concave_straightLine_blowup`). The spanning-tree, cut-off construction, and phase-portrait diagrams (`GraphWithSpanningTree`, `constructionFull`, `constructioncHat`, `longTime`, `longTimeMultiplicative`) correspond directly to the definitions and theorems in `SpanningTrees`, `CutoffConcavity`, `StandardCoefficients`, `MultiplicativeCoefficients`, `CriticalLine`, and `MainTheorem`.
  - **Statement adjustments**: Two compiled statement adjustments (in Definition 1.1 condition ii) at `definitions/mcBDSolutions.tex:6` and in Equation `(2.6)` at `LogSobolevInequality.tex:72–74`) are documented with compiling Lean counterexamples and repaired formulations under `## Formalization Notes` below, together with five minor typographical index/notation adjustments (`mInfty.tex:23`, Equation `(1.21)` at `Introduction.tex:200–202`, `examples/standardCoeffApplicable.tex:8`, `corollaries/regionOfExistencePhi.tex:3`, and `MainTheorem.tex:80,82`).

## Architecture & Source Mapping

Module directory: `Papers/arxiv_2609_29891/*.lean` (`Papers.arxiv_2609_29891`, with headline leaf modules `MainTheorem`, `OneComponent`, `SlemrodTheorem`, and `Appendix`).

### 1. Phase Space, Mild Solutions, Cauchy Theory & Entropy Dissipation

| Source item (`arXiv:2609.29891v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| $\Omega$, $\Delta_r$, $\Delta_s$, $X^+$, $X^+_{\rho,\sigma}$, fluxes $J_{r,s}, \dot{J}_{r,s}$ (`Introduction.tex:59–63`, §1.2–1.3) | `Defs.lean` | `Omega`, `omegaLe`, `omegaEq`, `delr`, `dels`, `bdNorm`, `typeIMass`, `typeIIMass`, `InXPlus`, `InXPlusMass`, `fluxR`, `fluxS` |
| Definition 1.1 (`definitions/mcBDSolutions.tex`) | `Defs.lean`, `MildSolutions.lean` | `IsMildSolution`, `IsGlobalMildSolution`, `IsLiteralMildSolution`, `not_exists_isLiteralMildSolution_pureFrag` |
| Weak form `(1.6)`, mass conservation (`Introduction.tex` §1.2–1.3) | `MildSolutions.lean` | `mcBD_weak_form`, `typeIMass_eq_of_isMildSolution`, `typeIIMass_eq_of_isMildSolution` |
| Finite-dimensional truncated ODE (`mcBDCauchy`, `entropyInequality`) | `TruncatedODE.lean`, `SuperlinearWeight.lean`, `LimitPassage.lean`, `SubseqCompactness.lean` | `TruncatedSolution`, `exists_truncatedSolution`, `exists_superlinear_weight`, `exists_subseq_isGlobalMildSolution_of_truncated` |
| Theorem 1.2 (`mcBDCauchy`, `Introduction.tex`) | `CauchyProblem.lean` | `mcBDCauchy`, `mcBDCauchy_mass_conservation` |
| Strict positivity on $(0, \infty)$ (`Introduction.tex`, line 99) | `StrictPositivity.lean` | `strictPos_of_isMildSolution` |
| Detailed balance, $V$, $D$, $\bar{c}$, $D^{N,1}$, $\mathcal{E}$, $H$ (`Introduction.tex` §1.3–1.4, `definitions/{regionOfExistence,relativeEntropy}.tex`) | `Defs.lean`, `SteadyState.lean` | `SatisfiesDetailedBalance`, `freeEnergy`, `dissipation`, `cbar`, `dnlin`, `dissipation_ge_dnlin`, `equil`, `regionOfExistence`, `psi`, `relEntropy`, `relEntropyOn`, `relEntropyTrunc` |
| Theorem 1.3 (`entropyInequality`, `Introduction.tex`) | `EntropyDissipation.lean` | `entropyInequality`, `entropyInequality_intervalIntegral`, `entropyInequality_relEntropy`, `exists_mild_solution_relEntropy` |
| Theorem 1.5 (`steadyStateLimit`, `Introduction.tex`) | `SteadyState.lean` | `IsSteadyStateLimit`, `IsSteadyStateLimit.masses_le`, `steadyStateLimit` |
| Theorem 1.7 (`steadyStateMinimising`, `Introduction.tex`) | `EntropySemicontinuity.lean` | `inXPlusMass_nonempty`, `sInf_relEntropy_eq_zero`, `steadyStateMinimising` |

### 2. Timescale, Small-Monomer Bound & Discrete Logarithmic Sobolev Inequality

| Source item (`arXiv:2609.29891v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Lemma 2.1 (`timescale`, `DissipationEstimates.tex`) | `Timescale.lean` | `IsMildSolution.aemeasurable_dissipation_Icc`, `tailCoagSup`, `timescale_ennreal`, `timescale`, `timescale_intervalIntegral` |
| Boundary combinatorics `(2.1)`, Theorem 2.2 (`dissipationSmallMon`) | `Defs.lean`, `DissipationWeights.lean` | `HasBoundaryCombBounds`, `exists_dnlin_ge_of_small_monomer` |
| Notation 2.4 (`notations/treeStructure.tex`, `GraphWithSpanningTree.tex`) | `SpanningTrees.lean` | `TreeEdge`, `SpanningTree`, `er`, `es`, `eer`, `ees`, `treeWeight`, `treeProb`, `treeExpect`, `treePath`, `treeSubtree` |
| Lemmas 2.5–2.7 & Theorem 2.8 (`treeExpressions`, `treeEstimates`, `fubini`, `hardyInequality`) | `TreePoincare.lean` | `treeExpect_incomingEdgeVal_eq_diff`, `treeN`, `treeM`, `treeEstimates`, `treeExpect_fubini`, `hardyInequality` |
| Lemmas 2.9–2.10 (`derivativeSqrtPsi`, `growthL`) | `DissipationWeights.lean` | `psiLogWeight`, `strictMonoOn_psiLogWeight`, `sq_sqrt_psi_sub_le`, `psiLogWeight_le_mul_rpow` |
| Concavity condition `(2.6)`, Lemmas 2.11–2.12 (`eres`, `MNEstimates`) | `Defs.lean`, `LogSobolev.lean` | `IsLogConcaveLevel`, `IsLiteralLogConcaveLevel`, `not_exists_pos_edge_weights_literalConcave`, `canonicalEdgeEr`, `existsUnique_edge_weights_of_isLogConcaveLevel`, `frsWeight`, `MNEstimates_with_const`, `MNEstimates` |

### 3. Subcritical, Supercritical & Combined Dissipation Estimates

| Source item (`arXiv:2609.29891v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Assumption `(2.13)`, Lemmas 2.13–2.14 (`mnLimit`, `boundLemmaMNEstimate`) | `Defs.lean`, `SubcriticalDissipation.lean` | `HasLevelSumRatioLimit`, `mnLimit`, `boundLemmaMNEstimate` |
| Lemma 2.15 (`relativeEntropySemicontinuity`, `mInfty.tex`) | `EntropySemicontinuity.lean` | `equilOn`, `equilOn_spec`, `semicontGamma`, `relativeEntropySemicontinuity`, `relativeEntropySemicontinuity_le` |
| Theorem 2.16 (`dissipationSubcritical`, `mInfty.tex`) | `SubcriticalDissipation.lean` | `ofReal_sum_weighted_psi_le_dnlin`, `dissipationSubcritical` |
| Cut-off definitions $\hat{c}, \mathring{c}$, concavity conditions `(2.16)`–`(2.17)` (`Supercriticality.tex` §2.4.1–2.4.2) | `CutoffIndices.lean` | `isLogConcaveLevel_iff_concavityAss`, `isLogConcaveLevel_iff_constructionConcave`, `rStarLower`, `rStarUpper`, `rMaxRight`, `rMaxLeft`, `sStarLower`, `sMaxRight`, `sMaxLeft`, `chat`, `ccirc`, `ccirc_eq_chat_swap` |
| Lemmas 2.17–2.24 (`constructionIsConcave*`, `constructionLeftMaximum*`, `constructionmnBound*`, `constructionMNEstimate*`) | `CutoffConcavity.lean`, `CutoffConstruction.lean` | `constructionIsConcave`, `constructionLeftMaximum`, `constructionmnBound`, `constructionMNEstimate`, `constructionIsConcaveCirc`, `constructionLeftMaximumCirc`, `constructionmnBoundCirc`, `constructionMNEstimateCirc` |
| Assumption `(2.27)`, Lemma 2.25 & Propositions 2.26–2.27 (`maxQuotientLimit`, `maxcbarLimit`, `supercritIsApplicable`) | `Defs.lean`, `SupercriticalDissipation.lean` | `HasLevelMaxRatioLimit`, `maxQuotientLimit`, `mInf_eq_qInf`, `maxcbarLimit`, `supercritIsApplicable` |
| Theorem 2.28 (`dissipationSupercritical`) & Theorem 3.1 (`dissipationEstimate`) | `DissipationCombined.lean` | `dissipationSupercritical`, `dissipationEstimate` |

### 4. Main Theorems, Gibbs Reduction, Examples, Appendix & One-Component System

| Source item (`arXiv:2609.29891v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Theorem 3.2 (`longtimeMain`) & generalized kinetic bound (`MainTheorem.tex`) | `MainTheorem.lean` | `HasKineticRatioBound`, `longtimeMain_of_ratio`, `longtimeMain` |
| Example 3.3 (`multiplicativeCoeff`) | `MultiplicativeCoefficients.lean`, `MainTheorem.lean` | `multiplicativeQ`, `multiplicativeQGeneral`, `not_isLogConcaveLevel_multiplicativeQGeneral`, `not_isLiteralLogConcaveLevel_multiplicativeQGeneral`, `regionOfExistence_multiplicativeQ`, `steadyStateLimit_multiplicativeQ`, `multiplicativeCoeff`, `multiplicativeCoeff_longtimeMain` |
| Lemma 3.4 (`cbarDirac`) & Gibbs boundary/concavity estimates | `LaplaceMethod.lean` | `cbarDirac_level`, `cbarDirac`, `xiPhiGibbs`, `oneSubPsiGibbs`, `HasGibbsFreeEnergyDecomp.exists_qSecondDeriv` |
| Proposition 3.5 (`mainAssumptions`, `GibbsFreeEnergy` & `ξ_crit`) | `GibbsAssumptions.lean`, `GibbsFreeEnergy.lean` | `xiCrit`, `xiCrit_spec`, `gibbsRateLimit`, `rMax_localization_uniform`, `mainAssumptions` |
| Corollary 3.6 (`regionOfExistencePhi`), Example 1.8 (`standardCoeffApplicable`), Example 3.7 | `StandardCoefficients.lean` | `regionOfExistencePhi`, `standardPhi`, `standardQ`, `kelvinStandardQ`, `standardCoeffApplicable`, `standardCoeff_interior_regionOfExistence` |
| Propositions 3.8–3.9 (`criticalDirection`, `massConcentrationOnCritDirection`) | `CriticalLine.lean` | `criticalDirection`, `criticalDirection_eq_xiCrit`, `critDirectionGamma`, `massConcentrationOnCritDirection`, `massConcentrationOnCritDirection_ball` |
| Theorems 1.9–1.10 (`mainTheorem`, `dissipationEstimateIntro`) & droplet specializations | `MainTheorem.lean` | `dissipationEstimateIntro`, `mainTheorem`, `standardCoeff_mainTheorem`, `kelvinStandard_exists_longtime_solution`, `multiplicative_exists_longtime_solution` |
| Appendix (`appendix.tex`, `straightLineIsNotGood`, `eresContinuous`) | `Appendix.lean` | `linearEdgeRate`, `linearEdgeRate_sign_change_of_crit`, `exists_concave_linearEdgeRate_gt_one`, `continuousCanonicalEdge_mem_Icc_of_concave`, `straightLineIsNotGood`, `exists_concave_straightLine_blowup`, `pathVisitProb`, `pathVisitProb_adjoint_identity` |
| One-component system, binomial coloring reduction & condition `(3.4)` (`Introduction.tex` §1.1, §1.4, `MainTheorem.tex` §3.3) | `OneComponentDefs.lean`, `OneComponent.lean` | `OcIsGlobalMildSolution`, `ocEquil`, `ocLimitFugacity`, `binomialProj`, `binomialLift`, `satisfiesDetailedBalance_twoComp_iff`, `ocIsGlobalMildSolution_binomialProj`, `HasSlemrodMonoBound`, `HasImprovedOcCond`, `osc_hasImprovedOcCond_of_tendsto`, `osc_not_hasSlemrodMonoBound_of_tendsto`, `longtime_ocBD_new`, `longtime_ocBD_new_of_unique`, `osc_exists_longtime_solution` |
| Theorem 3.10 (`longtimeSlemrod`, `theorems/longtimeSlemrod.tex`) | `SlemrodEnergy.lean`, `SlemrodTheorem.lean` | `ocDissipation_binomialProj_le`, `ocRelEntropy_dissipation_of_unique`, `omegaLimit_eq_ocEquil`, `exists_tendsto_ocEquil_of_unique`, `longtimeSlemrod`, `bounded_unique_global_mild_solution`, `constBD_longtimeSlemrod_witness` |

## Intended-Domain Non-Vacuity Witnesses

Every main hypothesis bundle and convergence theorem is instantiated unconditionally on non-degenerate physical systems (under standard Lean axioms):

- `kelvinStandard_exists_longtime_solution` (`MainTheorem.lean`): standard two-component Kelvin/capillarity partition function `kelvinStandardQ` with $\beta \in (0, 1]$, power-law coagulation $a_{r,s} = \dot{a}_{r,s} = (r + s)^\alpha$ ($\alpha \in [0, 1]$), detailed-balance fragmentation `dbFragR`/`dbFragS`, and pure-monomer initial datum `monomerInit ρ σ`.
- `multiplicative_exists_longtime_solution` (`MainTheorem.lean`): multiplicative $\beta = 0$ partition function `multiplicativeQ` with power-law coagulation `powerCoag α`, detailed-balance fragmentation, and `monomerInit ρ σ`.
- `osc_exists_longtime_solution` (`OneComponent.lean`): parity-oscillating coagulation rate `oscA α` ($a_r = (1 + \mathbf{1}_{r \in 2\mathbb{N}}) r^\alpha$) with normalized Kelvin partition function `normKelvinQ zs` and `ocMonomerInit ρ`, satisfying `HasImprovedOcCond` and full convergence to equilibrium while strictly violating Slemrod's monotonicity bound `HasSlemrodMonoBound`.
- `constBD_longtimeSlemrod_witness` (`SlemrodTheorem.lean`): constant coagulation $a_r \equiv 1$ with `normKelvinQ zs` and `ocMonomerInit ρ`, proving uniqueness unconditionally via `bounded_unique_global_mild_solution` and satisfying every hypothesis of Theorem 3.10 (`longtimeSlemrod`).

## Formalization Notes

Two compiled statements in `arXiv:2609.29891v2` require minor index adjustments relative to the literal printed expressions so that the intended downstream theorems hold. Each is accompanied by a zero-`sorry` Lean counterexample (under standard Lean axioms) on data satisfying all standing assumptions, together with the repaired formulation and all downstream proofs. Five further routine typographical notation/index slips are also normalized to their intended mathematical forms.

### 1. Local $L^1_{\mathrm{loc}}$ Transition Condition in Definition 1.1 (`definitions/mcBDSolutions.tex:6`, `arXiv:2609.29891v2`)

- **Printed statement vs. intended mathematics**: Condition ii) of Definition 1.1 (`mcBDSolutions`) prints the transition integrability requirement as
  $$\int_0^t \sum_{r+s \ge 1} (a_{r,s} + \dot{a}_{r,s} + b_{r+1,s} + \dot{b}_{r,s+1}) c_{r,s}(\tau)\,\mathrm{d}\tau < \infty \quad \text{for all } t \in [0, T),$$
  multiplying the fragmentation coefficients $b_{r+1,s}$ and $\dot{b}_{r,s+1}$ by $c_{r,s}(\tau)$ rather than by $c_{r+1,s}(\tau)$ and $c_{r,s+1}(\tau)$ as in the flux definitions (`Introduction.tex:59–63`).
- **Counterexample (`Papers/arxiv_2609_29891/MildSolutions.lean`)**: Under pure fragmentation ($a = \dot{a} = \dot{b} = 0$) with $b = \mathrm{pureFragB}$ ($b_{r,0} = 2^{r^2}$ for $r \ge 2$, $0$ otherwise) and $c^0 = \mathrm{pureFragInit}$ ($c^0_{r,0} = (r 2^r)^{-1}$ for $r \ge 1$, $c^0_{0,1} = 1$), `Papers.arxiv_2609_29891.inXPlus_pureFragInit` verifies $c^0 \in X^+$, $\rho(c^0) > 0$, $\sigma(c^0) > 0$, `HasSublinearCoag 0 0`, and non-negativity of all rates (every standing hypothesis of Theorem 1.2). Theorem `Papers.arxiv_2609_29891.not_exists_isLiteralMildSolution_pureFrag` proves that for any $T > 0$, no function $c$ satisfies `IsLiteralMildSolution 0 0 pureFragB 0 T pureFragInit c`: the mild equation gives $c_{r,0}(\tau) \gtrsim c^0_{r,0} e^{-b_{r,0}\tau}$ on small intervals, so $\int_0^t b_{r+1,0} c_{r,0}(\tau)\,\mathrm{d}\tau$ diverges rapidly as $r \to \infty$ even though the actual fragmentation flux sums $b_{r+1,0} c_{r+1,0}$ remain finite.
- **Repaired formulation (`Papers/arxiv_2609_29891/Defs.lean`, `MildSolutions.lean`, `CauchyProblem.lean`)**: `Papers.arxiv_2609_29891.IsMildSolution` uses the flux-matched transition summand
  $$(a_{r,s} + \dot{a}_{r,s}) c_{r,s}(\tau) + b_{r+1,s} c_{r+1,s}(\tau) + \dot{b}_{r,s+1} c_{r,s+1}(\tau),$$
  under which the weak formulation (`mcBD_weak_form`), mass conservation (`typeIMass_eq_of_isMildSolution`, `typeIIMass_eq_of_isMildSolution`), and global existence (`mcBDCauchy`) hold unconditionally.

### 2. Second Cross-Ratio Condition in Equation `(2.6)` (`LogSobolevInequality.tex:72–74` and `LogSobolevInequality.tex:77`, `arXiv:2609.29891v2`)

- **Printed statement vs. intended mathematics**: Using the macros `\rpn = _{r+1,n-r-1}` and `\kpn = _{k+1,n-k-1}`, the second inequality of Equation `(2.6)` prints
  $$\frac{Q_{r+1,n-r-1} Q_{k,n-k}}{Q_{r,n-r} Q_{k+1,n-k-1}} \le 1 \quad \text{for all } 0 \le k < r < n + 1,$$
  comparing cluster pairs all at total size $n$ (and likewise on line 77 for $\varphi(r/(n+1)) / \varphi(k/(n+1))$). Both the equivalent reformulation in Equation `(2.16)` (`Supercriticality.tex:32–34`) and the proof of Lemma 2.11 (`proofs/eres.tex:20`) instead use the mixed-level cross-ratio comparing levels $n$ and $n + 1$:
  $$\frac{Q_{r+1,n-r} Q_{k,n-k}}{Q_{r,n-r} Q_{k+1,n-k}} \le 1 \quad \text{for all } 0 \le k < r \le n$$
  (corresponding to the macros `\rpnp = _{r+1,n-r}` and `\kpnp = _{k+1,n-k}`).
- **Counterexample (`Papers/arxiv_2609_29891/LogSobolev.lean`)**: Define `literalConcaveCounterexampleQ` by $Q_{r,s} = 1$ for $r + s \le 2$ and $Q_{r,s} = 10^r$ for $r + s \ge 3$. Theorem `Papers.arxiv_2609_29891.not_exists_pos_edge_weights_literalConcave` proves that `literalConcaveCounterexampleQ` satisfies monomer normalization $Q_{1,0} = Q_{0,1} = 1$, `HasRootBounds`, `HasBoundaryCombBounds literalConcaveCounterexampleQ 1000 1000`, and the literal condition `IsLiteralLogConcaveLevel literalConcaveCounterexampleQ n` for every $n \ge 1$, yet Lemma 2.11 (`lemmas/eres.tex`) fails at $n = 2$ with $z = w = 1$: no normalized edge weights $(e_{r,s}, \dot{e}_{r,s})$ on level $3$ satisfy $\dot{e}_{r,s+1}, e_{r+1,s} > 0$ and the level-ratio identity $e_{r+1,s} \bar{c}_{r+1,s}/\bar{c}_{r,s} + \dot{e}_{r,s+1} \bar{c}_{r,s+1}/\bar{c}_{r,s} = m_3$ for all $r + s = 2$.
- **Repaired formulation (`Papers/arxiv_2609_29891/Defs.lean`, `CutoffIndices.lean`, `LogSobolev.lean`)**: `Papers.arxiv_2609_29891.IsLogConcaveLevel` uses the mixed-level cross-ratio $Q_{r+1,n-r} Q_{k,n-k} \le Q_{r,n-r} Q_{k+1,n-k}$ for $0 \le k < r \le n$. Lemma `isLogConcaveLevel_iff_concavityAss` (`CutoffIndices.lean`) proves equivalence with Equation `(2.16)`, and Theorem `existsUnique_edge_weights_of_isLogConcaveLevel` (`LogSobolev.lean`) establishes Lemma 2.11 (`eres`) in full generality.

### 3. Minor Typographical Index and Notation Adjustments

- **Restricted relative entropy (`mInfty.tex:23`)**: Prints $H^\Gamma[c|\bar{c}] \coloneqq \sum_{(r,s)\in\Gamma} c_{r,s}\Psi(c_{r,s}/\bar{c}_{r,s})$ with $c_{r,s}$ outside $\Psi$; `relEntropyOn` (`Defs.lean`) uses $\bar{c}_{r,s}\Psi(c_{r,s}/\bar{c}_{r,s})$ matching Definition 1.6 (`definitions/relativeEntropy.tex:3`) and Lemma 2.15 (`lemmas/relativeEntropySemicontinuity.tex:5`).
- **Higher-order Type II continuity range (Equation `(1.21)`, `Introduction.tex:200–202`)**: Prints $\min_{0 < r \le n}(g_{r+1,n-r-1}/g_{r,n-r})^{n+1} \ge 1$, which would evaluate $g_{n+1,-1}$ at $r = n$; `HasGibbsFreeEnergyDecomp` (`Defs.lean:1015–1016`) uses $0 \le r < n$ as required in `proofs/mainAssumptions.tex:52–59`.
- **Standard coefficient factor (`examples/standardCoeffApplicable.tex:8`)**: Prints $f_{r,s} = \exp((v_1 r + v_2 s)^{2/3} - (v_1(r+1)r + v_2 s)^{2/3})$ with an extra $r$; `standardF_of_gt` (`StandardCoefficients.lean`) uses the intended exponent $(v_1(r+1) + v_2 s)^{2/3}$.
- **Critical composition characterization (`corollaries/regionOfExistencePhi.tex:3`)**: Prints $z\varphi(\xi_{\mathrm{crit}}) = w\varphi(\xi_{\mathrm{crit}})$ instead of $w\psi(\xi_{\mathrm{crit}})$ and writes $z\varphi \ge w\psi$, $z\varphi \le w\psi$ without specifying $(0, 1)$; `xiCrit` and `regionOfExistencePhi` (`GibbsAssumptions.lean`, `StandardCoefficients.lean`) formalize the intended pointwise comparisons on $(0, 1)$ and balance $z\varphi(\xi_{\mathrm{crit}}) = w\psi(\xi_{\mathrm{crit}})$ as in `proofs/regionOfExistencePhi.tex`.
- **One-component reduction (`MainTheorem.tex:80,82`)**: Line 80 prints `Q_r / Q_r+1` (missing braces) for $Q_r / Q_{r+1}$ and line 82 prints $x_m = \sum_{r+s=m} \bar{c}_{r,s}$ instead of $\sum_{r+s=m} c_{r,s}$; `OneComponentDefs.lean` and `OneComponent.lean` formalize $Q_r / Q_{r+1}$ and `binomialProj c m`.
