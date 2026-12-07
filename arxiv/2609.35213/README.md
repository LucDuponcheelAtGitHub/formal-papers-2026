# Formalization of `arXiv:2609.35213`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Itai Benjamini, *"Very sharp distance and range transitions for random walk bridges on Ramanujan graphs"* (`arXiv:2609.35213`).

## Source & Attribution

- **Title**: *Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
- **Author(s)**: Itai Benjamini
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.35213 (`arXiv:2609.35213v1`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 4 theorems (`thm:height`, `thm:main`, `thm:critical`, `thm:supercritical`) and all 7 lemmas (`lem:tree`, `lem:approx`, `lem:treeheight`, `lem:lifting`, `lem:middle`, `lem:rangeapprox`, `lem:looperasure`) from `R-bridges.tex` (1,036 compiled lines) are proved completely in Lean 4 with zero `sorry`s, zero formalization notes, and **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All formalization declarations live inside `namespace Papers.arxiv_2609_35213`.

## Module Map

- [`Papers/arxiv_2609_35213.lean`](Papers/arxiv_2609_35213/): Root umbrella re-exporting all 18 submodules.
- [`Defs.lean`](Papers/arxiv_2609_35213/Defs.lean): Section 2 setup, constants ($\rho, \gamma, \alpha, \beta, b_D, a_N, s_N, m_N^*, \sigma_N$), `IsRamanujan`, spectral trace identity, `WalkOfLength`, `returnProb`, `firstReturnProb`, bridge probability space (`bridgeMeasure`, `bridgeExpect`, `bridgeProb`), observables (`bridgeVisitedCard`, `bridgeNormalizedRange`, `bridgeMaxDist`), `rangeLaw`, `mixtureMeasure`, `IsThetaProb`, `TendstoInBridgeProb`, and $K_4$ witness `isRamanujan_top_fin_four`.
- [`TreeReturns.lean`](Papers/arxiv_2609_35213/TreeReturns.lean): Exact walk, return, first-return, and parent-hitting enumeration on `SimpleGraph.regularTreeGraph D` (`TreeWalk`, `treeReturnProb`, `treeFirstReturnProb`, `treeHitParentProb`), and normalized Catalan coefficients `treeCatalanCoeff`.
- [`TreeBridgeDyck.lean`](Papers/arxiv_2609_35213/TreeBridgeDyck.lean): `TreeBridgeWalk`, radial projection to `DyckWord`, exact fiber counts $D^k (D - 1)^{n - k}$, and Radon–Nikodym identity (`eq:dyckdensity`).
- [`TreeBridgeExcursions.lean`](Papers/arxiv_2609_35213/TreeBridgeExcursions.lean): Exact excursion ballot counting (`mul_card_dyckWord_excursionCount`), uniform $3/2$-moment bound, and Hölder comparison `treeBridgeProb_le_dyckProb_holder` (`eq:dyckholder`).
- [`TreeRenewal.lean`](Papers/arxiv_2609_35213/TreeRenewal.lean): Catalan first-return enumeration (`treeFirstReturnProb_two_mul`), child-to-parent shift, and renewal identity (`treeReturnProb_renewal`).
- [`TreeGeneratingFunctions.lean`](Papers/arxiv_2609_35213/TreeGeneratingFunctions.lean): Generating functions `treeFirstReturnGF`, `treeReturnGF` (`eq:treegf`), escape constants (`eq:escapes`), truncated escapes `truncatedAlpha`/`truncatedBeta`, and geometric-Catalan tail identity.
- [`TreeReturnAsymptotics.lean`](Papers/arxiv_2609_35213/TreeReturnAsymptotics.lean): Wallis squeeze, even tree return / first-return asymptotics (`eq:treeasymptotic`), uniform global two-sided bounds (`eq:treebounds`), and consolidated `lemma_tree` (`lem:tree`).
- [`TreeBridgeUpperTail.lean`](Papers/arxiv_2609_35213/TreeBridgeUpperTail.lean): Ballot cycle-lemma rotation, reflection principle, uniform Dyck upper tail (`eq:uniformdyckupper`), and tree-bridge sub-Gaussian upper tail (`eq:treeheightupper`).
- [`TreeBridgeTails.lean`](Papers/arxiv_2609_35213/TreeBridgeTails.lean): Path-graph sine spectral expansion, uniform Dyck and tree-bridge lower tails (`eq:uniformdycklower`, `eq:treeheightlower`), measure equivalence with `uniformWalkMeasure`, $\Theta_{\mathbb{P}}(\sqrt{n})$ tightness, and consolidated `lemma_treeheight` (`lem:treeheight`).
- [`CoveringAndSpectral.lean`](Papers/arxiv_2609_35213/CoveringAndSpectral.lean): Rooted universal covering tree (`universalTreeCover`), path lifting, low-girth exactness, `lem:lifting` (`eq:closedliftweight`, `eq:liftgeometry`), ball volume lower bound, and direct Ramanujan spectral return bounds.
- [`SpectralApprox.lean`](Papers/arxiv_2609_35213/SpectralApprox.lean): Polynomial moment matching (`eq:momentmatch`), weighted Schur contraction $\|P_{\mathbb{T}}\| \le \rho$, Chebyshev approximation (`eq:cheberror`, `eq:chebtrace`), and `lemma_approx` (`lem:approx`, `eq:uniformerror`).
- [`IntermediateReturns.lean`](Papers/arxiv_2609_35213/IntermediateReturns.lean): `returnProb_two_term_uniform` and `theorem_main_part1` (`eq:twoterm`), `treeScale` bounds (`eq:globalupper`, `eq:denominator`), `lemma_middle` (`lem:middle`, `eq:middleraw`, `eq:middleconditional`), cyclic shift invariance on `RootedClosedWalk`, and `bridgeProb_getVert_eq_pair` (`eq:pair`).
- [`HeightTransition.lean`](Papers/arxiv_2609_35213/HeightTransition.lean): `criticalWeight`, `tendsto_treeReturnProb_div_stationaryWeight_ratio` (`eq:heightcenterratio`), closed-lift probability (`eq:heightmixweight`) and height coupling (`eq:heightcoupling`), all three regimes of `theorem_height` (`thm:height`, `eq:heightweight`), and `theorem_height_ratio_corollary`.
- [`LoopDeletion.lean`](Papers/arxiv_2609_35213/LoopDeletion.lean): Local non-return indicators `localNoReturnInd`, approximating range `approxRange`, `lemma_rangeapprox` (`lem:rangeapprox`, `eq:rangeapprox`), cyclic window disjointness, and exact loop-deletion identity `lemma_looperasure` (`lem:looperasure`, `eq:looperasure`).
- [`RangeLaw.lean`](Papers/arxiv_2609_35213/RangeLaw.lean): Return ratio asymptotic (`eq:ratios`), `tendsto_bridgeExpect_approxRange_pow` (`eq:Ymoments`), `theorem_main_part2_moments` (`eq:moments`), `theorem_main_part2_mixture` (`eq:mixture`), and consolidated `theorem_main` (`thm:main`).
- [`FirstReturnCritical.lean`](Papers/arxiv_2609_35213/FirstReturnCritical.lean): End-avoiding probabilities `avoidingEndsProb` and `treeAvoidingEndsProb` (`eq:endavoid`), `lemma_endcompare` (`eq:endcompare`), `lemma_firsterror` (`eq:firsterror`), `tendsto_treeReturnProb_div_stationaryWeight_critical_ratio` (`eq:criticalratio`), and `firstReturnProb_critical_uniform` (`eq:firstcritical`).
- [`CriticalWindow.lean`](Papers/arxiv_2609_35213/CriticalWindow.lean): `bridgeVariance`, critical-window mixture `theorem_critical_mixture` (`eq:criticalmixture`), `theorem_critical_mean`, `theorem_critical_variance` (`criticalVariance_limit_pos`), $o(\log N)$ boundary concentration in probability (`theorem_critical_tendstoInBridgeProb_alpha`, `theorem_critical_tendstoInBridgeProb_beta`), fixed-step odds scaling (`tendsto_odds_add_even_eq_rho_pow`), consolidated `theorem_critical` (`thm:critical`), and `critical_window_nonvacuity`.
- [`Supercritical.lean`](Papers/arxiv_2609_35213/Supercritical.lean): Diverging-girth cardinality growth, `supercritical_return_ratios` (`eq:superratios`), `supercritical_middle_sum_le` (`eq:supermiddle`), `theorem_supercritical` (`thm:supercritical`), and joint non-vacuity checks `nonvacuity_checks`.

## Theorem and Lemma Correspondence

| Source Item | Source Label | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Constants | `eq:constants` | `alpha`, `beta`, `treeReturnConst`, `rho`, `gamma` | `Defs.lean` |
| Critical center | `eq:center` | `criticalCenter`, `exp_neg_gamma_mul_sub_criticalCenter` | `Defs.lean` |
| Theorem (Height transition) | `thm:height`, `eq:heightweight` | `theorem_height_subcritical`, `theorem_height_supercritical`, `theorem_height_window`, `theorem_height`, `theorem_height_ratio_corollary` | `HeightTransition.lean` |
| Theorem (Main two-term & range law) | `thm:main`, `eq:twoterm`, `eq:moments`, `eq:mixture` | `theorem_main_part1`, `theorem_main_part2_moments`, `theorem_main_part2_mixture`, `theorem_main` | `IntermediateReturns.lean`, `RangeLaw.lean` |
| Theorem (Critical window) | `thm:critical`, `eq:firstcritical`, `eq:criticalmixture` | `firstReturnProb_critical_uniform`, `theorem_critical_mixture`, `theorem_critical_mean`, `theorem_critical_variance`, `criticalVariance_limit_pos`, `theorem_critical_tendstoInBridgeProb_alpha`, `theorem_critical_tendstoInBridgeProb_beta`, `theorem_critical` | `FirstReturnCritical.lean`, `CriticalWindow.lean` |
| Theorem (Supercritical concentration) | `thm:supercritical` | `theorem_supercritical` | `Supercritical.lean` |
| Lemma (Tree returns & bounds) | `lem:tree`, `eq:treegf`, `eq:escapes`, `eq:treeasymptotic`, `eq:treebounds` | `treeFirstReturnGF_eq`, `treeReturnGF_eq`, `one_sub_treeFirstReturnGF_inv_rho`, `one_sub_treeFirstReturnGF_one`, `treeReturnProb_even_asymptotic`, `treeFirstReturnProb_even_asymptotic`, `exists_treeReturnProb_even_bounds`, `lemma_tree` | `TreeGeneratingFunctions.lean`, `TreeReturnAsymptotics.lean` |
| Lemma (Chebyshev approximation) | `lem:approx`, `eq:uniformerror`, `eq:momentmatch` | `sum_eval_normAdjEigenvalue_div_eq_treePolyEval`, `abs_returnProb_sub_trivialSpectralTerm_sub_treeReturnProb_le`, `lemma_approx` | `SpectralApprox.lean` |
| Lemma (Tree bridge height tails) | `lem:treeheight`, `eq:treeheightupper`, `eq:treeheightlower` | `treeBridgeProb_preimage_eq_dyckRatio`, `treeBridgeProb_le_dyckProb_holder`, `dyckProb_maxHeight_ge_le`, `treeBridgeHeight_upper`, `dyckProb_maxHeight_le_bound`, `treeBridgeHeight_lower`, `treeBridgeMaxDist_isThetaProb`, `lemma_treeheight` | `TreeBridgeDyck.lean`, `TreeBridgeExcursions.lean`, `TreeBridgeUpperTail.lean`, `TreeBridgeTails.lean` |
| Lemma (Universal cover lifting) | `lem:lifting`, `eq:closedliftweight`, `eq:liftgeometry` | `bridgeProb_closedLiftEvent`, `bridgeProb_closedLiftEvent_inter`, `bridgeMaxDist_bounds_of_notMem_closedLiftEvent`, `bridgeMaxDist_eq_liftedMaxDist_of_le` | `CoveringAndSpectral.lean` |
| Lemma (Intermediate returns) | `lem:middle`, `eq:middleraw`, `eq:middleconditional`, `eq:pair` | `lemma_middle`, `bridgeProb_getVert_mod_eq_pair`, `bridgeProb_getVert_eq_pair` | `IntermediateReturns.lean` |
| Lemma (Range approximation) | `lem:rangeapprox`, `eq:rangeapprox` | `bridgeExpect_abs_approxRange_sub_bridgeNormalizedRange_le`, `lemma_rangeapprox` | `LoopDeletion.lean` |
| Lemma (Loop deletion) | `lem:looperasure`, `eq:looperasure` | `lemma_looperasure` | `LoopDeletion.lean` |
| Non-vacuity checks | `Setup` / `thm:main` / `thm:critical` | `isRamanujan_top_fin_four`, `nonvacuity_checks`, `critical_window_nonvacuity` | `Defs.lean`, `Supercritical.lean`, `CriticalWindow.lean` |
