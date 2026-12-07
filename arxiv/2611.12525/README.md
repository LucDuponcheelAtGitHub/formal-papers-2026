# Probabilistic Counting of Labelled Trees with Prescribed Vertical Edge Profile

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Vanessa Dan and Alexis Metz-Donnadieu, *Probabilistic counting of labelled trees with prescribed vertical edge profile* (`arXiv:2611.12525v1`), in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Proposition 2 (`\ref{MP}`, Part 2), `CombinatoireProfilVertical.tex`, line 595 (`arXiv:2611.12525v1`)**:
   - **Note**: In the second part of Proposition 2, the positivity hypothesis is written with $\mathcal{Y}_m^+$ rather than $\mathcal{Y}_m^-$:
     $$\Pi_0(\mathcal{Y}_m^+ = (p, q, r)) > 0 \implies \mathbb{P}\!\left(\sum_{i=1}^p n_{\mathtt{t}_i} = r\right) > 0,$$
     where $(\mathtt{t}_1, \dots, \mathtt{t}_p)$ are independent negative tree excursions with law $\Pi^-$. As literally printed, this implication does not hold for general asymmetric $(\xi, \eta)$: $\Pi_0(\mathcal{Y}_m^+ = (p, q, r)) > 0$ only guarantees positivity of $f^{\nu_+}_p(r)$, whereas the negative-excursion transition kernel $\mathbf{L}_{p,q,r}^{a,b,c}$ at level $m$ requires $\Pi_0(\mathcal{Y}_m^- = (p, q, r)) > 0$ (which implies $f^{\nu_-}_p(r) > 0$).
   - **Lean counterexample**: Formalized in [`Counterexamples.lean`](Papers/arxiv_2611_12525/Counterexamples.lean) (`cex_MP_part2_literal_counterexample`) using the subcritical Bienaymé–Galton–Watson model $\xi = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_3$ (`cexXi_one_lt_one`, `cexXi_mean_le_one`) and deterministic ternary increments $(1, 1, -1)$ (`cexEta`). At $m = 1$, the tree `cexTree` realizes $\mathcal{Y}_1^+ = (2, 0, 1)$ with strictly positive $\Pi_0$-measure (`cexTree_YPlus`, `cexTree_pos_weight`), while every negative excursion under `(cexXi, cexEta)` has an even number of label-`0` leaves (`cex_parity_obstruction`), so $f^{\nu_-}_2(1) = 0$ (`cex_nuMinusPMF_odd_eq_zero`).
   - **Formalized statement**: Formalized in [`MarkovProperty.lean`](Papers/arxiv_2611_12525/MarkovProperty.lean) (`bgwLaw_YMinus_transition_kernel`), replacing the hypothesis $\Pi_0(\mathcal{Y}_m^+ = (p, q, r)) > 0$ with $\Pi_0(\mathcal{Y}_m^- = (p, q, r)) > 0$ (matching Theorem `\ref{FormKernel}`, Part 2 at line 220 of `CombinatoireProfilVertical.tex`). Non-vacuity of the amended hypothesis on the same model `(cexXi, cexEta)` is verified by `cexValidYMinusTree` in [`Counterexamples.lean`](Papers/arxiv_2611_12525/Counterexamples.lean).

## Source & Attribution

- **Title**: *Probabilistic counting of labelled trees with prescribed vertical edge profile*
- **Author(s)**: Vanessa Dan and Alexis Metz-Donnadieu
- **Copyright**: Copyright © 2026 Vanessa Dan and Alexis Metz-Donnadieu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12525 (`arXiv:2611.12525v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Representations

- **Canonical representations**: Rooted plane trees and well-labelled trees are modeled on `OrderedTree ℤ` (`PaperLib.Combinatorics.RecursiveTree.OrderedTree`); Cayley trees are modeled via `SimpleGraph.IsTree` on `Fin n` with a distinguished root (`RootedCayleyTree`); random tree laws, excursion distributions, and transition kernels are modeled via `PMF` (`Mathlib`).
- **Formalization note**: Proposition 2 (`\ref{MP}`, Part 2, `CombinatoireProfilVertical.tex:595`) states a positivity condition with $\mathcal{Y}_m^+$ where $\mathcal{Y}_m^-$ is required. A compiling counterexample (`cex_MP_part2_literal_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2611_12525/Counterexamples.lean)) and the amended theorem (`bgwLaw_YMinus_transition_kernel` in [`MarkovProperty.lean`](Papers/arxiv_2611_12525/MarkovProperty.lean)) are included; see `## Formalization Notes` for details.

## Module & Source Mapping (`arXiv:2611.12525v1`)

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1, §2.2, §2.4, §3.1 (Core definitions) | [`Defs.lean`](Papers/arxiv_2611_12525/Defs.lean) | `Step`, `IsWellLabelled`, `WellLabelledTree`, `edgeCount`, `treeWeight`, `truncateTree`, `IsPosExcursion`, `IsNegExcursion`, `YPlus`, `YMinus`, `pmfConvPower`, `etaStarPMF`, `countOrderedSum`, `RootedCayleyTree` |
| §2.1.2, §3.1 (BGW law, Kemperman, cyclic lemma) | [`TreeMeasure.lean`](Papers/arxiv_2611_12525/TreeMeasure.lean) | `bgwLaw`, `truncLaw`, `posExcLaw`, `negExcLaw`, `nuPlusPMF`, `nuMinusPMF`, `cyclic_lemma`, `kemperman_formula` |
| §2.4.1, §3.2 (Lemma `\ref{lemmaCounting}`, excursion counts) | [`TreeCounting.lean`](Papers/arxiv_2611_12525/TreeCounting.lean) | `countOrderedSum_zero_d`, `countOrderedSum_univ`, `lemmaCounting`, `posExcursions`, `negExcursions`, `edgeCount_below_eq`, `edgeCount_above_eq` |
| §3.1, §3.3 (Excursion forest & Łukasiewicz bijections) | [`ExcursionForest.lean`](Papers/arxiv_2611_12525/ExcursionForest.lean), [`ExcursionBijection.lean`](Papers/arxiv_2611_12525/ExcursionBijection.lean), [`LevelMFiber.lean`](Papers/arxiv_2611_12525/LevelMFiber.lean), [`LukBijection.lean`](Papers/arxiv_2611_12525/LukBijection.lean) | Excursion-forest decompositions, Łukasiewicz walk bijection, and level-$m$ fiber decompositions |
| §3.3 (Proposition `\ref{MP}`) | [`MarkovProperty.lean`](Papers/arxiv_2611_12525/MarkovProperty.lean) | `bgwLaw_YPlus_markov_chain`, `bgwLaw_YPlus_transition_kernel`, `bgwLaw_YMinus_markov_chain`, `bgwLaw_YMinus_transition_kernel`, `bgwLaw_YPlus_YMinus_cond_indep` |
| §3.3 (Formalization note counterexample & witness) | [`Counterexamples.lean`](Papers/arxiv_2611_12525/Counterexamples.lean) | `cex_MP_part2_literal_counterexample`, `cexValidYMinusTree` |
| §3.4 (Proposition `\ref{lemmaRootTransition}`, `\eqref{LawiniSemi}`) | [`RootTransition.lean`](Papers/arxiv_2611_12525/RootTransition.lean) | `bgwLaw_rootTransition_eq`, `bgwLaw_rootPair_prob` |
| §4.1 (Reduced tree & kernel formulas, Thm `\ref{FormKernel}`, Cor `\ref{c}`, Lem `\ref{UsefulImplic+}`/`-`) | [`PosTreeCode.lean`](Papers/arxiv_2611_12525/PosTreeCode.lean), [`PosTreeCodeBij.lean`](Papers/arxiv_2611_12525/PosTreeCodeBij.lean), [`PosTreeProfile.lean`](Papers/arxiv_2611_12525/PosTreeProfile.lean), [`KernelAndPath.lean`](Papers/arxiv_2611_12525/KernelAndPath.lean) | `kernel_formula_pos`, `kernel_formula_neg`, `bgwLaw_rootLocal_cond_eq`, `useful_implic_pos`, `useful_implic_neg` |
| §4.2, §4.3 (Thm `\ref{th_profat0}` `\eqref{LawinitialCondi}`, Prop `\ref{Path_probabilities}` `\eqref{FormulPaths}`) | [`PathProbabilities.lean`](Papers/arxiv_2611_12525/PathProbabilities.lean) | `bgwLaw_Y1_joint_prob`, `bgwLaw_vertical_profile_prob` |
| §2.4.1, §5 (Setup, Cayley fibers & BGW Models 1–2) | [`EnumerationSetup.lean`](Papers/arxiv_2611_12525/EnumerationSetup.lean), [`CayleyTree.lean`](Papers/arxiv_2611_12525/CayleyTree.lean), [`CayleyFiber.lean`](Papers/arxiv_2611_12525/CayleyFiber.lean), [`EnumerationModels.lean`](Papers/arxiv_2611_12525/EnumerationModels.lean) | `SEmbeddedAaryTrees`, `SEmbeddedPlaneTrees`, `SEmbeddedDAryTrees`, `SEmbeddedCayleyTrees`, `sum_plane_outDegFact_inv_eq_cayley`, `aaryXi`, `poissonOneXi`, `unifStepEta` |
| §5 (Theorem `\ref{theorem_embeded}`, Corollary `\ref{corollaryPlanedAry}`, Fig `\ref{EnumPlane}`) | [`EnumerationAaryCayley.lean`](Papers/arxiv_2611_12525/EnumerationAaryCayley.lean) | `card_sEmbeddedAaryTrees_eq`, `card_sEmbeddedCayleyTrees_eq`, `card_sEmbeddedPlaneTrees_eq`, `card_sEmbeddedDAryTrees_eq`, `isEmpty_sEmbeddedDAryTrees_of_not_dvd`, `figureEnumPlane_card_eq_twelve` |
| §2.4.2, §5 (Canonical classes & BGW Models 3–5) | [`CanonicalModels.lean`](Papers/arxiv_2611_12525/CanonicalModels.lean) | `CanonCompleteTrees`, `CanonIncompleteTrees`, `CanonMotzkinTrees`, `completeXi`/`completeEta`, `incompleteXi`/`incompleteEta`, `motzkinXi`/`motzkinEta` |
| §5 (Theorem `\ref{theorem_Sembedded_models}` `\eqref{EnumComp}`, `\eqref{EnumIncomp}`, `\eqref{EnumMotzkin}`) | [`Enumeration.lean`](Papers/arxiv_2611_12525/Enumeration.lean) | `card_canonCompleteTrees_eq`, `isEmpty_canonCompleteTrees`, `card_canonIncompleteTrees_eq`, `card_canonMotzkinTrees_eq`, `isEmpty_canonMotzkinTrees`, `canonCompleteExample_card_eq_one`, `canonIncompleteExample_card_eq_two`, `canonMotzkinExample_card_eq_two` |
