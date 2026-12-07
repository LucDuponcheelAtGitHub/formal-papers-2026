# Monotone Mixing and Distribution Dynamics (`arXiv:2609.33900`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Monotone Mixing and Distribution Dynamics* by Takashi Kamihigashi, Qingyin Ma, and John Stachurski (`arXiv:2609.33900`).

## Source & Attribution

- **Title**: *Monotone Mixing and Distribution Dynamics*
- **Author(s)**: Takashi Kamihigashi, Qingyin Ma, John Stachurski
- **Copyright**: Copyright © 2026 Takashi Kamihigashi, Qingyin Ma, John Stachurski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33900 (`arXiv:2609.33900v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, and theorem in `miff.tex` (`arXiv:2609.33900`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems:

- **Abstract monotone mixing theory (Sections 2–4 & 6)**: Formalized in full generality on compact metrizable order-closed posets with least and greatest elements (`⊥`, `⊤`), including strong duality and primal attainment for ordered affinity (`ProbabilityTheory.orderedAffinity_eq_one_sub_sSup`, `ProbabilityTheory.isPartiallyDominatedAt_orderedAffinity`), metric equivalence and sequential Cauchy completeness of total ordered variation (`ProbabilityTheory.totalOrderedVariation`), the straddle-point lemma (`lemma_straddle`), the necessity and sufficiency of the weak monotone mixing condition (WMMC) for global stability with explicit geometric convergence rate $4(1 - \epsilon)^{\lfloor t / n \rfloor}$ (`theorem_main`), the univariate straddle-point equivalence (`prop_real`), and the univariate MMC characterization (`theorem_mmc`).
- **Small open economy application (Section 5)**: Formalized for neoclassical $C^2$ production and utility functions with Inada conditions (`SmallOpenEconomy`), proving strict antitonicity of the factor-price curve $W(r)$ (`hasDerivAt_wageCurve`, `strictAntiOn_wageCurve`), Banach contraction and concavity of the Bellman value function (`contractingWith_bellmanOp`, `valueFn_concaveOn`), Topkis monotonicity and continuity of the savings policy (`savingsPolicy_monotone`, `continuous_savingsPolicy`), uniformly positive consumption (`exists_minConsumption_pos`), the interior Benveniste–Scheinkman Euler equation (`euler_eq_of_interior`), unconditional failure of the MMC (`not_satisfiesMMC_policyKernel`), product factorization of iterated kernels (`pow_policyKernel_map_eq_prod`), and—explicitly parameterized by the paper's interior asset-cap hypothesis `hcap : ∀ x, savingsPolicy E x < E.kMax`—positive-probability hitting of the zero-asset borrowing constraint (`lemma_binding`), WMMC (`satisfiesWMMC_policyKernel`), and global stability (`isGloballyStable_policyKernel`), instantiated on a concrete non-degenerate Cobb–Douglas witness (`cobbDouglasEconomy`, `cobbDouglasEconomy_interior_cap`).

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2609_33900`) |
|:--- |:--- |:--- |
| Section 2 (Setup), Section 3 (Partial Dominance, Ordered Affinity), Section 4 (MMC) | [`Papers/arxiv-2609.33900/Defs.lean`](Papers/arxiv_2609_33900/Defs.lean) | `IsStationary`, `IsGloballyStable`, `SatisfiesWMMCAt`, `SatisfiesWMMC`, `satisfiesWMMC_iff_exists_orderedAffinity_pos`, `IsStraddlePoint`, `SatisfiesMMC` |
| Section 3 (Figure 1, Theorem 1, convergence rate), Section 4 (Lemma 2, Theorem 3), Section 6 (Proposition 5) | [`Papers/arxiv-2609.33900/MainResults.lean`](Papers/arxiv_2609_33900/MainResults.lean) | `figure_pd_partialDominance`, `lemma_straddle`, `mmc_implies_wmmc`, `theorem_main_rate`, `theorem_main_iff`, `theorem_main`, `prop_real`, `theorem_mmc`, `isGloballyStable_resetKernel` |
| Section 5.1–5.2 (Small Open Economy, State Space, Bellman Equation) | [`Papers/arxiv-2609.33900/SmallOpenEconomy.lean`](Papers/arxiv_2609_33900/SmallOpenEconomy.lean) | `SmallOpenEconomy`, `capitalIntensity`, `wageCurve`, `hasDerivAt_wageCurve`, `priceCurve_antichain`, `StateSpace`, `bellmanOp`, `contractingWith_bellmanOp`, `valueFn`, `valueFn_concaveOn`, `savingsPolicy`, `savingsPolicy_monotone`, `consumptionPolicy_pos`, `euler_eq_of_interior` |
| Section 5.3 (Small Open Economy Dynamics, Lemma 4, Product Factorization) | [`Papers/arxiv-2609.33900/SmallOpenEconomyStability.lean`](Papers/arxiv_2609_33900/SmallOpenEconomyStability.lean) | `policyKernel`, `isStochasticallyMonotoneKernel_policyKernel`, `not_satisfiesMMC_policyKernel`, `pow_policyKernel_map_eq_prod`, `lemma_binding`, `satisfiesWMMC_policyKernel`, `isGloballyStable_policyKernel`, `cobbDouglasEconomy`, `cobbDouglasEconomy_interior_cap` |
| Umbrella export | [`Papers/arxiv-2609.33900.lean`](Papers/arxiv_2609_33900/) | Re-exports all paper modules under `Papers.arxiv_2609_33900` |
