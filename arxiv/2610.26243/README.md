# Families that Intersect in an Arithmetic Progression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai Terekhov,
*"Families that intersect in an arithmetic progression"* (`arXiv:2610.26243v1`).

## Formalization Notes

None.

All definitions, claims, lemmas, propositions, and theorems in Sections 1–5 of Andrey Kupavskii,
Fedor Noskov, Georgy Sokolov, and Nikolai Terekhov, *"Families that intersect in an arithmetic
progression"* (`arXiv:2610.26243v1`, compiled source
`Families_that_intersect_in_an_arithmetic_progression.tex`), hold
verbatim under the paper's stated assumptions.

## Source & Attribution

- **Title**: Families that intersect in an arithmetic progression
- **Author(s)**: Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, Nikolai Terekhov
- **Copyright**: Copyright © 2026 Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, Nikolai Terekhov (retained by the authors under the source license).
- **Source**: [arXiv:2610.26243v1](https://arxiv.org/abs/2610.26243) (2026-10-19, `math.CO`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind under Section 5 of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_26243/` and `Papers/arxiv_2610_26243.lean`, together with its reusable arithmetic-progression set-family infrastructure) is an AI-generated adaptation translated from the source preprint and licensed under Apache-2.0. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all definitions, theorems, lemmas, propositions, claims, and corollaries of Sections 1–5 of `Families_that_intersect_in_an_arithmetic_progression.tex` (`arXiv:2610.26243v1`), proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s:

- **Section 1 (Introduction & Background)**:
  - Katona's non-uniform $k$-intersection theorem, extremal attainment, and asymptotic limit $1/2$ (`tendsto_uniformCubeMeasure_katonaBound_half`).
  - The open Simonovits–Sós Conjecture represented as the canonical `Prop` predicate [`Finset.SimonovitsSosConjecture`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/ArithmeticProgression.lean) together with its equivalent $[1, n]$, uniform cube measure, and limit density formulations.
  - Theorem 1.3: $\widetilde m_{k, n} \le 1024 \cdot 4^{-k}$ for all $k \ge 4$ and all $n \in \mathbb{N}$ (strictly covering $n \ge 1$), together with $\widetilde m_k \le 1024 \cdot 4^{-k}$ (`APIntersecting.crossAPIntersectingMaxDensity_le`, `APIntersecting.crossAPIntersectingSupDensity_le`).
  - Self-intersection exponential decay corollary: $2^{-k} \le m_k \le 32 \cdot 2^{-k}$ for all $k \ge 3$ (`APIntersecting.apIntersectingLimitDensity_bounds`, `APIntersecting.apIntersectingMaxDensity_le`), with finite-$[1, n]$ versions (`APIntersecting.cross_ap_intersecting_icc_mul_le`, `APIntersecting.density_le_of_isAPIntersectingIcc`).
- **Section 2 (Reduction & Random-Deletion Inequality)**:
  - Up-closure and complementation reduction (`APIntersecting.crossAPIntersecting_reduction`, `APIntersecting.crossAPIntersecting_mul_le_of_reduced`).
  - Theorem 2.1: proved in `APIntersecting.product_measure_bound_reduced` and `APIntersecting.reduced_cross_ap_bound_icc` (strictly generalizing Theorem 2.1 by omitting the unused up-set assumption on $\mathcal A$, alongside joint non-vacuity witnesses satisfying all original hypotheses including `IsUpperSet 𝒜` and `IsLowerSet 𝒞`).
  - Random-deletion inequality: `APIntersecting.random_deletion_inequality`.
- **Section 3 (Adaptive Construction of $Z$)**:
  - Finite coordinate filtration `cubeFiltration`, recursive adaptive deletion probabilities `coordDelProb` ($p_i$), branch probabilities `branchSurvive` ($W_{i-1}^{(0)}, W_{i-1}^{(1)}$), relative gaps `relGap` ($r_i \in [0, 1]$), and Lemma 3.1 (, `APIntersecting.surviveProb_succ`, `APIntersecting.surviveProb_pos`).
  - Explicit probability mass function `adaptivePMF` and probability measure `adaptiveMeasure` on `(X, Z)` pairs with $Z \subseteq X$, uniform marginal on `sampleSet`, and exact bridges to `MeasureTheory.condExp` including 1-bit conditional averaging (`APIntersecting.condExp_prefixSucc_eq`).
- **Section 4 (The Inverse Weight Supermartingale)**:
  - Local algebraic identities: `APIntersecting.driftGap_eq`, `APIntersecting.delProb_div_two_mul_weightStep_le`, `APIntersecting.delProb_sq_div_two_mul_weightStep_le`.
  - Inverse weight process $L_i = \mu_n(\mathcal C) / W_i$ proved to be a `MeasureTheory.Supermartingale` (`APIntersecting.invWeight_supermartingale`), with drift identity, one-step marked cost, one-step energy cost, Corollary 4.3 (, `APIntersecting.tail_energy_condExp_le`), and total energy bound  (`APIntersecting.total_energy_le`).
- **Section 5 (Completion of the Proof)**:
  - Conditional inclusion products $P_S = \mathbb E[I(S \subseteq Z) \mid \mathcal F_n] = \prod_{i \in S} p_i$, master/union bounds, Claim 1 reduction to length-4 progressions (`APIntersecting.claim_k_to_four_term`, `APIntersecting.weighted_k_to_four`), and Lemma 5.1 (, `APIntersecting.sum_four_ap_weighted_le`).

Sections 6 ("Comparison with Gillott's proof") and 7 ("Declaration of generative AI use") contain informal discussion and acknowledgments without mathematical theorems.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`PaperLib/Combinatorics/SetFamily/ArithmeticProgression.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/ArithmeticProgression.lean) | Preliminaries & Conjecture 1.2 | `Finset.arithProgFin`, `Finset.firstFourAP`, `Finset.firstPairAP`, `Finset.lastPairAP`, `Finset.uniformCubeMeasure`, `Set.IsAPIntersecting`, `Set.IsCrossAPIntersecting`, `Finset.SimonovitsSosConjecture` |
| [`Background.lean`](Papers/arxiv_2610_26243/Background.lean) | Section 1 (`t.Katona`, `conj:three`) | `Finset.katona_intersection_even`, `Finset.katona_intersection_odd`, `Finset.tendsto_uniformCubeMeasure_katonaBound_half`, `Finset.simonovitsSosConjecture_iff_icc_threeAP` |
| [`LocalIdentities.lean`](Papers/arxiv_2610_26243/LocalIdentities.lean) | Sections 3–4 (`eq:p-function`, `lem:local`) | `APIntersecting.delProb`, `APIntersecting.weightStep`, `APIntersecting.driftGap`, `APIntersecting.delProb_div_two_mul_weightStep_le`, `APIntersecting.delProb_sq_div_two_mul_weightStep_le` |
| [`RandomDeletion.lean`](Papers/arxiv_2610_26243/RandomDeletion.lean) | Section 2 (`lem:master`) | `APIntersecting.upperClosureFinset`, `APIntersecting.crossAPIntersecting_reduction`, `APIntersecting.crossAPIntersecting_mul_le_of_reduced`, `APIntersecting.random_deletion_inequality` |
| [`AdaptiveModel.lean`](Papers/arxiv_2610_26243/AdaptiveModel.lean) | Section 3 Part I (`lem:W-recursion`) | `APIntersecting.AdaptiveOutcome`, `APIntersecting.cubeFiltration`, `APIntersecting.coordDelProb`, `APIntersecting.surviveProb`, `APIntersecting.relGap`, `APIntersecting.surviveProb_succ`, `APIntersecting.surviveProb_pos` |
| [`AdaptiveProcess.lean`](Papers/arxiv_2610_26243/AdaptiveProcess.lean) | Section 3 Part II (`eq:branch0`, `condExp`) | `APIntersecting.adaptivePMF`, `APIntersecting.adaptiveMeasure`, `APIntersecting.condExp_survivePrefix_eq`, `APIntersecting.condExp_survivePrefix_succ_eq`, `APIntersecting.condExp_prefixSucc_eq`, `APIntersecting.condExp_subset_deletionSet_eq` |
| [`Supermartingale.lean`](Papers/arxiv_2610_26243/Supermartingale.lean) | Section 4 (`prop:supermartingale`, `cor:tail-energy`) | `APIntersecting.invWeight`, `APIntersecting.invWeight_supermartingale`, `APIntersecting.invWeight_one_mark_le`, `APIntersecting.invWeight_one_energy_le`, `APIntersecting.tail_energy_condExp_le`, `APIntersecting.total_energy_le` |
| [`FinalEstimate.lean`](Papers/arxiv_2610_26243/FinalEstimate.lean) | Section 5 (Claim 1, `lem:four`, `thm:reduced`) | `APIntersecting.inclusionProd`, `APIntersecting.master_weighted_bound`, `APIntersecting.weighted_union_bound`, `APIntersecting.claim_k_to_four_term`, `APIntersecting.sum_four_ap_weighted_le`, `APIntersecting.product_measure_bound_reduced` |
| [`MainResults.lean`](Papers/arxiv_2610_26243/MainResults.lean) | Theorems 2.1, 1.3 & Corollary | `APIntersecting.reduced_cross_ap_bound_icc`, `APIntersecting.crossAPIntersectingMaxDensity_le`, `APIntersecting.apIntersectingLimitDensity_bounds`, `APIntersecting.exists_nontrivial_reduced_pair`, `APIntersecting.exists_nontrivial_reduced_pair_fin_six` |
| [`../arxiv-2610.26243.lean`](Papers/arxiv_2610_26243/) | Umbrella export | Re-exports all eight paper modules |
