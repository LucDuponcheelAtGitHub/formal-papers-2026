# A generalization of the Erdős-Sierpiński conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amirali Fatehizadeh, *"A generalization of the Erdős-Sierpiński conjecture"* (`arXiv:2605.21524v1`), covering all definitions, intermediate lemmas, quantitative asymptotic bounds, conditional infinitude results, conjectures, and structural divisor properties across Sections 1–5.

## Source & Attribution

- **Title**: *A generalization of the Erdős-Sierpiński conjecture*
- **Author(s)**: Amirali Fatehizadeh
- **Copyright**: Copyright © 2026 Amirali Fatehizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21524 (`arXiv:2605.21524v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All modules compile without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Analytic & Quantitative Results (`Main Theorem` / `Theorem 3.1` and zero natural density)**: Proved unconditionally under standard Lean axioms for every integer $k \ge 2$.
- **Conditional Infinitude (`Theorem 4.1`)**: Proved under standard Lean axioms as an explicit implication `(hH : Polynomial.SchinzelHypothesisH) → (erdosSierpinskiGenSet 2).Infinite`, where `Polynomial.SchinzelHypothesisH` states Schinzel's Hypothesis H as an explicit `Prop` hypothesis.
- **Generalized Conjecture (`Conjecture 4.2`)**: Formulated as the explicit predicate `GeneralizedErdosSierpinskiConjecture : Prop`, with a proved specialization to `Nat.ErdosSierpinskiConjecture` at $k = 1$.

## Module & Theorem Map

| Paper Location | Lean Module (`Papers.arxiv_2605_21524.*`) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`A_k`, `A_k(x)`, `g(n)`, `\ell(p^a)`, Taylor, Chebyshev, Mertens) | [`Preliminaries.lean`](Papers/arxiv_2605_21524/Preliminaries.lean) | `erdosSierpinskiGenSet`, `erdosSierpinskiGenCount`, `hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div`, `logAbundancy`, `primePowLogAbundancy`, `isAdditive_logAbundancyFn`, `half_mul_le_log_one_add`, `log_one_add_le`, `exists_theta_lt_102`, `exists_log_log_le_sum_prime_Icc_five_two_div` |
| Sec. 3 (`h_{y,r}`, `D_{y,r}`, `E_0`, `E_1`, `E_2`, `S`, Eq. (1)) | [`TruncatedDifference.lean`](Papers/arxiv_2605_21524/TruncatedDifference.lean) | `truncLogAbundancy`, `tailLogAbundancy`, `truncDiff`, `errorSetE0`, `errorSetE1`, `errorSetE2`, `mainSetS`, `erdosSierpinskiGenCount_le_card_errorSets`, `card_errorSetE0_le`, `card_errorSetE1_le`, `card_errorSetE2_le` |
| Sec. 3 (`M_{y,r}`, CRT model, Eq. (2), Lemma 3.2, `\mathcal{P}^*`, Eq. (3)) | [`PeriodicModel.lean`](Papers/arxiv_2605_21524/PeriodicModel.lean) | `periodModulus`, `truncDiff_add_periodModulus`, `uniformZModMeasure`, `localPrimeJump`, `periodicModelSum`, `iIndepFun_localPrimeJump`, `card_mainSetS_le_mul_prob_add_exp`, `levyConcInterval_localPrimeJump_of_five_le`, `effectivePrimes`, `prob_abs_periodicModelSum_sub_log_le` |
| Sec. 1 & 3 (`Main Theorem` / `Theorem 3.1`, $\bar{d}(A_k) = d(A_k) = 0$) | [`MainTheorem.lean`](Papers/arxiv_2605_21524/MainTheorem.lean) | `paramR`, `paramY`, `paramEps`, `eventually_effectivePrimes_eq`, `exists_erdosSierpinskiGenCount_le_div_sqrt_log_log_log`, `isBigO_erdosSierpinskiGenCount`, `tendsto_erdosSierpinskiGenCount_div_zero`, `hasAsymptoticDensity_erdosSierpinskiGenSet_zero`, `upperAsymptoticDensity_erdosSierpinskiGenSet_eq_zero` |
| Sec. 1, 4 & 5 (explicit solutions, `Theorem 4.1`, `Conjecture 4.2`, divisor structure) | [`Solutions.lean`](Papers/arxiv_2605_21524/Solutions.lean) | `solutionsTwoSample`, `solutionsThreeSample`, `mem_erdosSierpinskiGenSet_two_of_mem_sample`, `mem_erdosSierpinskiGenSet_three_of_mem_sample`, `schinzelSolutionFamily`, `isSchinzelFamily_schinzelSolutionFamily`, `infinite_erdosSierpinskiGenSet_two_of_schinzel`, `GeneralizedErdosSierpinskiConjecture`, `mem_erdosSierpinskiGenSet_iff_isKPerfect_succ_of_prime`, `prime_mem_erdosSierpinskiGenSet_two_iff`, `abundant_succ_of_three_le` |

## Shared Mathematical Foundations

Reusable paper-independent definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `PaperLib.NumberTheory.Bunyakovsky.Schinzel`: `Polynomial.IsSchinzelFamily`, `Polynomial.HasInfinitelyManySimultaneousPrimes`, `Polynomial.SchinzelHypothesisH`.
- `PaperLib.NumberTheory.ArithmeticFunction.DivisorLayers`: `Nat.IsKPerfect`, `Nat.IsKLayered`, `Nat.ErdosSierpinskiConjecture`, `Nat.IsPractical.isKLayered_mul`.
- `PaperLib.NumberTheory.PracticalNumbers.Basic`: `Nat.IsPractical`.
- `PaperLib.Probability.AntiConcentration.KolmogorovRogozin`: `ProbabilityTheory.levyConcInterval`, `ProbabilityTheory.kolmogorovRogozinConst`, `ProbabilityTheory.iIndepFun.levyConcInterval_sum_le_one_sub_rpow_neg_half`.
- `PaperLib.NumberTheory.Mersenne.EuclidEuler`, `PaperLib.NumberTheory.EulerProduct.MeisselMertens`, `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT`, `PaperLib.Probability.Exchangeability.AsymptoticDensity`, and `PaperLib.Dynamics.AverageShadowing.BesicovitchMetric`.
