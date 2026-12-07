# Pick-up Sticks and the General Fibonacci Numbers (`arXiv:2604.18073`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tian Caolin's *"Pick-up Sticks and the General Fibonacci Numbers"* (`arXiv:2604.18073`).

## Source & Attribution

- **Title**: *Pick-up Sticks and the General Fibonacci Numbers*
- **Author(s)**: Tian Caolin (listed as Tian Cao Lin on the source preprint title page)
- **Copyright**: Copyright © 2026 Tian Caolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18073 (`arXiv:2604.18073v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Geometric & Probabilistic Carriers**: Uses planar Euclidean polygonal realizability predicates (`Polygon.CanFormPolygon` and `Polygon.CanFormStrictPolygon` in `EuclideanSpace ℝ (Fin 2)` from `PaperLib.Geometry.PolygonalLinkage.StickSelection`) and standard uniform/Dirichlet/exponential product measures (`TauCeti.Probability.uniformMeasure 0 1`, `MeasureTheory.pdf.IsUniform _ (Set.Icc 0 1)`, `ProbabilityTheory.iIndepFun`).
- **Generality & Routine Index Bounds**: Covers every formalizable definition, lemma, theorem, specialization, and example in `main.tex` (Definition 1, Eq. (1) defining the companion transition matrix $A_k$, Lemma 2, Theorem 1, the $k = 4$ pentagon example, and the $k = 2$ and $n = k + 1$ specializations from the abstract and introduction). The main probability identity is proved for all `2 ≤ k` and `k - 2 ≤ n` (making the paper's tacit index lower bound explicit and using `n + 2 - k` to represent the integer `n - k + 2` cleanly over `ℕ`), with direct `3 ≤ k ≤ n` corollaries matching `n - k + 2` literally.

## Source-to-Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Definition 1 ($k$-step Fibonacci-type recurrence) | [`FibonacciMatrix.lean`](Papers/arxiv_2604_18073/FibonacciMatrix.lean) | `kStepFib`, `kStepFib_of_nonpos`, `kStepFib_one`, `kStepFib_rec`, `kStepFib_two_eq_fib` |
| Eq. (1) (companion transition matrix $A_k$) | [`FibonacciMatrix.lean`](Papers/arxiv_2604_18073/FibonacciMatrix.lean) | `matA`, `matA_apply`, `matA_mulVec_apply` |
| Lemma 2 (entry formulas for $R^l = A_k^{l-1} R^1$) | [`FibonacciMatrix.lean`](Papers/arxiv_2604_18073/FibonacciMatrix.lean) | `vecR`, `vecRExt`, `vecR_apply_last`, `vecR_apply_pred`, `vecR_apply_lt`, `one_le_vecR`, `one_le_thm1DenomFactor` |
| Eq. (2) and Eq. (3) (uniform spacings & exponential integral reduction) | [`OrderStatRepresentation.lean`](Papers/arxiv_2604_18073/OrderStatRepresentation.lean) | `lowerBound`, `lowerBound_eq_sum_min`, `forall_sum_Iic_div_le_iff_forall_lowerBound_le`, `prob_not_canFormPolygon_eq_lintegral`, `prob_not_canFormStrictPolygon_eq_lintegral`, `prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon` |
| Iterated Tonelli integration ($I_l^{(k)}$) | [`IteratedIntegral.lean`](Papers/arxiv_2604_18073/IteratedIntegral.lean) | `tailIdx`, `regionSet`, `weightedExpIntegral`, `weightedExpIntegral_base`, `weightedExpIntegral_succ`, `lintegral_regionSet_eq_prod_vecR`, `lintegral_regionSet_eq_prod_kStepFib` |
| Theorem 1 (main polygon-avoidance formula), abstract $k \ge 2$, $k = 2$, and $n = k + 1$ specializations | [`MainTheorem.lean`](Papers/arxiv_2604_18073/MainTheorem.lean) | `prob_not_canFormPolygon_eq`, `probReal_not_canFormPolygon_eq`, `probReal_not_canFormStrictPolygon_eq`, `probReal_not_canFormPolygon_ge_of_isUniform`, `probReal_not_canFormPolygon_two`, `probReal_not_canFormPolygon_succ`, `probReal_not_canFormPolygon_self` |
| Example ($k = 4$ pentagon, Tetranacci values) & concrete $[0, 1]^n$ witness | [`MainTheorem.lean`](Papers/arxiv_2604_18073/MainTheorem.lean) | `matA_four_eq`, `tetranacci_rec`, `tetranacci_values`, `probReal_not_canFormPolygon_four`, `probReal_not_canFormPolygon_four_five`, `probReal_not_canFormPolygon_four_six`, `pi_uniformMeasure_not_canFormPolygon_eq`, `pi_uniformMeasure_pentagon_six` |
| Umbrella export | [`../arxiv_2604_18073.lean`](Papers/arxiv_2604_18073/) | Re-exports all four modules under `Papers.arxiv_2604_18073` |
