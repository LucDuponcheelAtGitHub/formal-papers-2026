module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

import «Papers».arxiv_2601_21594.Defs
import «Papers».arxiv_2601_21594.ReverseLp
import «Papers».arxiv_2601_21594.ElementaryInequalities
import «Papers».arxiv_2601_21594.SequenceBounds
import «Papers».arxiv_2601_21594.TwoFunctionBounds
import «Papers».arxiv_2601_21594.MainTwoFunctionTheorem
import «Papers».arxiv_2601_21594.TwoFunctionApplications
import «Papers».arxiv_2601_21594.EqualityAndComparison

/-!
# Formalization of Aghajani–Kinnunen (`arXiv:2601.21594v1`)

Complete Lean 4 formalization of Asadollah Aghajani and Juha Kinnunen, *"New inequalities related
to sums of $L^p$ functions in connection with Carbery's problems"*, `arXiv:2601.21594v1`
(2026-01-29), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` `MeasureTheory.lpNorm` and `MeasureTheory.MemLp` carriers.

## Module Structure

- `Papers.arxiv_2601_21594.Defs`: `conjExpReal`, `upperJRatio`, `lowerJRatio`, `upperJ`,
  `lowerJ`, `mooneyGamma`, and `mooneyBound`, together with congruence, nonnegativity, disjoint-
  support, and difference identities.
- `Papers.arxiv_2601_21594.ReverseLp`: reverse Hölder (`0 < p < 1`), reverse Minkowski
  (`0 < p < 1`), reverse Clarkson (`1 ≤ p ≤ 2`), unit-sphere Hanner inequalities (`1 ≤ p ≤ 2`
  and `2 ≤ p`), and `L^p` power/Hölder bridges.
- `Papers.arxiv_2601_21594.ElementaryInequalities`: Lemma 3.1 sharp constants `cpConst` and
  `cpPrimeConst`, two-variable and `n`-term scalar inequalities, Ivanisvili–Mooney scalar
  inequalities, Example 2.5 scalar strict comparison, and calculus bounds for `(1 + t)^p - t^p`.
- `Papers.arxiv_2601_21594.SequenceBounds`: Theorem 1.2 finite-sum and infinite-series `L^p`
  bounds for `2 ≤ p` and `1 ≤ p ≤ 2`.
- `Papers.arxiv_2601_21594.TwoFunctionBounds`: Lemma 2.1 norm product/difference bounds,
  Remark 2.2 reverse Minkowski inequalities, and parametric integral differentiability.
- `Papers.arxiv_2601_21594.MainTwoFunctionTheorem`: Theorem 1.1 two-function `L^p` sum bounds
  for `2 ≤ p` and `1 < p ≤ 2` together with proportionality and disjoint-support equality
  sufficiency.
- `Papers.arxiv_2601_21594.TwoFunctionApplications`: Remark 2.3 upper/lower simplifications,
  unit-sphere bounds, Hanner-combined difference bounds, and Remark 2.4 quantitative ratio
  comparison and Lipschitz error bound.
- `Papers.arxiv_2601_21594.EqualityAndComparison`: Remark 2.4 full equality characterization
  (`upperJ p μ f g = lowerJ p μ f g` iff disjoint or proportional on `{g ≠ 0}`) and Example 2.5
  strict improvement over the Ivanisvili–Mooney upper and lower bounds.
-/

namespace Papers.arxiv_2601_21594

end Papers.arxiv_2601_21594
