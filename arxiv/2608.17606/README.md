# Delannoy--Steinhaus Triangles over $\mathbb{Z}/2\mathbb{Z}$ (`arXiv:2608.17606`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hacène Belbachir and Randa Ouchene, *Delannoy--Steinhaus triangles over $\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced triangles, and extremal values* (`arXiv:2608.17606v1`, submitted `2026-08-18`, updated `2026-08-19`).

## Source & Attribution

- **Title**: Delannoy--Steinhaus triangles over $\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced triangles, and extremal values
- **Authors**: Hacène Belbachir, Randa Ouchene (USTHB, Faculty of Mathematics, RECITS Laboratory, Algiers, Algeria)
- **Source**: [`arXiv:2608.17606v1`](https://arxiv.org/abs/2608.17606) (`arXiv math.CO`, submitted `2026-08-18`, updated `2026-08-19`; compiled source `main.tex`)
- **Public-Domain Dedication**: The source work is dedicated to the public domain by the authors under CC0 1.0 (no copyright asserted).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without representations or warranties of any kind (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_17606.lean`, `Papers/arxiv_2608_17606/*.lean`, and `README.md`) is an AI-generated formalization adapted from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Hacène Belbachir, Randa Ouchene, or their affiliated institutions is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Coverage**: Every formalizable definition, lemma, proposition, theorem, corollary, and worked example in Sections 2–5 of `main.tex` is formalized. Section 1 (Introduction) and Section 6 (Conclusion) consist of historical context, literature review, and open research directions.
- **Generality**:
  - `Defs.lean` defines `entry` and `triangle` over an arbitrary `[AddCommMonoid M]` and specializes the Delannoy expansion to `ZMod m` for arbitrary `m : ℕ` (including all $m \ge 2$).
  - Several binary prefix-parity and spectrum formulas (`weightSpectrum_eq`, `card_filter_weight_eq`, `exists_balanced_triangle_iff_isSquare`, `card_filter_isBalanced_eq`, `isGreatest_weightSpectrum`, `averageWeight_eq`) hold naturally for all `n : ℕ` (including $n \ge 1$), while $n \ge 3$ is retained for the two smallest distinct nonzero weights (Theorem 4.4) and $n \ge 1$ / $n \ge 2$ for the minimum-weight generator classification and distinctness (Corollary 4.5).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2608_17606` | Re-exports `Defs`, `PrefixParity`, `WeightSpectrum`, `ExtremalWeights`, `AverageWeight` |
| Section 2 (Equation (1), Lemma 2.1, Example 2.2, Proposition 2.3) | Lines 312–425 | [Defs.lean](Papers/arxiv_2608_17606/Defs.lean) | `delannoyTri`, `delannoyTri_eq_sum`, `odd_delannoyTri`, `TriangleIndex`, `entry`, `triangle`, `entry_eq_sum_delannoyTri`, `triangleWeight`, `weight`, `IsBalanced`, `exampleSeq`, `weight_exampleSeq` |
| Section 3 (Equation (3), prefix-parity bijection, Proposition 3.2, Equation (4)) | Lines 427–502 | [PrefixParity.lean](Papers/arxiv_2608_17606/PrefixParity.lean) | `entry_zmod_two_eq_sum`, `prefixParity`, `prefixParityEquiv`, `zeroCount`, `oneCount`, `discordantPairs`, `weight_eq_card_discordantPairs`, `card_discordantPairs_eq_mul`, `weight_eq_zeroCount_mul`, `prefixParity_exampleSeq` |
| Section 4 & §4.1 (Theorem 4.1, Equation (5), Corollary 4.2, Equation (6)) | Lines 504–620 | [WeightSpectrum.lean](Papers/arxiv_2608_17606/WeightSpectrum.lean) | `weightSpectrum`, `zeroCountSolutions`, `card_filter_zeroCount_prefixParity_eq`, `weightSpectrum_eq`, `card_filter_weight_eq`, `exists_balanced_triangle_iff_isSquare`, `isBalanced_triangle_iff_zeroCount_of_sq`, `card_filter_isBalanced_of_sq`, `card_filter_isBalanced_eq` |
| §4.2 & §4.3 (Corollary 4.3, Theorem 4.4, Corollary 4.5) | Lines 621–735 | [ExtremalWeights.lean](Papers/arxiv_2608_17606/ExtremalWeights.lean) | `canonicalSeq`, `weight_canonicalSeq`, `nonzeroWeightSpectrum`, `isLeast_nonzeroWeightSpectrum`, `isLeast_nonzeroWeightSpectrum_gt_self`, `isGreatest_weightSpectrum`, `extremal_weights`, `adjacentOnesSeq`, `weight_eq_self_iff`, `filter_weight_eq_self`, `card_filter_weight_eq_self`, `weight_canonicalSeq_mid` |
| Section 5 (Theorem 5.1, average-balance remark) | Lines 736–777 | [AverageWeight.lean](Papers/arxiv_2608_17606/AverageWeight.lean) | `two_mul_sum_weight_eq`, `sum_weight_eq`, `averageWeight`, `averageWeight_eq`, `averageWeight_real_eq`, `averageWeight_eq_half_card_triangleIndex` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2608_17606
```
