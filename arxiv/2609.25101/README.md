# The Weighted Union-Set Conjecture Is False (`arXiv:2609.25101v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: *The weighted union-set conjecture is false* — Yimeng Wang (`arXiv:2609.25101v1`, 2026-09-19).

None.

## Source & Attribution

- **Title**: *The weighted union-set conjecture is false*
- **Author(s)**: Yimeng Wang
- **Copyright**: Copyright © 2026 Yimeng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25101 (`arXiv:2609.25101v1`, 2026-09-19); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers.arxiv_2609_25101`, `Papers/arxiv_2609_25101.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, unconditional Lean 4 formalization of all sections,
definitions, lemmas, and theorems of `arXiv:2609.25101v1`. Every proved declaration compiles in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
imported megatheorems, zero omitted sections, and zero conditional conjecture assumptions on proved
results. Frankl's union-closed sets conjecture is imported as the canonical `Prop` predicate
`Finset.FranklUnionClosedConjecture` (from `PaperLib.Combinatorics.SetFamily.UnionClosed`) and
connected to the weighted problem via its `c ≥ 1 / 2` equivalence
(`Papers.arxiv_2609_25101.franklUnionClosedConjecture_iff_exists_ge_half`) and the indicator and
disjoint-Cartesian-power reduction of Section 1
(`Papers.arxiv_2609_25101.franklUnionClosedConjecture_of_hasWeightedUnionSetBound_half`).

## Mathematical Overview

For a finite universe $V$, a nonzero function $w \colon 2^V \to \mathbb{R}_{\ge 0}$ is *admissible*
(`Papers.arxiv_2609_25101.IsAdmissibleWeight`) if $w(\varnothing) = 0$ and
$w(A \cup B) \ge \min\{w(A), w(B)\}$ for all $A, B \subseteq V$; equivalently, every positive
superlevel family $\{A \subseteq V : w(A) \ge t\}$ ($t > 0$) is union-closed and omits
$\varnothing$. Writing
$$p_x(w) = \frac{\sum_{A \ni x} w(A)}{\sum_{A \subseteq V} w(A)}, \qquad \delta(w) = \max_{x \in V} p_x(w),$$
the weighted union-set question asks whether there exists an absolute constant $c_w > 0$ such that
$\delta(w) \ge c_w$ for every admissible function on every finite ground set
(`Papers.arxiv_2609_25101.WeightedUnionSetConjecture`).

Wang disproves this conjecture by establishing:

1. **Quantitative counterexample (Theorem 1.4, )**: For all integers $r \ge 2$
   and $m \ge 1$, there exist a finite ground set $V$ and an admissible function
   $w \colon 2^V \to \mathbb{R}_{\ge 0}$ satisfying
   $$\delta(w) \le \frac{1}{m} + \frac{m - 1}{m r}$$
   (`Papers.arxiv_2609_25101.exists_isAdmissibleWeight_maxWeightCoordFreq_le`, realized explicitly
   by `Papers.arxiv_2609_25101.counterexampleWeight`).
2. **Main theorem (Theorem 1.3, )**: For every $\varepsilon > 0$, choosing
   $m = r = \max\{2, \lceil 2 / \varepsilon \rceil\}$ yields a finite ground set and an admissible
   weight (both real-valued and positive-integer-rescaled `ℕ`-valued) with $\delta(w) < \varepsilon$
   (`Papers.arxiv_2609_25101.exists_isAdmissibleWeight_maxWeightCoordFreq_lt`,
   `Papers.arxiv_2609_25101.exists_nat_isAdmissibleWeight_maxWeightCoordFreq_lt`), refuting
   `Papers.arxiv_2609_25101.WeightedUnionSetConjecture`
   (`Papers.arxiv_2609_25101.not_weightedUnionSetConjecture`).

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Notation, Section 1, Section 3 general blow-ups | `Papers.arxiv_2609_25101.Basic` | `nonemptyUnionClosure`, `coordSlice`, `coordFreq`, `IsCoordBlowup`, `blowupSet`, `blowupFamily`, `HasUnionClosedAbundance`, `franklUnionClosedConjecture_iff_exists_ge_half`, `hasUnionClosedAbundance_iff_emptyFree` |
| Section 1 (, , Question 1.2) & Section 2 (, Lemmas 2.1–2.2) | `Papers.arxiv_2609_25101.AdmissibleWeight` | `IsAdmissibleWeight`, `weightCoordFreq`, `maxWeightCoordFreq`, `WeightedUnionSetConjecture`, `franklUnionClosedConjecture_of_hasWeightedUnionSetBound_half`, `nestedMixtureWeight`, `nestedMixtureWeight_admissible_and_total_and_freq`, `IsGenerationLabeling`, `maxWeightCoordFreq_nestedMixtureWeight_le` |
| Section 3 (, Lemmas 3.1–3.3) & Section 4 (, Lemmas 4.1–4.3) | `Papers.arxiv_2609_25101.PrincipalBlocks` | `gridBlock`, `gridCloneSet`, `gridCloneFamily`, `gridCloneSet_injective`, `card_and_coordFreq_gridCloneFamily`, `card_image_gridCloneSet_union_powerset_eq_and_le`, `ExtGround`, `principalClass`, `principalUnion`, `classMultiUnion`, `principalClass_emptyFree_supClosed_card`, `card_coordSlice_principalUnion_real`, `card_classMultiUnion_real` |
| Section 5 (, Lemmas 5.1–5.6) | `Papers.arxiv_2609_25101.ExtensionCount` | `completedExtension`, `mem_completedExtension_iff_normalForm`, `le_card_completedExtension_real`, `card_oneClassOldFamily_real_le`, `card_multiClassOldFamily_real_le`, `extensionRemainder_real_le`, `coordFreq_rareExtension_le`, `exists_rareCoord_extension`, `card_rareExtGround` |
| Section 6 & Theorems 1.3–1.4 (, Lemmas 6.1–6.3, , ) | `Papers.arxiv_2609_25101.IteratedChain` | `extendChain`, `extendLabeling`, `isGenerationLabeling_extendLabeling`, `IteratedGround`, `card_iteratedGround_succ`, `exists_nested_unionClosed_chain_isGenerationLabeling`, `exists_isAdmissibleWeight_maxWeightCoordFreq_le`, `exists_isAdmissibleWeight_maxWeightCoordFreq_lt`, `exists_nat_isAdmissibleWeight_maxWeightCoordFreq_lt`, `not_weightedUnionSetConjecture` |

## Related formalizations

- [https://github.com/viftode4/weighted-union-set-lean](https://github.com/viftode4/weighted-union-set-lean) — Independent Lean 4 formalization (The weighted union-set conjecture is false) of arXiv:2609.25101.
