# Formalization of `arXiv:2602.12334v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer specifically to the compiled TeX source of
*Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic
Locality* by Jacopo Surace, version `arXiv:2602.12334v1`
(`main.tex`).

### 1. Domain of Uniqueness in Principle V

- **Source location**: Section V.A.5, Principle V (`main.tex:858–863`).
- **Note**: Principle V states that for a finite Boolean lattice $\mathcal{L}$, a
  non-bottom statement $s \in \mathcal{L} \setminus \{\bot\}$, and any $z \in \mathbb{C}$, there
  exists a unique admissible valuation $V : \mathcal{L} \to \mathbb{C}$ with $V(s) = z$ that
  assigns the same value to all atoms of $\mathcal{L}$ appearing in $s$. When $s \neq \top$, the
  symmetry assumption constrains only atoms below $s$ and places no constraint on atoms outside
  $s$, so an admissible valuation on the full ambient universe $\mathcal{L}$ is not uniquely
  determined.
- **Compiling counterexample**:
  `Papers.arxiv_2602_12334.errata_principle5_nonunique_counterexample` in
  [`Principles.lean`](Papers/arxiv_2602_12334/Principles.lean). On the canonical finitely additive valuation system
  `standardValuationSystem` and the two-atom universe `StdUniverse 2`, taking the atom
  `s = stdAtom 2 0 ≠ ⊥` and `z = 1`, the two distinct additive valuations `V₁` (concentrated on
  `stdAtom 2 0`) and `V₂` (assigning `1` to both atoms) are both admissible, satisfy
  `V₁ s = V₂ s = 1`, and trivially assign equal values to all atoms below `s`, yet `V₁ ≠ V₂`.
- **Formalized statement**: Restricting the uniqueness claim to valuations on the relative
  sub-universe $\mathcal{L}_s = \downarrow s$ (matching the proof in Appendix A, `main.tex`, lines
  2368–2378, where $s$ is the top element of the $n$-atom universe under consideration) yields a
  sound and inhabited axiom (`ValuationSystem.principle5_symmetry` in
  [`Principles.lean`](Papers/arxiv_2602_12334/Principles.lean)), satisfied by `standardValuationSystem` and sufficient for
  every step of the proof of Theorem 1 in [`AdditivityTheorem.lean`](Papers/arxiv_2602_12334/AdditivityTheorem.lean).

### 2. Partial-Domain Condition in Definition 4 and Principle IV

- **Source location**: Section V.A.4, Definition 4 (`main.tex:717–738`) and Principle IV
  (`main.tex:748–754`).
- **Note**: Definition 4 defines a partial valuation $p : \mathcal{S} \to \mathbb{C}$
  (with $\bot \in \mathcal{S} \subseteq \mathcal{L}$) to be consistent if $p(\bot) = \varphi$ and
  the deduction rules hold on every syntactic sub-universe $\mathcal{L}' \subseteq \mathcal{S}$
  with at least two atoms. Principle IV then asserts that every consistent partial valuation
  extends to an admissible valuation on $\mathcal{L}$. However, a subset $\mathcal{S}$ can omit
  intermediate joins so that it contains no syntactic sub-universe with $\ge 2$ atoms, causing
  Definition 4 to hold vacuously even when $p$ violates global additivity.
- **Compiling counterexample**:
  `Papers.arxiv_2602_12334.errata_consistentPartialValuation_counterexample` in
  [`Principles.lean`](Papers/arxiv_2602_12334/Principles.lean). In `standardValuationSystem` on the three-atom universe
  `StdUniverse 3` with atoms `a₀, a₁, a₂`, let `S = {⊥, a₀, a₁, a₂, ⊤}` and define
  `p(⊥) = 0`, `p(a₀) = p(a₁) = p(a₂) = 1`, and `p(⊤) = 0`. Every syntactic sub-universe
  `L' ⊆ S` has at most one atom (since joining any two distinct atoms produces a rank-2 element
  outside `S`), so `p` satisfies Definition 4 (`IsConsistentPartialValuation`), yet no finitely
  additive valuation `V` on `StdUniverse 3` can extend `p` because
  `V ⊤ = V a₀ + V a₁ + V a₂ = 3 ≠ 0`.
- **Formalized statement**: Restricting Principle IV to partial domains `S` whose non-bottom
  statements have `ℚ`-linearly independent atom-incidence vectors (`IsIndependentPartialDomain` in
  [`Principles.lean`](Papers/arxiv_2602_12334/Principles.lean)) rules out such hidden algebraic relations across omitted
  intermediate joins. The resulting principle (`ValuationSystem.principle4_realisability`) is
  satisfied by `standardValuationSystem` and directly covers every application of Principle IV in
  Appendix A (free prescription of atomic values and `{⊥, b, a ⊔ b}` chains for surjectivity of
  $\mathsf{G}$ in [`AdditivityTheorem.lean`](Papers/arxiv_2602_12334/AdditivityTheorem.lean)).

## Source & Attribution

- **Title**: *Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic Locality*
- **Author(s)**: Jacopo Surace
- **Copyright**: Copyright © 2026 Jacopo Surace (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12334 (`arXiv:2602.12334v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions,
principles, lemmas, propositions, theorems, and examples of Jacopo Surace's preprint
*Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic
Locality* (`arXiv:2602.12334v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All declarations live inside `namespace Papers.arxiv_2602_12334` across the eight modules in
[`Papers/arxiv_2602_12334/`](Papers/arxiv_2602_12334/). Two minor statement
discrepancies identified in `arXiv:2602.12334v1` (the domain of uniqueness in Principle V and the
partial-domain condition in Definition 4 / Principle IV) are documented with compiling
counterexamples and sharp amended formulations in `## Formalization Notes`.

## Section-to-Module Map

| Source section (`arXiv:2602.12334v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section IV & Appendix C (`AB`-labelling) | [`Universes.lean`](Papers/arxiv_2602_12334/Universes.lean) | `StdUniverse`, `atomCount`, `rankOf`, finite Boolean classification (`exists_orderIso_stdUniverse`), level transitivity (`exists_aut_map_of_rankOf_eq`), `SyntacticSubuniverse`, `SyntacticSubuniverse.relativeUniverse`, `ABUniverse` |
| Section V & Appendix E (`Universality split`) | [`Principles.lean`](Papers/arxiv_2602_12334/Principles.lean) | `IsClassicalTruthAssignment`, `DeductionRuleFamily`, `IsIndependentPartialDomain`, `IsConsistentPartialValuation`, `ValuationSystem`, `ValuationSystem.principle2_oneAtom_atom`, `ValuationSystem.global_universality`, `ValuationSystem.local_universality_subuniverse`, `standardValuationSystem`, formalization notes counterexamples |
| Section VI (definitions & gauge preliminaries) | [`PreProbabilities.lean`](Papers/arxiv_2602_12334/PreProbabilities.lean) | `IsPreProbability`, `isPreProbability_iff_isAdditiveValuation`, `IsPreProbabilityMapping`, `IsAFunction`, `IsAFunction.qLinear`, `IsPreProbability.comp_aFunction` |
| Section V.A.5 (Lemma 1), Section VI (Theorem 1, Lemma 2), Appendices A & B.1–B.2 | [`AdditivityTheorem.lean`](Papers/arxiv_2602_12334/AdditivityTheorem.lean) | `eq_on_level_of_eq_on_atoms`, `exists_admissible_eq_on_atoms`, `opG`, `opK`, `opGN`, `ValCarrier`, `exists_preProbabilityMapping`, `unique_preProbabilityMapping_up_to_aFunction`, `isPreProbabilityMapping_standardValuationSystem_id`, `admissible_const_phi`, `invariant_valuation_preProbability_zero`, `invariant_valuation_iff`, `infinite_preProbabilities_of_exists_ne_phi` |
| Sections VI.A–VI.D & Appendices B.3–B.4 | [`SemanticFrames.lean`](Papers/arxiv_2602_12334/SemanticFrames.lean) | `IsSemanticFrame`, `semanticDim`, `exists_semanticFrame`, `exists_atomic_semanticFrame`, `semanticDim_le_atomCount`, `isSemanticFrame_preProbabilityMapping_iff`, `semanticDim_preProbabilityMapping_eq`, `eq_of_eq_on_semanticFrame`, `IsSynchronisedWith`, `AreSynchronised`, `areSynchronised_of_valuation_mappings`, `synchronise_of_eq_on_semanticFrame`, `localise`, `condPreProb`, `rule_total_pre_prob`, `generalised_bayes_pre_prob` |
| Sections VII–IX, Appendices B.5–B.6 & F | [`QuasiAndClassicalProb.lean`](Papers/arxiv_2602_12334/QuasiAndClassicalProb.lean) | `exists_rat_mul_of_semanticDim_eq_one`, `existsUnique_smul_of_semanticDim_eq_one`, `existsUnique_smul_of_semanticDim_eq_one_exact`, `IsQuasiProbability`, `exists_canonical_quasiProbability`, `example1QuasiProb`, `example1QuasiProb_defined_conditionals`, `relQuasiProb`, `condQuasiProb`, `rule_total_quasi_prob`, `mixed_rule_total_quasi_prob`, `invariant_rule_total_quasi_prob`, `bayes_quasi_stable`, `bayes_quasi_mixed`, `example1QuasiProb_bayes_mixed_witness`, `bayes_quasi_invariant`, `IsProbabilityFunction`, `isProbabilityFunction_iff_monotone`, `exists_probabilityFunction_of_same_sign`, `relProb_isProbabilityFunction`, `rule_total_prob`, `uniformABProb_witness`, `condEquiv` |
| Section X, Section X.A, Section XI (Conclusions) regularity remarks, Appendices B.7–B.8 & G | [`HigherDimensionAndRegularity.lean`](Papers/arxiv_2602_12334/HigherDimensionAndRegularity.lean) | `existsUnique_frame_coords`, `frameCoord`, `semanticComponent`, `isPreProbability_semanticComponent`, `semanticDim_semanticComponent`, `exists_normalised_semanticFrame`, `cauchyAdditive_differentiableAt_zero_eq_mul`, `isAFunction_differentiable_iff`, `eq_of_differentiable_aFunction_top_one`, `cauchyAdditive_real_continuousAt_eq_mul`, `cauchyAdditive_complex_continuousAt_realLinear`, `irrationalExProb`, `exists_irrationalEx_aFunction`, `eq_of_differentiable_aFunction_irrationalExProb`, `sqrtTwoCFError`, `tendsto_sqrtTwoCFError`, `exists_aFunction_magnify_sqrtTwoCFError` |
| Appendix H (`against hypothetical/infinite frequentism`, Subsections H.1–H.2) | [`FrequentismCounterexamples.lean`](Papers/arxiv_2602_12334/FrequentismCounterexamples.lean) | `relFreq`, `HasLimitingFreq`, `constTailSeq`, `powTwoHeadSeq`, `oneColOutput`, `two_thirds_le_relFreq_oneColOutput_powTwoHeadSeq_zero`, `not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq`, `twoColOutput`, `hasLimitingFreq_twoColOutput_fst_zero`, `hasLimitingFreq_twoColOutput_snd_zero`, `not_exists_hasLimitingFreq_twoColOutput` |
