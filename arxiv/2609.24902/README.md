# Finite Spectra of Syllogistic Logic with Cardinality Comparisons

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Ruiting Jiang
- **Source Preprint**: [`arXiv:2609.24902v1`](https://arxiv.org/abs/2609.24902) (`Jiang_Finite_Spectra.tex`)
- **Lean Root Module**: `Papers.arxiv_2609_24902` (`Papers/arxiv_2609_24902.lean`)

## Formalization Notes

None. All compiled definitions, lemmas, theorems, corollaries, examples, and mathematical
remarks in `Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`) are
formalized faithfully as stated without source discrepancies.

## Scope and Coverage

This formalization covers all compiled definitions, constructions, lemmas, theorems, corollaries,
examples, and mathematical remarks in `Jiang_Finite_Spectra.tex`
(`arXiv:2609.24902v1`) with zero `sorry`s, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_24902.lean` | All | Public root umbrella re-exporting all submodules |
| `Papers/arxiv_2609_24902/Defs.lean` | §§1, 2, 3.1 | First-order & $S^\dagger(\mathrm{card})$ syntax, semantics, semantic negation, cardinality invariance, canonical examples |
| `Papers/arxiv_2609_24902/SpectraProperties.lean` | §3.2 | Variable renaming, intersection & addition closure, disjoint unions, non-spectrum of odds, theory semantic negation |
| `Papers/arxiv_2609_24902/Classification.lean` | §§3.3–3.4 | Characteristic theories $\Gamma_n$, odd/even/intermediate indistinguishability, full classification ($\varnothing, T_k, E_k$), finite theories, non-spectrum of multiples of $3$ |
| `Papers/arxiv_2609_24902/BooleanExtension.lean` | §4 | Boolean connectives, CNF reduction, atomic components $At(\Gamma)$, spectral topology $\mathcal{T}$, explicit open-set classification, Alexandrov $T_0$ non-$T_1$ properties |
| `Papers/arxiv_2609_24902/Reflections.lean` | §5 | $\vee$-noun and $\wedge$-noun extensions ($\Lambda_3$, $\Lambda_3'$, De Morgan interdefinability), pure $\{\forall, \exists\}$-fragment spectra, complete diagrams & elementary embeddings |

## Main Results Correspondence

| Paper Item | Lean Declaration(s) (`Papers.arxiv_2609_24902.*`) |
| :--- | :--- |
| Def. 1.1 (`Spec(\phi)`) | `folFiniteSpectrum`, `mem_folFiniteSpectrum_iff_exists_type`, `mem_folFiniteSpectrum_iff_fin` |
| Def. 1.2, 3.1, 3.2 (`Spec(\Gamma)`, spectra) | `spectrum`, `IsSpectrum`, `tailSpectrum`, `evenTailSpectrum` |
| Thm. 1.3 / Thm. 3.16 (Classification) | `spectrum_eq_empty_or_tail_or_evenTail`, `isSpectrum_iff`, `setOf_isSpectrum_eq` |
| Def. 2.2, Rem. 2.3, Def. 2.4 (`M`, `\bar{x}`, `\models`) | `Noun`, `Noun.bar`, `Sentence`, `Interpretation`, `Interpretation.apply_bar`, `Sentence.Satisfies` |
| Def. 2.5, Lem. 2.6 (Semantic negation) | `Sentence.semNeg`, `Sentence.semNeg_semNeg`, `Sentence.satisfies_semNeg_iff` |
| Def. 2.7–2.9 (Theory satisfaction, consequence) | `Theory.Satisfies`, `Theory.Entails`, `Sentence.Entails`, `Theory.SatisfiableOn`, `Theory.Satisfiable` |
| Lem. 3.3, Cor. 3.4, Ex. 3.5 | `Theory.card_essence`, `mem_spectrum_iff_satisfiableOn_fin`, `spectrum_evenTheory`, `spectrum_contradictoryTheory`, `spectrum_tailTheory` |
| Lem. 3.6–3.8, Cor. 3.9, Rem. 3.10 | `IsSpectrum.inter`, `IsSpectrum.add`, `Theory.Satisfies.sum`, `not_isSpectrum_odd`, `theorySemNeg`, `exists_isSpectrum_not_isSpectrum_compl` |
| §3.3 Multiples of $3$ & Def. 3.11 ($\Gamma_n$) | `not_isSpectrum_threeMul`, `IsHalfTransversal`, `CharRawVarWith`, `charInterpEquiv`, `charTheory` |
| Lem. 3.12–3.15 (Smallest & indistinguishability) | `spectrum_charTheory_subset`, `tailSpectrum_subset_spectrum_charTheory`, `evenTailSpectrum_subset_spectrum_charTheory`, `Ici_subset_spectrum_of_even_of_odd` |
| Cor. 3.17 (Finite axiomatizability) | `IsSpectrum.exists_finite_theory`, `exists_finite_theory_spectrum_eq` |
| §4 CNF, Lem. 4.1, Def. 4.2, Lem. 4.3 | `BoolSentence`, `boolSpectrum`, `IsBoolSpectrum`, `boolSpectrum_union_and`, `BoolSentence.toCNF`, `IsAtomicComponent`, `atomicComponents`, `satisfies_disjFamily_iff_exists_atomicComponent`, `boolSpectrum_eq_iUnion_atomicComponents` |
| Def. 4.4, Thm. 4.5, Rem. 4.6 (Spectral topology) | `spectralSubbasis`, `spectralTopology`, `isTopologicalBasis_isSpectrum`, `isBoolSpectrum_iff_isOpen`, `isBoolSpectrum_iff_explicit`, `alexandrovDiscrete_spectralTopology`, `nhdsKer_singleton_eq_of_odd`, `nhdsKer_singleton_eq_of_even`, `t0Space_spectralTopology`, `not_t1Space_spectralTopology` |
| §5.1 ($\vee$-nouns, $\Lambda_3$, $\wedge$-nouns, $\Lambda_3'$, fn. 3) | `OrNoun`, `orSpectrum`, `lambdaThree`, `spectrum_lambdaThree`, `isOrSpectrum_threeMul`, `AndNoun`, `andSpectrum`, `lambdaThreePrime`, `spectrum_lambdaThreePrime`, `isAndSpectrum_threeMul`, `isOrSpectrum_iff_isAndSpectrum` |
| §5.2 ($\{\forall,\exists\}$-fragment) | `Sentence.IsPureSyllogistic`, `Theory.IsPureSyllogistic`, `spectrum_add_one_of_isPureSyllogistic`, `spectrum_eq_empty_or_tail_of_isPureSyllogistic`, `exists_isPureSyllogistic_spectrum_eq_tailSpectrum` |
| §5.4 Def. 5.1 & Thm. 5.2 (Complete diagrams) | `completeDiagram`, `mem_completeDiagram_iff`, `nonempty_elementaryEmbedding_iff_exists_map_models_completeDiagram`, `nonempty_elementaryEmbedding_iff_exists_expansion_models_completeDiagram` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2609_24902'
```

## Source & Attribution

- **Title**: *Finite Spectra of Syllogistic Logic with Cardinality Comparisons*
- **Author(s)**: Ruiting Jiang
- **Copyright**: Copyright © 2026 Ruiting Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24902 (`arXiv:2609.24902v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
