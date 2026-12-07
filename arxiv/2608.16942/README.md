# Formalization of *On the Cauchy-Hamel Continuity of Real Functions* (`arXiv:2608.16942v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of Real Functions"* (`arXiv:2608.16942v2`), inside `namespace Papers.arxiv_2608_16942` under [`Papers/arxiv_2608_16942/`](Papers/arxiv_2608_16942/).

## Formalization Notes

Source: Gabriel Istrate, *"On the Cauchy-Hamel Continuity of Real Functions"* (`arXiv:2608.16942v2`, `main.tex` through `\end{document}`).

1. **Omitted nondegeneracy hypothesis on Euclidean intervals in Lemmas 7.17–7.18 inside Theorem 7.15 (`s11_pathological.tex`, lines 264–276)**
   - **Original text**: The embedded sub-lemmas (Lemmas 7.17–7.18) inside the proof of Theorem 7.15 state that $(\mathbb{R} \setminus \mathbb{Q}) \cap I$ is comeagre in $I$ *"for every nonempty Euclidean interval $I$"* (line 265), that $(\mathbb{R} \setminus \mathbb{Q}) \cap I \neq I$ (line 272), and in the proof (line 275) that *"every nonempty interval $I$ contains a rational number"*. Unlike `s02_preliminaries.tex` (line 131) and `s04_constructions.tex` (lines 51, 63, 132, 142, 232), which explicitly write *"nondegenerate"*, these sub-lemmas omit the nondegeneracy qualification.
   - **Why the literal statement fails**:
     - For $I = \{0\}$ (a nonempty `OrdConnected` interval), $(\mathbb{R} \setminus \mathbb{Q}) \cap \{0\} = \emptyset$, which is meagre (not comeagre) in the nonempty finite subtype $\{0\}$.
     - For $I = \{\sqrt{2}\}$ (a nonempty `OrdConnected` interval), $\mathbb{Q} \cap \{\sqrt{2}\} = \emptyset$ and $(\mathbb{R} \setminus \mathbb{Q}) \cap \{\sqrt{2}\} = \{\sqrt{2}\} = I$.
   - **Lean formalization & verification**:
     - Amended in [`PathologicalTopologies.lean`](Papers/arxiv_2608_16942/PathologicalTopologies.lean) (`irrational_inter_interval_comeagre_and_ne`) by adding `(hI_nd : ∃ a ∈ I, ∃ b ∈ I, a < b)` (and similarly `Real.IsOpenInterval I` in `irrational_inter_openInterval_comeagre_and_ne`).
     - Formal counterexamples to the unguarded statements are proved in `singleton_zero_interval_irrational_inter_not_comeagre` and `singleton_sqrt_two_interval_irrational_inter_eq` in [`PathologicalTopologies.lean`](Papers/arxiv_2608_16942/PathologicalTopologies.lean).

## Source & Attribution

- **Title**: *On the Cauchy-Hamel Continuity of Real Functions*
- **Author(s)**: Gabriel Istrate
- **Copyright**: Copyright © 2026 Gabriel Istrate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16942v2 (`arXiv:2608.16942v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, and corollaries in the compiled TeX of `arXiv:2608.16942v2` (`main.tex` through `\end{document}`) are formalized and proved in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms.

- **Set-theoretic assumptions**: Results in the paper requiring Choice / Hamel bases hold unconditionally in Lean's classical type theory; the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`) is passed as an explicit binder `(hCH : Cardinal.ContinuumHypothesis)` in `isQSpace_*` and `isSigmaDiscreteSubspace_univ_*` (`PathologicalTopologies.lean`, corresponding to Theorem 7.11).
- **Formalization notes & conventions**: The embedded sub-lemmas (Lemmas 7.17–7.18 inside Theorem 7.15, `s11_pathological.tex` lines 265, 272, 275) omit the word *nondegenerate* and literally fail on singleton intervals `{0}` and `{\sqrt{2}}`; see `## Formalization Notes` and the amended theorems plus formal counterexamples in `PathologicalTopologies.lean`. The figure file `q_continuity_inclusion_diagram.pdf` referenced in Figure 1 is not present in the source distribution; all inclusions, strict separations, and incomparabilities described in `s01_introduction.tex` (lines 150–156) are formalized directly in `Separations.lean`.

## Module Map

| Module | Source Sections & Main Results |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_16942/Defs.lean) | Preliminaries (`IsSymmetrickAdditive`, `hamelCoord`, `hamelBoundedSupp`, `ratLine`, `ratSeg`, `IsDarboux`, `IsStronglyDarboux`, `IsUnifLimDarboux`, `baire_continuity_real`, `IsQSpace`, `IsQSetSpace` via Mathlib `IsDiscrete` and `TopologicalSpace.IsSigmaDiscreteSubspace`), all eight continuity notions, `tauH`, `tauQ`, algebraic closure, Lemma 4.3, Theorem 4.4, additive `IsBilaterallyQContinuous` |
| [`Characterizing.lean`](Papers/arxiv_2608_16942/Characterizing.lean) | `s12_characterizing.tex`: Theorem 8.1 (`isTauQContinuous_tfae`), Theorem 8.2 (`bilateralQWitness`, `isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine`, `qWitness`, Lemma 8.3, Lemma 8.4, `isQContinuous_iff_forall_exists_witness`, `isQContinuous_tfae_line_witness`) |
| [`BaireAndDarboux.lean`](Papers/arxiv_2608_16942/BaireAndDarboux.lean) | `s03_candidates.tex`, `first_results.tex`, `s05_baire.tex`, `s06_darboux.tex`: `IsQContinuous.isUnifLimDarboux`, Baire class 1 candidate failures (`thomae`, `sinInvOrZero`, `unitStep`), Lemma 5.2 and continuity of Baire 1 `LAC` functions, Theorem 6.1 |
| [`PathologicalTopologies.lean`](Papers/arxiv_2608_16942/PathologicalTopologies.lean) | `s11_pathological.tex`: Test #6 (nonmeagre & nonzero outer measure), Theorem 7.2, Proposition 7.3, Theorem 7.7, Lemma 7.8, Theorem 7.11, Lemma 7.13, Lemma 7.14, Theorem 7.15 (including Lemmas 7.17–7.18), Theorem 7.19, Remark 7.20, Theorem 7.21 |
| [`LineWellOrder.lean`](Papers/arxiv_2608_16942/LineWellOrder.lean) | `s04_constructions.tex` (Theorem 9.1): general `ℚ`-vector space affine-line well-ordering (`exists_wellOrdering_affineRatLines`) and continuum-indexed specialization `exists_wellOrdering_ratLines_real` |
| [`ExamplesAndAppendix.lean`](Papers/arxiv_2608_16942/ExamplesAndAppendix.lean) | `s10_examples.tex` (Definition 10.1, Theorem 10.2) and `s08_failed_test.tex` (Theorem 12.1, Remark 12.4) |
| [`Constructions.lean`](Papers/arxiv_2608_16942/Constructions.lean) | `s04_constructions.tex` lines 44–483: Theorem 9.2, Lemma 9.3, Lemma 9.4, Theorem 9.6, Theorem 9.7, Theorem 9.8, Lemma 9.9 |
| [`Realization.lean`](Papers/arxiv_2608_16942/Realization.lean) | `s04_constructions.tex` lines 493–591: Theorem 9.12, Corollary 9.13, Corollary 9.14 |
| [`Separations.lean`](Papers/arxiv_2608_16942/Separations.lean) | `s04_constructions.tex` lines 595–646 & `s01_introduction.tex`: strict separations `C_{biℚ} ⊊ C_{ℚ}` and `C(τ_ℚ) ⊊ LAC`, non-topologizability of `IsQContinuous` and `IsBilaterallyQContinuous`, Tests #1–#2 across all 8 notions, and the full Figure 1 inclusion/incomparability summary |
