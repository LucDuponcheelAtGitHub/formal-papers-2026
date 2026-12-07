# Bourbaki--Zorn Normal Forms for Maximality Arguments

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bourbaki--Zorn Normal Forms for Maximality Arguments*
- **Author(s)**: You-Chang Liu
- **Copyright**: Copyright © 2026 You-Chang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08274 (`arXiv:2605.08274v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and corollaries of the preprint (`arXiv:2605.08274`, Sections 2–7) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`.

Two formalization notes apply to the setting and signatures:

- **Choice-free remarks vs. Lean's `Classical.choice`**: Remark 5.2 and Section 7 of the source observe that admitting least upper bounds for all nonempty well-ordered subsets is strictly weaker in Choice-free ZF than admitting least upper bounds for all nonempty chains. Because Lean's type theory includes `Classical.choice`, `chainComplete_iff_wellOrdered_lub` proves their equivalence in Lean; meanwhile, `exists_isMax_of_wellOrdered_lub_of_choice` also exposes the source's explicit choice-function hypothesis `(hchoice : ∀ f : X → Set X, (∀ x, (f x).Nonempty) → ∃ s : X → X, ∀ x, s x ∈ f x)`.
- **Generalization of the Tower Comparison Lemma**: In Lemma 4.1 (`tower_comparison`), the successor condition of `IsBourbakiTower` (`IsSuccIn Y v (f v)`) directly yields `v < f v` without invoking `IsProgressive f`, so `tower_comparison` omits the unused `IsProgressive f` hypothesis. Similarly, `wellOrdered_bourbakiWitt` takes an explicit base point `x₀ : X` without an extra `[Nonempty X]` typeclass binder.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Preliminaries) | Well-ordered subsets, initial segments, successors, successor/limit elements, LUBs | `Papers.arxiv_2605_08274.Preliminaries` | `IsWellOrdered`, `isWellOrdered_iff_isChain_and_isWF`, `isWellOrdered_iff_isWellOrder`, `initSeg`, `weakInitSeg`, `IsInitialSegOf`, `IsProperInitialSegOf`, `IsSuccIn`, `succIn`, `IsSuccElem`, `IsLimitElem` |
| Section 3 (Progressive Maps and Bourbaki Towers) | Progressive and strictly progressive maps; Bourbaki `f`-towers | `Papers.arxiv_2605_08274.BourbakiTower` | `IsProgressive`, `IsStrictlyProgressive`, `IsBourbakiTower`, `isBourbakiTower_singleton` |
| Section 4 (The Tower Comparison Lemma) | Comparability of Bourbaki towers based at the same initial point | `Papers.arxiv_2605_08274.BourbakiTower` | `tower_comparison` |
| Section 5 (The Well-Ordered Bourbaki--Witt Normal Form) | Largest Bourbaki tower, fixed-point theorem, and no strict progression principle | `Papers.arxiv_2605_08274.BourbakiTower` | `largestBourbakiTower`, `isGreatest_largestBourbakiTower`, `mem_and_fixedPt_of_isLUB_largestBourbakiTower`, `wellOrdered_bourbakiWitt`, `exists_isFixedPt_of_isProgressive`, `no_strictlyProgressive` |
| Section 6 (The Bourbaki--Zorn Machine) | Strict upper cones and Bourbaki--Zorn fixed-point obstruction | `Papers.arxiv_2605_08274.BourbakiZorn` | `strictUpperCone`, `exists_isMax_of_wellOrdered_lub_of_choice`, `exists_isMax_of_wellOrdered_lub` |
| Section 7 (Relation with Zorn's Lemma) | Specializations to chain-complete posets, cofinal well-ordered subsets, classical equivalence, and witnesses | `Papers.arxiv_2605_08274.BourbakiZorn` | `bourbakiWitt_of_chainComplete`, `bourbakiZorn_of_chainComplete`, `exists_isMax_of_chains_bounded_via_choice`, `exists_cofinal_isWellOrdered_of_isChain`, `chainComplete_iff_wellOrdered_lub` |
