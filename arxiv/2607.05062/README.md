# Tempus fugit: Anyone can understand temporal logic if they have to save the realm (`arXiv:2607.05062`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the formal logic, finite-trace semantics, worked example, and trace-update
properties in *Tempus fugit: Anyone can understand temporal logic if they have to save the realm*
(`arXiv:2607.05062`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Tempus fugit: Anyone can understand temporal logic if they have to save the realm*
- **Author(s)**: Benjamin Bisping, Tobias Loch, Mustafa Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm
- **Copyright**: \Copyright{Benjamin Bisping, Tobias Loch, Mustafa Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm} (Copyright © 2026 Benjamin Bisping, Tobias Loch, Mustafa Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm)
- **Source**: https://arxiv.org/abs/2607.05062 (`arXiv:2607.05062v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2607.05062` is a `cs.LO` educational/tool paper presenting the browser game *Tempus fugit*,
in which players cast spells and defend against enemy attacks governed by formulas in linear
temporal logic with past over finite traces (`PLTL_fin`). This formalization captures all formal
mathematical definitions, worked example evaluations, and logical/trace-mechanic claims in
`main.tex` (Sections 2, 3.2, 4.1, and 4.3), and links the
`{□, ◇, □⁻¹, ◇⁻¹}` fragment directly to upstream `Cslib.Logic.Modal.BTL`. Narrative, pedagogical,
and TypeScript/Phaser browser-UI descriptions in Sections 1, 3.1, 3.3, 4.2, and 5 contain no formal
mathematical claims and are outside the scope of formalization.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_05062` and are re-exported by
`Papers/arxiv_2607_05062.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_05062.Defs` | `PLTL` syntax (`Formula`, Definition 1), non-empty finite traces (`FiniteTrace`), finite-trace satisfaction (`Satisfies`, Definition 2), semantic equivalence (`Equiv`), trace transformations (`updateAt`, `activateFrom`, `extend`, `extendWithDefault`, `reverse`), and syntactic operator fragments (`IsPropositional`, `IsPast`, `IsFuture`, `IsGameFragment`, `IsBTL`). |
| `Papers.arxiv_2607_05062.Semantics` | Boundary laws (`not_satisfies_previous_firstIdx`, `not_satisfies_next_lastIdx`), dualities and expressibility (`equiv_globally_not_eventually_neg`, `equiv_historically_not_once_neg`, `satisfies_eventually_iff_until_taut`, `satisfies_once_iff_since_taut`), one-step temporal expansion laws, time-reversal symmetry (`satisfies_reverse_dual_iff`), fragment locality and trace-extension invariance (`satisfies_extend_iff_of_isPast`, `satisfies_updateAt_previous_iff_of_isPast`, `not_globally_extend_invariant`), computable syntax-tree interpreter (`BoolTrace`, `evalBool`, `evalBool_eq_true_iff`, `decidableSatisfiesOfBoolTrace`), and upstream `Cslib.Logic.Modal.BTL` equivalence (`FiniteTrace.toBTLModel`, `Formula.toBTL`, `satisfies_iff_btl`). |
| `Papers.arxiv_2607_05062.TempusFugit` | The four-rune alphabet `Rune` (`AP_TF = {L, T, N, S}`), Example 3 (`lightningRainFormula`, `sigmaL`, `sigmaR`, and all satisfaction/non-satisfaction claims), Section 3.2 *Lightning rain* → *Dark beam* follow-up and quasi-infinite trace-extension theorems, fragment classifications, computable evaluation checks, and joint non-vacuity witness (`nonvacuity_tempusFugit`). |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2607_05062.*`) |
| :--- | :--- |
| Definition 1 (`def:pltl-syntax`, `main.tex:172-198`): Syntax of `PLTL` | `Formula` |
| Definition 2 (`def:pltl-semantics`, `main.tex:203-242`): Finite-trace semantics of `PLTL` | `FiniteTrace`, `Satisfies`, `satisfies_atom` .. `satisfies_since` |
| Example 3 (`ex:pltl`, `main.tex:244-270`): `AP_TF`, `φ_L`, `σ_L`, `σ_R` | `Rune`, `card_rune`, `lightningRainFormula`, `sigmaL`, `sigmaR` |
| Example 3 (`main.tex:255`): `σ_L, 1 ⊨ N`, `σ_L, 0 ⊨ L ∧ T`, `σ_L, 3 ⊨ S`, `σ_L, 3 ⊨ φ_L` | `sigmaL_satisfies_nature_at_1`, `sigmaL_satisfies_light_transform_at_0`, `sigmaL_satisfies_strength_at_3`, `sigmaL_satisfies_lightningRain_at_3` |
| Example 3 (`main.tex:256`): `σ_L, 2 ⊭ ○⁻¹○⁻¹N`, `σ_L, 2 ⊭ φ_L` | `sigmaL_not_satisfies_prev_prev_nature_at_2`, `sigmaL_not_satisfies_lightningRain_at_2` |
| Example 3 (`main.tex:257, 269`): distinct models and `σ_R, 5 ⊨ φ_L` | `sigmaR_satisfies_lightningRain_at_5`, `sigmaL_ne_sigmaR`, `distinct_models_of_lightningRain` |
| Section 3.2 (`main.tex:335`): single-turn mutation preserves past-previous | `FiniteTrace.updateAt`, `satisfies_updateAt_previous_iff_of_isPast` |
| Section 3.2 (`main.tex:337-342`): *Lightning rain* enables *Dark beam* `□(L ∨ N) ∧ ◇⁻¹S` | `darkBeamFormula`, `lightningRainEffect`, `lightningRain_followed_by_darkBeam`, `lightningRain_followed_by_darkBeam_later`, `sigmaR_not_satisfies_darkBeam_at_5`, `sigmaR_after_lightningRain_satisfies_darkBeam_at_5` |
| Section 3.2 (`main.tex:350`): `until`/`since`-free card fragment | `Formula.IsGameFragment`, `lightningRainFormula_isGameFragment`, `darkBeamFormula_isGameFragment` |
| Section 3.2 (`main.tex:351-352`): quasi-infinite trace extension with default values | `FiniteTrace.extend`, `FiniteTrace.extendWithDefault`, `satisfies_extend_iff_of_isPast`, `not_globally_extend_invariant`, `lightningRain_followed_by_darkBeam_quasiInfinite`, `lightningRain_followed_by_darkBeam_extendWithDefault` |
| Section 4.1 (`main.tex:406-410`): propositional/past/future progression and non-triviality | `Formula.IsPropositional`, `Formula.IsPast`, `Formula.IsFuture`, `lightningRainFormula_nontrivial`, `darkBeamFormula_nontrivial` |
| Section 4.3 (`main.tex:466, 472`): finite-trace AST evaluator | `BoolTrace`, `evalBool`, `evalBool_eq_true_iff`, `decidableSatisfiesOfBoolTrace`, `evalBool_sigmaL_lightningRain_3`, `evalBool_sigmaL_lightningRain_2`, `evalBool_sigmaR_lightningRain_5` |
| Section 4.3 (`main.tex:475`): `○⁻¹φ` is false at the first state | `not_satisfies_previous_firstIdx` (paired with `not_satisfies_next_lastIdx`) |
| Upstream `Cslib` BTL equivalence | `Formula.IsBTL`, `FiniteTrace.toBTLModel`, `Formula.toBTL`, `satisfies_iff_btl`, `darkBeam_btl_iff` |

## Upstream Libraries Reused

- `Cslib.Logics.BTL.Basic` (`Cslib.Logic.Modal.BTL.Model`, `Cslib.Logic.Modal.BTL.Proposition`, `Cslib.Logic.Modal.BTL.Direction`, `Cslib.Logic.Modal.Satisfies.btl_*` lemmas) and `Cslib.Logics.Modal.Semantics`: used to prove an exact semantic equivalence (`satisfies_iff_btl`, specialized to *Dark beam* in `darkBeam_btl_iff`) between finite-trace `PLTL` on the `{□, ◇, □⁻¹, ◇⁻¹}` fragment and `Cslib`'s Basic Temporal Logic over the reflexive linear frame `(Fin σ.length, ≤)`.
- `Mathlib.Data.Set.Basic`, `Mathlib.Data.Set.Insert`, `Mathlib.Data.List.FinRange`, `Mathlib.Data.Fintype.Card`.

## Formalization Notes

- **Position indexing (`main.tex:207`)**: Definition 2 specifies satisfaction `σ, i ⊨ φ` for positions `0 ≤ i < n` of a non-empty finite trace `σ = σ₀ ⋯ σ_{n-1}`. We encode `i` as `Fin σ.length` (with `σ.length > 0` guaranteed by `FiniteTrace.nonempty`), making out-of-bounds indices unrepresentable and eliminating partiality or default-value artifacts.
- **Associativity of conjunction in `φ_L` (`main.tex:251`)**: The formula `φ_L := ○⁻¹○⁻¹N ∧ ◇⁻¹(L ∧ T) ∧ S` is parenthesized left-associatively in `lightningRainFormula`; `equiv_conj_assoc` verifies that left- and right-associated conjunctions are semantically equivalent over all finite traces and positions.
- **Scoping of non-mathematical sections**: Sections 1, 3.1, 3.3, 4.2, and 5 (and the browser/TypeScript UI discussion in Section 4.3) describe gameplay, narrative, pedagogy, and software implementation without formal theorems; they are intentionally excluded beyond the formal trace-update and AST-evaluation mechanics of Sections 3.2 and 4.3.
