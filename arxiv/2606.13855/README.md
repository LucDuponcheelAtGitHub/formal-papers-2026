# From Phase Semantics to Base-extension Semantics (and back)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_13855`.

## Formalization Notes

The notes below record discrepancies identified while formalizing Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`, `arxiv_main.tex`), together with compiling Lean counterexamples and the amended definitions used in the formalization.

### 1. Structural-Atom Preservation in Base Extensions

#### Source Location (`arXiv:2606.13855v2`)

- `arxiv_main.tex`, Section 2.3, Definition 2.11 (Extensions, lines 347–349):
  `C ⊇ B` is defined by `At_C = At_B`, `Rule_C ⊇ Rule_B`, and `♭_C = ♭_B`, without requiring that `C` preserve the set of structural atoms of `B`.
- `arxiv_main.tex`, Section 2.3, Definition 2.14 (Support, clauses `(!)` and `(?)`, lines 423–425):
  both exponential clauses quantify over multisets `S` that are structural in the outer base `B`.
- Affected statements in `arXiv:2606.13855v2`:
  - Appendix A, Lemma A.1 (Monotonicity, lines 933–935);
  - Appendix A, Lemma A.2 (`notbang`, lines 937–945);
  - Appendix A, Theorem A.10 (Soundness, lines 994–1028);
  - Section 3.1, Lemma 3.8 (`intersupport`, lines 687–703) under the alternative inner-extension reading described below.

#### Note

1. **Literal reading (`S` structural in `B`, unrestricted `Rule_C ⊇ Rule_B`)**:
   Because an unrestricted extension `C ⊇ B` can add weakening and contraction rules for an atom that was not structural in `B`, `Struct(B)` can be a proper subset of `Struct(C)`. In the `(?φ)` clause, quantification over `S` structural in the base occurs in a negative position, so passing from `B` to `C` strengthens the condition on `(?φ)`. Consequently, monotonicity fails for `(?p)`, the reverse direction of Lemma A.2 fails for `p^\bot`, and soundness fails for the classical linear logic theorem `?p ⊢_{LL} (!(p^\bot))^\bot`.
   - Specifically, consider the 3-atom base `B` over `{p, q, ⊥}` (`ErrataAtom`) closed under `Ax`, `Subs`, and the single rule `(∅; p ⊢ ⊥) / (∅ ⊢ ⊥)`, and its extension `C` adding weakening and contraction rules for `q` together with `p, q ⊢ ⊥`. In `B`, no atom is structural (`Struct(B) = {∅}`), so `⊩_B^∅ ?p` holds, whereas in `C`, `q` is structural and `p ⊩_C^{q} ⊥` while `q ⊬_C ⊥`, so `⊩_C^∅ ?p` fails. Moreover, `⊩_B^∅ (!(p^\bot))^\bot` fails (witnessed at `C` with multiset `{q}`), giving a counterexample to both Lemma A.2 and soundness of `?p ⊢_{LL} (!(p^\bot))^\bot`.

2. **Inner-extension alternative (`S` structural in `C`, unrestricted `Rule_C ⊇ Rule_B`)**:
   Replacing "structural in `B`" by "structural in `C`" in the `(!)` and `(?)` clauses restores monotonicity, but allows an unrestricted extension `C ⊇ P_𝔹` of a phase-induced base `P_𝔹` to make a non-exponential atom `a ∈ D_M` structural whenever `a ⊆ 1` and `a ⊆ a ⊗ a` even though `a` is not of the form `!b` (which occurs whenever the phase space's submonoid `J` is not maximal).
   - Specifically, take the phase space `(𝒫({false, true}), ∩, {false, true})` with `⊥ = {∅}` and trivial submonoid `J = {{false, true}}`, with valuation `v(()) = {∅, {false}}` (`powersetBoolTrivialJModel`), and let `a = {∅, {false}}` and `b = a^\bot = {∅, {true}}`. Then `⟦?b⟧ = 𝒫({false, true}) = 1` is supported by `∅` in `P_𝔹`, whereas extending `P_𝔹` by weakening and contraction for `a` preserves phase inclusion (since `a ⊆ 1` and `a ∩ a = a`) so `{a} ⊬_C ⊥` while `b ⊩_C^{a} ⊥`, giving a counterexample to `⊩_{P_𝔹}^∅ ?b` and hence Lemma 3.8 (`?b ⊣⊢_{P_𝔹} ⟦?b⟧`).

#### Compiling Counterexamples (`Papers/arxiv_2606_13855/ErrataCounterexamples.lean`)

All counterexamples are formalized on genuine `Base` and `PhaseModel` carriers satisfying every standing assumption of `arXiv:2606.13855v2`:

- `Papers.arxiv_2606_13855.raw_monotonicity_counterexample`: refutes Lemma A.1 (Monotonicity) under the literal extension and support definitions.
- `Papers.arxiv_2606_13855.raw_notbang_counterexample`: refutes Lemma A.2 under the literal definitions.
- `Papers.arxiv_2606_13855.raw_soundness_counterexample`: refutes Theorem A.10 (Soundness) for `?p ⊢_{LL} (!(p^\bot))^\bot` under the literal definitions.
- `Papers.arxiv_2606_13855.variantA_intersupport_counterexample` and `Papers.arxiv_2606_13855.not_variantAIntersupported_quest_factB`: refute Lemma 3.8 under the inner-extension alternative for non-maximal `J`.

#### Repair Used in the Formalization

In `Papers/arxiv_2606_13855/BaseExtension.lean`, `Base.IsExtension B C` adds the structural-atom preservation condition:

```lean
∀ p : Atom, C.IsStructural p ↔ B.IsStructural p
```

Equivalently, extensions of a base `B` may add new atomic rules as long as they do not promote previously non-structural atoms of `B` into structural atoms. With this condition in place, the paper's exponential support clauses, monotonicity (`Base.Supports.mono`), Lemma A.2 (`Base.supports_perp_bang_iff`), soundness (`soundness`), completeness (`completeness`), phase-to-base intersupport (`PhaseModel.intersupported_toBase_evalBaseFormula`), base-to-phase validity (`Base.starInterp_eq_supportFact`), and both round-trip equivalence theorems (`PhaseModel.roundTrip_comp_eq_id`, `Base.roundTrip_intersupported`) all hold under standard Lean axioms.

### 2. Context-Inclusion Side Condition on Atomic Rules

#### Source Location (`arXiv:2606.13855v2`)

- `arxiv_main.tex`, Section 2.3, line 271: defines a rule `{L_i; K_i ⊢ p_i}_{i=1..n} ∪ {L_{n+1} ⊢ p_{n+1}}` with the side condition `L_{n+1} ⊆ ⊎_{i=1}^n L_i`.
- Contradicted in the manuscript itself by:
  - Definition 2.7 (`Ax`, line 293): `∅ / p ⊢ p` (`n = 0`, `{p} ⊈ ∅`);
  - Example 2.13 (CSL-deadline base, line 368): the zero-premise rules `∅ / p ⊢ q` and `∅ / q ⊢ r` (`n = 0`, non-empty conclusion context);
  - Appendix A, Definition A.11 (Simulation base, line 1030): `⊤I` (`∅ / L ⊢ ⊤`) and `0E` (`L ⊢ 0 / L, K ⊢ χ`).

#### Repair Used in the Formalization

In `Papers/arxiv_2606_13855/BaseExtension.lean`, `Rule` omits the contradictory `L_{n+1} ⊆ ⊎_{i=1}^n L_i` restriction so that `Ax`, `cslExampleBase`, and `simulationBase` can be faithfully represented. In `Papers/arxiv_2606_13855/ErrataCounterexamples.lean`, `not_satisfiesCtxInclusion_rule_ax`, `cslExampleBase_violates_ctxInclusion`, and `simulationBase_violates_ctxInclusion` verify these violations formally.

### 3. Exponential De Morgan Duality in Natural Deduction

#### Source Location (`arXiv:2606.13855v2`)

- `arxiv_main.tex`, Section 2.1 (lines 152–161): linear negation `φ^\bot` is a primitive connective in the formula grammar rather than a defined De Morgan involution.
- `arxiv_main.tex`, Appendix A, Theorem A.10 (Soundness, lines 994–1028) and Definition A.11 (Simulation base, lines 1030–1091): the simulation base treats `(?β)^\bot` (`¬?β`) as a structural formula equipped with `Wk` and `Ctr` alongside `!β`.

#### Repair Used in the Formalization

In `Papers/arxiv_2606_13855/Soundness.lean`, `LLProvable` includes `perpQuestToBangPerp : LLProvable {φ.quest.perp} φ.perp.bang` (`{(?φ)^\bot} ⊢ !(φ^\bot)`), matching Classical Linear Logic and ensuring that the simulation base translates into `LLProvable` (`derives_simulationBase_imp_llProvable`) and base-extension completeness holds (`completeness`). In `Papers/arxiv_2606_13855/ErrataCounterexamples.lean`, `not_llProvableNoDeMorgan_perpQuestToBangPerp` proves via a two-submonoid phase model on `InterSet Bool` (`I_! = {1}`, `I_? = Set.univ`) that `{(?p)^\bot} ⊢ !(p^\bot)` is not derivable from the remaining rules (`LLProvableNoDeMorgan`).

## Source & Attribution

- **Title**: *From Phase Semantics to Base-extension Semantics (and back)*
- **Author(s)**: Ekaterina Piotrovskaya
- **Copyright**: `\Copyright{Ekaterina Piotrovskaya}`
- **Source**: https://arxiv.org/abs/2606.13855 (`arXiv:2606.13855v2`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries, concrete examples, and technical remarks of Sections 2–3 and Appendices A–B of `arXiv:2606.13855v2` under standard Lean axioms (zero `sorry`s, zero additional axioms, zero imported megatheorems).

Three minor adjustments relative to the literal text of `arXiv:2606.13855v2` are documented and formally justified in `## Formalization Notes` and `ErrataCounterexamples.lean`: (1) `Base.IsExtension` requires base extensions to preserve the set of structural atoms (`∀ p, C.IsStructural p ↔ B.IsStructural p`); (2) `Rule` omits the side condition `L_{n+1} ⊆ ⊎_{i=1}^n L_i`, which is contradicted by `Ax`, Example 2.13, and `⊤I`/`0E` in the simulation base; and (3) `LLProvable` includes the primitive-negation exponential De Morgan rule `perpQuestToBangPerp : {(?φ)^\bot} ⊢ !(φ^\bot)`, matching Classical Linear Logic and the paper's simulation base.

Classical phase spaces (`PhaseSpace`) are also connected directly to `LinearLogic.setLolli` and `LinearLogic.IntuitionisticPhaseSpace` from `PaperLib.Logic.LinearLogic.PhaseSpace` via `PhaseSpace.orth_eq_setLolli` and `PhaseSpace.toIntuitionisticPhaseSpace`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 | `Papers/arxiv_2606_13855/PhaseSemantics.lean` | Classical linear logic formulas (`Formula`), phase spaces (`PhaseSpace`), facts (`PhaseSpace.Fact`), orthogonality properties (Prop. 2.3), `(ℕ, +, 0)` with `⊥ = {1}` example, phase models (`PhaseModel`), interpretation, validity, definable facts, and bridge to `PaperLib.Logic.LinearLogic.PhaseSpace`. |
| Sec. 2.3 & App. A (lemmas) | `Papers/arxiv_2606_13855/BaseExtension.lean` | Two-zone atomic sequents (`Sequent`), rules (`Rule`), bases (`Base`), structural atoms (`Base.IsStructural`), structural-preserving extensions (`Base.IsExtension`), atomic derivability (`Base.Derives`), CSL-deadline example, support (`Base.Supports`, `Base.ContextSupports`) for MALL and exponentials (`!`, `?`), validity, intersupport, Lemma 2.17, monotonicity (Lemma A.1), Lemma A.2, Corollary A.3, Lemma A.4 (RAA), and generic elimination lemmas (Lemmas A.5–A.9). |
| Sec. 3.1 & App. B (Pt. 1) | `Papers/arxiv_2606_13855/PhaseToBase.lean` | Phase-to-base translation `PhaseModel.toBase` (Def. 3.1), maximal-`J` remark, formula/multiset evaluation `⟦-⟧` (`evalBaseFormula`, `evalMultiset`), structural atom characterization (Lemma 3.5), support-derivability equivalence (Lemma 3.6), inclusion characterization (Lemma 3.7), and formula intersupport `φ ⊣⊢_{P_𝔹} ⟦φ⟧` (Lemma 3.8, all connectives and exponentials). |
| Sec. 3.1 (examples) | `Papers/arxiv_2606_13855/PhaseToBaseExamples.lean` | Concrete phase-to-base examples on `(ℕ, +, 0)` with `⊥ = {0, 1}` and `(𝒫({a, b}), ∩, {a, b})` with `⊥ = {∅}` under valuations `v₁` and `v₂`. |
| App. A (soundness) | `Papers/arxiv_2606_13855/Soundness.lean` | Classical linear logic natural deduction calculus `LLProvable` and base-extension soundness (`soundness_in_base`, `soundness`, Thm. A.10). |
| App. A (completeness) | `Papers/arxiv_2606_13855/Completeness.lean` | Simulation base `simulationBase`, structural atom characterization (Lemma A.12), completeness lemma (Lemma A.13), completeness theorem (`completeness`, Thm. A.14), and soundness-completeness equivalence (`llProvable_iff_isValidInference`). |
| Sec. 3.2 & App. B (Pt. 2) | `Papers/arxiv_2606_13855/BaseToPhase.lean` | Base-to-phase translation `Base.toPhaseSpace` and `Base.toPhaseModel` (Def. 3.9), `(-)^*` interpretation (`Base.starInterp`), support-fact characterization (Lemma 3.12, all 12 cases), corollary for `A^v`, three-atom concrete example, and the `J = {∅}` remark. |
| Sec. 3.3 | `Papers/arxiv_2606_13855/Correspondence.lean` | Phase model morphisms (`PhaseModelMorphism`), round-trip isomorphism `g_P ∘ f_P = id` and `f_P ∘ g_P = id` (`PhaseModel.roundTrip_comp_eq_id`, `PhaseModel.roundTripEquiv`), base morphisms (`BaseMorphism`), Lemmas 3.22–3.23, round-trip isomorphism up to intersupport (`Base.roundTrip_intersupported`), and concrete non-vacuity instantiations. |
| Formalization notes verification | `Papers/arxiv_2606_13855/ErrataCounterexamples.lean` | Compiling counterexamples disproving monotonicity, Lemma A.2, and soundness under the unpatched extension definition, disproving Lemma 3.8 under the inner-extension variant, proving violations of the literal rule context-inclusion condition (`Ax`, Example 2.13, `simulationBase`), and proving independence of `perpQuestToBangPerp`. |

## Key Formalized Theorems

- **Soundness and Completeness of B-eS for Classical Linear Logic** (`Soundness.lean`, `Completeness.lean`):
  - `Papers.arxiv_2606_13855.soundness`: `LLProvable Γ φ → IsValidInference Γ φ`
  - `Papers.arxiv_2606_13855.completeness`: `IsValidInference Γ φ → LLProvable Γ φ`
  - `Papers.arxiv_2606_13855.llProvable_iff_isValidInference`: `LLProvable Γ φ ↔ IsValidInference Γ φ`
- **Phase-to-Base Translation Properties** (`PhaseToBase.lean`):
  - `Papers.arxiv_2606_13855.PhaseModel.isStructural_toBase_iff`
  - `Papers.arxiv_2606_13855.PhaseModel.supports_toBase_atom_iff`
  - `Papers.arxiv_2606_13855.PhaseModel.derives_toBase_iff_le`
  - `Papers.arxiv_2606_13855.PhaseModel.intersupported_toBase_evalBaseFormula`
- **Base-to-Phase Translation Properties** (`BaseToPhase.lean`):
  - `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_starInterp`
  - `Papers.arxiv_2606_13855.Base.starInterp_eq_supportFact`
  - `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_supportFact`
- **Bidirectional Round-Trip Equivalences** (`Correspondence.lean`):
  - `Papers.arxiv_2606_13855.PhaseModel.roundTrip_comp_eq_id` (`g_P ∘ f_P = id` and `f_P ∘ g_P = id`)
  - `Papers.arxiv_2606_13855.Base.roundTrip_intersupported` (`g_B(f_B(φ)) ⊣⊢_ℬ φ` and `f_B(g_B(ψ)) ⊣⊢_{(ℬ_ℙ)_𝔹} ψ`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_13855.Correspondence Papers.arxiv_2606_13855.Completeness Papers.arxiv_2606_13855.ErrataCounterexamples
lake exe axioms --module Papers.arxiv_2606_13855.Correspondence
lake exe axioms --module Papers.arxiv_2606_13855.Completeness
lake exe axioms --module Papers.arxiv_2606_13855.ErrataCounterexamples
```
