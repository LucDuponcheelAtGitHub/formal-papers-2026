# Case Study: Saturations as Explicit Models in Equational Theories (`arXiv:2602.16324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Case Study: Saturations as Explicit Models in Equational Theories*
- **Author(s)**: Mikoláš Janota, Michael Rawson, Stephan Schulz
- **Copyright**: Copyright © 2026 Mikoláš Janota, Michael Rawson, Stephan Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16324 (`arXiv:2602.16324v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, explicit Herbrand model-construction
theorems, Lexicographic Path Ordering (LPO) theory, Equational Theories Project (ETP) examples,
finite-unsatisfiability proofs, and concrete infinite countermodel constructions in the compiled
source `main.tex` (`arXiv:2602.16324`) unconditionally under
standard Lean axioms.

The formalization covers:
1. **Unit equational rewriting and Herbrand semantics** (Sections 2–3, `main.tex:171-248`):
   Herbrand universe `FirstOrder.Language.Term Empty`, universally quantified equations and ground
   disequations (bridged to `FirstOrder.Language.Sentence`), single-hole ground contexts, total
   well-founded context-compatible ground term orderings, ordered ground rewriting (`Definition`
   `rewrite`, `main.tex:227-231`), directed rewriting for pre-ordered systems (Section 5,
   `main.tex:448-449`), and Birkhoff equational derivability.
2. **Normalisation and explicit equality Herbrand models** (Section 3, `main.tex:240-280`):
   existence and uniqueness of normal forms via `Cslib.Foundations.Relation.Confluence`
   (`Definition` `normalisation`, `main.tex:240-243`), computable well-founded normalisation,
   the quotient equality Herbrand model `HerbrandModel` via `FirstOrder.Language.quotientStructure`
   (`Mathlib.ModelTheory.Quotients`), isomorphism with the normal-form carrier model
   `NormalFormModel`, soundness for input equations and ground disequations, and uniqueness up to
   canonical `L`-isomorphism (`main.tex:277`).
3. **Lexicographic Path Ordering (LPO) and the commutative example** (Section 3,
   `main.tex:250-261`): general decidable LPO well-foundedness, irreflexivity, transitivity,
   totality, and context-compatibility, together with ground convergence of `f(x, y) ≈ f(y, x)`
   under `f ≻ b ≻ a` and exact verification of
   `⟦f(f(b, a), a)⟧ = ⟦f(f(a, b), a)⟧ = ⟦f(a, f(a, b))⟧ = f(a, f(a, b))`.
4. **ETP case studies and finite unsatisfiability** (Section 4 & Appendix A, `main.tex:282-423`,
   `main.tex:806-837`):
   - Motivating implications `(1)`–`(3)` (`eq:1`–`eq:3`): `2 × 2` integer matrix multiplication
     refuting associativity `→` commutativity, midpoint `(x + y) / 2` on `ℚ` refuting commutativity
     `→` associativity, and proof that constant operations are commutative.
   - Appendix A (`funsat`, `main.tex:806-837`): proof that `118 ∧ ¬274` admits no finite model,
     and the parallel proof for `477 ∧ ¬1426` (`main.tex:417`).
   - Case Study 2 (`main.tex:415-422`): LPO termination and Newman-lemma confluence of the
     single-rule saturation `y * (x * (y * (y * y))) → x`, yielding an explicit infinite
     countermodel `Countermodel477_1426` to `477 → 1426`.
   - Case Study 1 (`fig:rw`, `main.tex:367-414`): LPO termination (precedence
     `* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a`), full 22-critical-pair local confluence and
     Newman-lemma convergence of all 16 rules of Figure 1, verification of Equation `118` and all
     five auxiliary Vampire definitions `f₀, f₁, f₂, f₃, f₄`, normalisation of `((b * a) * b) * b`
     to `f₄ ≠ a`, and infinitude of `Countermodel118_274` refuting `118 → 274`.

Experimental benchmark counts from external ATP and certificate-checker runs (`Vampire`, `E`,
`Infinox`, `CSI`, `TTT2`, `CeTA`) reported in Sections 4–5 (`main.tex:307-332`, `main.tex:450-460`)
are empirical software measurements rather than mathematical theorems and are not formalized.

## Modules & Correspondence with `main.tex`

| Module | Source section / label (`main.tex`) | Key Lean declarations (`Papers.arxiv_2602_16324.*`) |
| :--- | :--- | :--- |
| `TermRewriting.lean` | §2–§3, Def. `rewrite` (`L227–231`), §5 (`L448–449`) | `GroundTerm`, `herbrandStructure`, `Equation`, `GroundDisequation`, `GroundContext`, `GroundTermOrdering`, `OrderedRewrite`, `DirectedRewrite`, `orderedRewrite_terminating`, `orderedRewrite_eq_directedRewrite_of_preordered`, `eqvGen_orderedRewrite_eq_groundEqStep`, `EqDerivable.sound_groundEqStep` |
| `ExplicitModel.lean` | §3, Def. `normalisation` (`L240–248`), Model (`L262–280`) | `normalise`, `computeNormalForm`, `computeNormalForm_eq_normalise`, `normalise_eq_iff_eqvGen`, `normalFormPrestructure`, `HerbrandModel`, `NormalFormModel`, `herbrandModelEquivNormalFormModel`, `explicit_countermodel_of_ordered_saturation`, `explicit_countermodel_of_directed_saturation`, `herbrandModelUniqueOfOrdered` |
| `LexPathOrder.lean` | §3, Example (`L250–261`) | `SymbolPrecedence`, `LpoGt`, `wellFounded_lpoLt`, `lpoGt_trans`, `lpoGt_total`, `lpoGt_contextCompat`, `lpoOrdering`, `decidableLpoGt`, `commRewrite_convergent`, `comm_example_step₁`, `comm_example_step₂`, `comm_example_normal`, `comm_example_normalise_chain`, `comm_example_model_sound_and_nontrivial` |
| `EquationalExamples.lean` | §4 `eq:1`–`eq:3` (`L288–299`), `477 → 1426` (`L415–422`), App. A `funsat` (`L806–837`) | `not_assoc_imp_comm`, `not_comm_imp_assoc`, `const_imp_comm`, `no_finite_countermodel_118_274`, `no_finite_model_118_not_274`, `no_finite_countermodel_477_1426`, `rules477_preordered`, `rules477_convergent`, `Countermodel477_1426`, `countermodel477_1426_satisfies_477`, `countermodel477_1426_not_1426`, `countermodel477_1426_infinite`, `not_imp_477_1426` |
| `Countermodel118_274.lean` | §4, Fig. 1 `fig:rw` (`L367–414`) | `fig1Lang`, `fig1Prec`, `fig1Rules`, `fig1Rules_preordered`, `fig1Rules_terminating`, `fig1Rules_convergent`, `Countermodel118_274`, `countermodel118_274_satisfies_118`, `countermodel118_274_vampire_defs`, `fig1_normalise_a_and_goal`, `countermodel118_274_not_274`, `countermodel118_274_infinite`, `not_imp_118_274` |

## Upstream Libraries Reused

- `Mathlib.ModelTheory.{Basic,Syntax,Semantics,Quotients}`: `FirstOrder.Language`, `Term`,
  `Term.subst`, `Term.realize`, `Sentence`, `Prestructure`, `quotientStructure`, `Equiv`.
- `Cslib.Foundations.Relation.{Defs,Basic,Termination,Confluence}`: `Relation.Terminating`,
  `Relation.Confluent`, `Relation.Convergent`, `Relation.LocallyConfluent`, `Relation.Normal`,
  `Relation.Terminating.of_le`, `Relation.confluent_iff_churchRosser`,
  `Relation.Convergent.unique_normal`, `Relation.LocallyConfluent.terminating_toConfluent`
  (Newman's lemma).

## Implementation Notes

- **Context-compatibility of ground term orderings (§3, `main.tex:215-216,244`)**: Following the
  standard definition of a ground reduction ordering in unfailing completion and superposition
  (Bachmair–Dershowitz–Plaisted 1989; Bachmair–Ganzinger 1994), `GroundTermOrdering` packages
  irreflexivity, transitivity, totality, well-foundedness, and context-compatibility
  (`u ≺ v → f(…, u, …) ≺ f(…, v, …)`), all of which are proved for the Lexicographic Path Ordering
  `lpoOrdering`.
