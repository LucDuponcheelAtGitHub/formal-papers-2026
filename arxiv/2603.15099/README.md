# Completeness of Relational Algebra via Cylindric Algebra (`arXiv:2603.15099v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Laštovička, *Completeness of Relational Algebra via Cylindric Algebra*
(`arXiv:2603.15099v1`). Every definition, lemma, and theorem of the compiled paper is formalized in
`namespace Papers.arxiv_2603_15099` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axiom pillars or conditional conjecture hypotheses.

## Formalization Notes

Source paper: Jan Laštovička, *Completeness of Relational Algebra via Cylindric Algebra*,
`arXiv:2603.15099v1` (`text.tex`).

All five items below record mathematical statement or recursive-definition discrepancies in the
compiled source under the paper's standing assumptions (finite signature `R`, finite linearly
ordered variable set `X` with at least `3 * δ(r)` variables per relation symbol `r`, and finite
non-empty database domains `M`). Machine-checked counterexamples on genuine carriers are proved in
`Papers/arxiv-2603.15099/ErrataCounterexamples.lean`.

### 1. Missing disjointness guard in Rule 8 of `expr(φ)` (`text.tex:303`, Lemma `lem:norm_form` at `text.tex:307–309`)

- **Compiled source statement**: Rule 8 (`text.tex:303`) defines
  `expr((∃x)(φ₁ ∧ (x ≈ y))) = ρ_{y ← x}(expr(φ₁))` without requiring `x ∈ FV(φ₁)` and `y ∉ FV(φ₁)`,
  and Lemma `lem:norm_form` (`text.tex:307–309`) asserts that every normalized formula `φ` is
  semantically equivalent to `expr(φ)`.
- **Note**: Relational renaming `ρ_{y ← x}(E)` is defined only when `x ∈ S(E)` and
  `y ∉ S(E)` (`text.tex:192, 234`). For a binary scheme atom `r(x₀, x₁) ∈ F`, the formula
  `φ = (∃x₀)(r(x₀, x₁) ∧ (x₀ ≈ x₁))` is normalized by Rules 2, 3, and 6 (`text.tex:288–292`), yet
  `x₁ ∈ {x₀, x₁} = S(expr(r(x₀, x₁)))`, so `ρ_{x₁ ← x₀}(r)` is not a well-formed relational
  expression; moreover, applying the raw piecewise tuple-renaming map (`text.tex:198–202`) on
  `M = {0, 1}` with `r^M = {(0, 1)}` yields a non-empty relation whereas `‖φ‖_M = ∅`.
- **Formalization**: In `normToRelExpr` (`Papers/arxiv-2603.15099/SemanticEquiv.lean`), Rule 8
  applies `ρ_{y ← x}(expr(φ₁))` when `φ₁` is normalized with `x ∈ FV(φ₁)` and `y ∉ FV(φ₁)`, and
  otherwise falls through to Rule 9 (`π_{FV(φ') \ {x}}(expr(φ'))` on the normalized subformula
  `φ' = φ₁ ∧ (x ≈ y)`). With this guard, `normToRelExpr` is well-formed and semantically equivalent
  to `φ` for every normalized formula `φ` (`semEquivFormula_normToRelExpr`).

### 2. Missing free-variable scheme bound in Theorem `thm:dom_idep` (`text.tex:273–276, 402–407`)

- **Compiled source statement**: Semantic equivalence between a relational expression `E` and a
  formula `φ` (`text.tex:273–276`) requires `ε(‖E‖_M) = ‖φ‖_M` for every database `M` without
  constraining `FV(φ)` relative to `S(E)`, and Theorem `thm:dom_idep` (`text.tex:402–404`) states
  that every formula semantically equivalent to a relational expression is domain independent
  (`π_{FV(φ)}(‖φ‖_{M₁}) = π_{FV(φ)}(‖φ‖_{M₂})` whenever `M₁` and `M₂` differ only in domains).
- **Note**: Take `E = DEE` (`S(DEE) = ∅`) and `φ = (x₀ ≈ x₀)` (`FV(φ) = {x₀}`). In every
  database `M`, `ε(‖DEE‖_M) = M^X = D_{x₀ x₀} = ‖x₀ ≈ x₀‖_M`, so `DEE` is semantically equivalent
  to `x₀ ≈ x₀` under `text.tex:273–276`. However, on databases `M₁` with domain `{0}` and `M₂` with
  domain `{0, 1}` and empty relations, `π_{{x₀}}(‖x₀ ≈ x₀‖_{M₁})` has cardinality `1` while
  `π_{{x₀}}(‖x₀ ≈ x₀‖_{M₂})` has cardinality `2`, so `x₀ ≈ x₀` is not domain independent. (In the
  proof at `text.tex:406`, the embedding `ε` itself depends on the ambient domain `M`.)
- **Formalization**: `RelExpr.isDomainIndependent_of_semEquivFormula`
  (`Papers/arxiv-2603.15099/SemanticEquiv.lean`) includes the natural scheme condition
  `FV(φ) ⊆ S(E)`. Every constructive translation in the paper (`toFormula`, `normToRelExpr`, and
  `allowedToRelExpr`) satisfies the exact equality `S(E) = FV(φ)`, so the concluding theorem that
  every allowed formula is domain independent (`Formula.isDomainIndependent_of_isAllowed`) holds
  unconditionally without extra hypotheses.

### 3. Normalized-form and free-variable invariants of `gen(φ)` (`text.tex:647, 650, 656, 661, 665`)

- **Compiled source statement**: Section 6 (`text.tex:647, 665, 786, 806`) states that `gen(φ)` and
  `cogen(φ)` are normalized formulas satisfying `FV(gen(φ)) = gen₀(φ)` and
  `FV(cogen(φ)) = cogen₀(φ)`, defining `gen(r(x₁,…,xₙ)) = r(x₁,…,xₙ)` (`text.tex:650`) and
  `gen(φ₁ ∧ φ₂) = gen(φ₁) ∧ gen(φ₂) ∧ (φ₁ ≈_∧ φ₂)` where `φ₁ ≈_∧ φ₂` conjoins a minimal
  representation of `Eq(eq(φ₁ ∧ φ₂) \ eq(gen(φ₁) ∧ gen(φ₂)))` over all of `X` (`text.tex:656, 661`).
- **Note**:
  1. Under Rule 2 of normalized formulas (`text.tex:288`), only database-scheme atoms `χ ∈ F` are
     normalized; for binary `r(x₀, x₁) ∈ F`, the atom `r(x₀, x₀)` is not in `F`, so
     `gen(r(x₀, x₀)) = r(x₀, x₀)` is not normalized (and is copied into `norm` via Rule 2 at
     `text.tex:789`).
  2. For `φ = (x₀ ≈ x₁) ∧ 1` with `x₀ ≠ x₁`, `gen₀(φ) = cl_E(∅ ∪ ∅) = ∅`, whereas the unrestricted
     minimal representation yields `gen(φ) = (1 ∧ 1) ∧ (x₀ ≈ x₁)`, which has
     `FV(gen(φ)) = {x₀, x₁} ≠ ∅ = gen₀(φ)` and violates Rule 3 of normalized formulas
     (`x₀ ∉ FV(1 ∧ 1) = ∅`, `text.tex:289`).
- **Formalization**: In `Papers/arxiv-2603.15099/Generators.lean`, `Formula.gen` maps relational
  atoms `r(args)` to `sch.renameAtom r args` (`r(y₁/x₁,…,yₙ/xₙ)`) and restricts attached equality
  pairs in `gen(φ₁ ∧ φ₂)` (and dual `cogen(φ₁ ∨ φ₂)`) to equivalence classes meeting
  `G = FV(gen(φ₁)) ∪ FV(gen(φ₂))`, rooting each equality `(r_y ≈ y)` at a canonical representative
  `r_y ∈ G`. This preserves `IsNormalized` and the exact identities `FV(gen(φ)) = gen₀(φ)` and
  `FV(cogen(φ)) = cogen₀(φ)` for all formulas `φ`, as well as Lemma `lem:pos_neg_cogen_gen` and
  Theorem `thm:gen`.

### 4. Missing `1` clause in `norm` and top-level negated allowed sentences (`text.tex:786–806, 1073–1078`)

- **Compiled source statement**: The recursive definition of `norm(φ, ψ)` (`text.tex:788–805`) omits
  the atomic tautology case `φ = 1`, and `text.tex:806, 1077` states that `norm(φ, ψ)` — in
  particular `norm(φ, gen(φ))` for any allowed formula `φ` — is in normalized form so Lemma
  `lem:norm_form` (`expr`) applies directly.
- **Note**: For a unary scheme atom `r(x₀) ∈ F`, the negative sentence
  `φ = ¬(∃x₀) r(x₀)` satisfies `FV(φ) = ∅ = gen₀(φ)` and its sole existential subformula
  `(∃x₀) r(x₀)` satisfies `x₀ ∈ {x₀} = gen₀(r(x₀))`, so `φ` is allowed (`text.tex:640`). However,
  `norm(φ, gen(φ))` has top-level negation `¬(...)` by Rule 3 (`text.tex:790`), whereas none of the
  six inductive rules of normalized formulas (`text.tex:286–293`) produces a formula with top-level
  connective `¬`.
- **Formalization**: In `Papers/arxiv-2603.15099/Normalization.lean`, `Formula.norm` includes
  `.verum => .verum`, `Formula.rawNormalisation` records `norm(φ, gen(φ))`, and
  `Formula.normalisation` wraps a top-level negated sentence `¬β` (`FV(β) = ∅ = FV(1)`) as
  `1 ∧ ¬β`, which is normalized by Rule 4 (`text.tex:290`) and semantically equivalent to both
  `rawNormalisation` and `φ`.

### 5. Missing quantifier-safety hypothesis in `norm` polarity and Lemmas `lem:eq_coeq_norm`, `lem:norm_eq_wedge`, and `lem:norm1` (`text.tex:849, 852–854, 881–898`)

- **Compiled source statement**: Paragraph `text.tex:849` states for arbitrary `(φ, ψ)` that
  `norm(φ, ψ)` is positive iff not negated and that `φ` is positive iff `norm(φ, ψ)` is positive,
  and Lemmas `lem:eq_coeq_norm` (`text.tex:852–854`), `lem:norm_eq_wedge` (`text.tex:881–883`), and
  `lem:norm1` (`text.tex:893–898`) are stated without assuming the subformula quantifier condition
  of allowed formulas (`x ∈ gen₀(χ)` for every `(∃x)χ` in `φ`).
- **Note**: For the non-quantifier-safe existential `(∃x₃)¬(x₀ ≈ x₁)`, `(∃x₃)¬(x₀ ≈ x₁)` is
  negative (`text.tex:496`), yet Rule 5 (`text.tex:803`) produces `(∃x₃)norm(...)`, which is not
  negated (`isNegated = false`). Consequently, for ternary scheme atoms
  `t(x₀, x₁, x₂), s(x₀, x₁, x₂) ∈ F`, normalized guide `ψ = s(x₀, x₁, x₂)`, and conjunction
  `φ = t(x₀, x₁, x₂) ∧ ¬(∃x₃)¬(x₀ ≈ x₁)` (`FV(φ) = {x₀, x₁, x₂} = FV(ψ)`), on `M = {0, 1}` with
  `t^M = {(0, 1, 0)}` and `s^M = ∅`, the valuation `v = (0, 1, 0, …)` lies in `‖norm(φ, ψ)‖_M` while
  `v(x₀) ≠ v(x₁)`, simultaneously refuting `(x₀, x₁) ∈ eq(norm(φ, ψ))` (`lem:eq_coeq_norm`),
  `‖norm(φ₁ ∧ φ₂, ψ)‖_M ⊆ ‖φ₁ ≈_∧ φ₂‖_M` (`lem:norm_eq_wedge`), and
  `‖norm(φ, ψ)‖_M ⊆ ‖gen(φ)‖_M` (`lem:norm1`) (`errata_counterexample_norm_quantifier_safe`).
- **Formalization**: In `Papers/arxiv-2603.15099/Normalization.lean`, `Formula.isNegated_norm_eq`,
  `Formula.eqRel_le_norm`, `Formula.coeqRel_le_norm`, `Formula.eval_norm_and_subset_eqWedge`,
  `Formula.eval_norm_subset_gen`, and `Formula.compl_eval_norm_subset_cogen` carry the hereditary
  subformula guard `φ.IsQuantifierSafe` (automatically satisfied by every allowed formula), so
  Lemma `lem:norm2` (`Formula.eval_norm_inter`), Theorem `thm:norm3`
  (`Formula.semEquiv_rawNormalisation`, `Formula.semEquiv_normalisation`), and the main domain
  independence and completeness theorems on allowed formulas hold with no additional hypotheses.

## Source & Attribution

- **Title**: *Completeness of Relational Algebra via Cylindric Algebra*
- **Author(s)**: Jan Laštovička
- **Copyright**: Copyright © 2026 Jan Laštovička (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15099 (`arXiv:2603.15099v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

The formalization builds on `CylindricBooleanAlgebra` and `setCylindricBooleanAlgebra` from
`PaperLib.Topology.Spectral.QuantifierAlgebra` together with `Mathlib` finite sets, linear
orders, and equivalence closures (`Relation.EqvGen`). All declarations reside in
`Papers/arxiv-2603.15099/` and are re-exported by `Papers/arxiv-2603.15099.lean`:

| Module | Paper sections | Main formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.15099/SyntaxSemantics.lean` | Sections 2–3 | First-order syntax (`Formula`) and `FV` (`Formula.fv`), set-valued valuation semantics (`DBStructure`, `Formula.eval`), coordinate cylindrifications and diagonals (`cylOp`, `diagSet`, `cylOpSet`), Lemma `lem:Cx_overline`, `CylindricBooleanAlgebra` instance `valCylindricAlgebra`, relational operators (`relJoin`, `relProj`, `relSelectEq`, `relRename`), Imieliński–Lipski embedding `imliEmbed` and Theorem `thm:imli`, database schemes and relational expressions (`DBScheme`, `RelExpr`), and finite-domain databases (`Database`, `DifferOnlyInDomains`, `activeDomain`). |
| `Papers/arxiv-2603.15099/SemanticEquiv.lean` | Section 4 | Semantic equivalence (`Formula.SemEquiv`, `RelExpr.SemEquiv`, `RelExpr.SemEquivFormula`), `RelExpr.toFormula` (`RelExpr.exists_semEquivFormula`), normalized formulas (`Formula.IsNormalized`) and translation `normToRelExpr` (`lem:norm_form`), fresh-variable atom renaming (`Formula.relSubstFresh`, `DBScheme.renameAtom`, `lem:rename`), domain independence (`Formula.IsDomainIndependent`, `lem:expr_independent`, `thm:dom_idep`), and active-domain completeness (`Formula.exists_semEquivFormula_of_isDomainIndependent`). |
| `Papers/arxiv-2603.15099/AllowedFormulas.lean` | Section 5 | Syntactic variable equality and coequality (`Formula.eqRel`, `Formula.coeqRel`) and Lemma `lem:eq_coeq`, positive/negative polarity (`Formula.IsPositive`, `Formula.IsNegative`, `lem:pos_neg_coeq_eq`), equivalence closure `equivClosureSet`, `Formula.gen₀` and `Formula.cogen₀`, Lemmas `lem:cap_project`, `lem:cap_dom`, `lem:eq_dom`, active-domain containment (`Formula.valProj_gen₀_subset_activeDomain`, `Formula.valProj_cogen₀_compl_subset_activeDomain`), and allowed formulas (`Formula.IsQuantifierSafe`, `Formula.IsAllowed`). |
| `Papers/arxiv-2603.15099/Generators.lean` | Section 6 (lines 643–783) | Derived connective `Formula.orStar`, generator and cogenerator formulas (`Formula.gen`, `Formula.cogen`, `Formula.eqWedge`), Lemma `lem:pos_neg_cogen_gen`, Theorem `thm:gen`, formula complement (`Formula.complement`), and free-variable alignment (`Formula.align`, `lem:align`). |
| `Papers/arxiv-2603.15099/Normalization.lean` | Section 6 (lines 785–1079) | Recursive normalization (`Formula.norm`, `Formula.rawNormalisation`, `Formula.normalisation`), Lemmas `lem:eq_coeq_norm`, `lem:norm_eq_wedge`, `lem:norm1`, `lem:norm2`, Theorem `thm:norm3` (`Formula.semEquiv_rawNormalisation`, `Formula.semEquiv_normalisation`), constructive translation `Formula.allowedToRelExpr`, domain independence of allowed formulas (`Formula.isDomainIndependent_of_isAllowed`), two-way equivalence between allowed formulas and well-formed relational expressions, and relational-division instantiation. |
| `Papers/arxiv-2603.15099/ErrataCounterexamples.lean` | Companion notes | Compiling counterexamples on finite non-empty databases for the five statement discrepancies documented in `## Formalization Notes`. |

## Statement Notes

Five recursive-clause and side-condition discrepancies in `arXiv:2603.15099v1` (unguarded Rule 8 of
`expr`, missing `FV(φ) ⊆ S(E)` guard in Theorem `thm:dom_idep`, normalized-form and `FV` invariants
of `gen`, top-level negated allowed sentences in `norm`, and quantifier safety in `norm` polarity
and Lemmas `lem:eq_coeq_norm`/`lem:norm_eq_wedge`/`lem:norm1`) together with their repairs and
compiling counterexamples are documented in `## Formalization Notes`.
