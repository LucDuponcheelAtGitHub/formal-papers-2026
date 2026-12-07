# LAP: Simple Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science (`arXiv:2607.08000`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, proof systems, derivation
checkers, propositional algorithms, and worked examples of Stephen F. Siegel and Yuxin Zhou,
*LAP: Simple Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science*
(`arXiv:2607.08000`, TEAL 2026).

All declarations live inside `namespace Papers.arxiv_2607_08000` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical
upstream carriers from `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *LAP: Simple Command-line Tools for Teaching Logic, Algorithms, and Proof in Computer Science*
- **Author(s)**: Stephen F. Siegel, Yuxin Zhou
- **Copyright**: Copyright © 2026 Stephen F. Siegel, Yuxin Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08000 (`arXiv:2607.08000v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper describes the educational Java command-line toolset LAP and presents a single
numbered formal definition (Definition 3.1), two natural deduction rule tables
(Figures 2 and 3), propositional normal-form and satisfiability algorithm specifications
(Sections 1–2), and worked propositional and first-order derivation and error-checking examples
(Section 2 and Section 3, Figures 4–7). Pure software-engineering and CLI-presentation aspects
(Java class hierarchy, JavaCC grammar files, terminal ANSI formatting, and directory layout in
Section 4) are outside the mathematical scope. Every formal mathematical definition, inference
rule, worked derivation, rule violation, and propositional algorithm specification in the compiled
TeX source is formalized together with its metatheoretic correctness theorems (soundness,
completeness, equisatisfiability, view correspondence, and checker soundness/completeness).

## Module Structure

- `Papers/arxiv_2607_08000.lean`: umbrella re-export module (`Papers.arxiv_2607_08000`).
- `Papers/arxiv_2607_08000/Propositional.lean`: LAP propositional syntax (`PLFormula`), Boolean
  and finite-set model semantics, bridge to `Cslib.Logic.PL.Proposition`, NNF/CNF/DNF conversions
  onto `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.DNF`, Tseytin's transformation (via
  `Cslib.Logic.PL.Proposition.tseitinCNF` and numbered `CNF ℕ`), DPLL (`satDPLL`, `validDPLL`,
  `equivDPLL` via `Cslib.Algorithms.Lean.DPLL.solve`) and brute-force (`satBrute` via
  `Cslib.Logic.PL.bitsAssignment`) decision procedures, and Sections 1–2 examples.
- `Papers/arxiv_2607_08000/PLNaturalDeduction.lean`: Definition 3.1 (`def:der`), Figure 2
  (`RULES_PL`), executable tree and linear derivation checkers, tree-to-linear view correspondence,
  soundness, Kalmár completeness, bidirectional equivalence with
  `Cslib.Logic.PL.NaturalDeduction` (`ND (CPL Atom)`), and Figure 6 (`badOr1.lap`) plus its repair.
- `Papers/arxiv_2607_08000/FOLSyntax.lean`: Section 3.1 named-variable first-order syntax over
  Mathlib's `FirstOrder.Language` (`FOLFormula`, reusing `FirstOrder.Language.Term` and
  `FirstOrder.Language.Structure`), free variables, syntactic substitution `φ[t/x]`, the
  side-condition predicate `IsFreeFor` ("`t` is free for `x` in `φ`"), coincidence and
  fundamental substitution lemmas, semantic agreement with Mathlib's
  `FirstOrder.Language.Formula.Realize`, and computable substitution extraction.
- `Papers/arxiv_2607_08000/FOLNaturalDeduction.lean`: Figure 3 (`RULES_FOL`), Definition 3.1 for
  `N_FOL`, executable tree and linear checkers, Tarski soundness, the Section 3.3 example
  (`∀x. P(x) ⊢ ∃y. P(y)`), Figures 4–5 (`quantifierdual.lap`, 7-node derivation of
  `∀x. ¬P(x) ⊢ ¬∃x. P(x)`), Figure 7 (`badEexists1.lap`, violation of `E∃` Side Condition 1 and
  semantic countermodel), and sharpness of Side Condition 2 (`IsFreeFor`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_08000` |
| :--- | :--- |
| §1, §2.2–2.3 PL syntax & NNF/CNF/DNF (`main.tex:153, 273-323`) | `PLFormula`, `PLFormula.toNNF`, `PLFormula.isNNF_toNNF`, `PLFormula.eval_toNNF`, `PLFormula.toCNF`, `PLFormula.eval_toCNF`, `PLFormula.toDNF`, `PLFormula.eval_toDNF` |
| §1, §2.3–2.5 Tseytin, DPLL, brute-force SAT, `valid`, `equiv` (`main.tex:200-213, 324-365`) | `PLFormula.tseytinCNF`, `PLFormula.satisfiable_tseytinCNF_iff`, `PLFormula.tseytinNumberedCNF`, `PLFormula.satisfiable_tseytinNumberedCNF_iff`, `PLFormula.satDPLL_eq_true_iff`, `PLFormula.validDPLL_eq_true_iff`, `PLFormula.equivDPLL_eq_true_iff`, `PLFormula.satBrute_eq_true_iff`, `PLFormula.satBrute_eq_satDPLL` |
| §1–2 Worked PL examples (`main.tex:209-210, 320-321, 332-359`) | `PLFormula.not_satisfiable_exampleIffContra`, `PLFormula.satDPLL_exampleIffContra`, `PLFormula.equiv_exampleCnf`, `PLFormula.evalSet_exampleDpllFormula`, `PLFormula.dpll_exampleDpllCNF` |
| Definition 3.1 `\label{def:der}` (`main.tex:413-429`) | `PLDerivationTree`, `PLDerivationTree.IsValid`, `PLDerivable`, `FOLDerivationTree`, `FOLDerivationTree.IsValid`, `FOLDerivable` |
| Figure 2 `\label{fig:pl:nat}` `RULES_PL` (`main.tex:431-476`) | `PLRule`, `PLRule.IsInstance`, `PLRule.checkInstance_eq_true_iff`, `PLDerivationTree.check_eq_true_iff`, `pl_soundness`, `pl_completeness`, `plDerivable_iff_cslib_cpl` |
| §3.3–3.5 Linear vs tree/tuple views (`main.tex:548-617, 690-696`) | `PLLinearStep`, `checkPLLinear`, `isValid_plLinearToTree`, `checkPLLinear_plTreeToLinear`, `FOLLinearStep`, `checkFOLLinear`, `isValid_folLinearToTree` |
| Figure 6 `badOr1.lap` (`main.tex:713-741`) | `badOr1Linear`, `badOr1_step3_violates_orI1`, `checkPLLinear_badOr1Linear`, `fixedOr1Linear`, `fixedOr1_valid` |
| §3.1 FOL syntax & Figure 3 `\label{fig:natfol:rules}` `RULES_FOL` (`main.tex:371-408, 484-517`) | `FOLFormula`, `FOLFormula.IsFreeFor`, `FOLFormula.realize_substVar`, `FOLFormula.realize_toMathlibFormula`, `FOLRule`, `FOLRule.IsInstance`, `FOLRule.checkInstance_eq_true_iff`, `FOLDerivationTree.check_eq_true_iff`, `fol_soundness` |
| §3.3 Valid FOL example (`main.tex:576-588`) | `exAllToExistsLinear`, `exAllToExistsTree`, `exAllToExists_valid` |
| Figures 4–5 `quantifierdual.lap` (`main.tex:620-688, 704`) | `quantifierDualTree`, `quantifierDual_valid` (including `nodeCount = 7`) |
| Figure 7 `badEexists1.lap` & side-condition sharpness (`main.tex:743-785`) | `badEexists1Tree`, `badEexists1_step3_violates_exE`, `check_badEexists1Tree`, `badEexists1_not_semanticallyValid`, `capture_violates_allE_and_soundness` |

## Upstream Carriers Reused

- `Mathlib.ModelTheory.Syntax` & `Mathlib.ModelTheory.Semantics`: `FirstOrder.Language`,
  `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`, `FirstOrder.Language.Formula`,
  `Term.realize`, `Term.subst`, `Formula.Realize`.
- `Cslib.Logics.Propositional.Defs`, `Cslib.Logics.Propositional.NaturalDeduction.Basic`,
  `Cslib.Logics.Propositional.NaturalDeduction.Lemmas`: `Cslib.Logic.PL.Proposition`, `CPL`,
  `NaturalDeduction.Derivation`, `NaturalDeduction.ND`, `byContra`.
- `CslibFrontier.Logics.Propositional.{Semantics,CNF,DNF,TseitinCNF,CNF.ModelCount}`:
  `Proposition.eval`, `CNF`, `DNF`, `CNF.negate`, `Proposition.tseitinCNF`, `bitsAssignment`.
- `CslibFrontier.Algorithms.Lean.DPLL`: `Cslib.Algorithms.Lean.DPLL.solve`, `isSat_solve_iff`,
  `solve_sat`.

## Implementation Notes

- **Explicit propositional negation, `⊤`, and `↔`**: Unlike `Cslib.Logic.PL.Proposition` (where
  `¬A` is defined as `A → ⊥`), LAP treats negation (`NotFormula.java`), `⊤`, and `↔` as distinct
  AST constructors so that NNF conversion and the distinct natural deduction rules `I¬`/`E¬`/`RAA`
  vs. `I→`/`E→` match LAP's syntax faithfully. `PLFormula.toProposition` and
  `PLFormula.ofProposition` connect `PLFormula` semantically and proof-theoretically to
  `Cslib.Logic.PL.Proposition` and `Cslib.Logic.PL.NaturalDeduction` (`plDerivable_iff_cslib_cpl`).
- **Context representation**: Sequent contexts `Γ` are modeled as `Finset`, matching LAP's
  order-independent context display across Figures 4, 6, and 7 (e.g., `main.tex:749` vs. `779`)
  and `Cslib.Logic.PL.NaturalDeduction.Ctx`.
- **Figure 3 quantifier side conditions**: The formalization keeps the exact side conditions stated
  in Figure 3 (`main.tex:489-512`), including requiring that the eigenvariable `y` does not occur
  free in `Γ` or `φ` (for `I∀`) and in `Γ`, `φ`, or `θ` (for `E∃`). This matches the source
  verbatim and is sound with respect to Tarski semantics (`fol_soundness`).
- **Computable `N_FOL` rule checking**: For the vacuous substitution case `x ∉ φ.freeVars` in `I∀`
  and `E∃`, completeness of the computable rule checker `FOLRule.checkInstance_eq_true_iff`
  assumes `[Infinite Var]` (satisfied by `String` identifiers in LAP) so that a fresh eigenvariable
  not free in `Γ`, `φ`, or `θ` always exists.
