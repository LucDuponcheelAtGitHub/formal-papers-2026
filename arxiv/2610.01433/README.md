# Closure Semantics for Weak Modal Logics: Completeness and Representations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.01433v2` in `namespace Papers.arxiv_2610_01433`.

## Formalization Notes

No mathematical statement discrepancies were found in the compiled source of Yuki Nishimura,
*Closure Semantics for Weak Modal Logics: Completeness and Representations* (`arXiv:2610.01433v2`,
`main.tex` through `\end{document}`). Every definition, lemma,
proposition, theorem, corollary, and counterexample holds as stated under standard Lean axioms.

### Formalization Design Notes

- **Primitive modal syntax for non-congruential logics**: Closure semantics evaluates $\Box \varphi$
  syntactically via membership $\varphi \in \mathrm{cl}(G(w))$ in order to capture weak modal logics
  that lack replacement of equivalents (`RE`), such as $\mathbf{ML}_0$ and $\mathbf{N}$. The type
  `Formula K` (`Defs.lean`) therefore matches the exact inductive grammar
  $\varphi ::= p \mid \top \mid \neg \varphi \mid \varphi \to \varphi \mid \Box \varphi$ of
  Definition 2.1 (`main.tex:118-124`), with $\bot, \land, \lor, \leftrightarrow, \Diamond$ defined
  as syntactic abbreviations, and connects to `ModalFormula K` via `Formula.toModalFormula`.
- **Arbitrary variable types and Zorn-based Lindenbaum extensions**: While Section 2 fixes a set
  $\mathbf{Prop}$ of propositional variables, the formalization is polymorphic over arbitrary
  variable types `K : Type u` (requiring `[Primcodable K]` only for Gödel coding and primitive
  recursiveness in Corollary 3.14, and `[Infinite K]` for the infinitely-many-variables valuation in
  Example 4.24 alongside the concrete countable witness on `Option ℕ`). Both restricted and full
  Lindenbaum lemmas (`OnePoint.lean`, `Logics.lean`) are proved via Zorn's lemma without assuming
  countability of `K`.
- **Universe-polymorphic semantic quantification**: Semantic validity and consequence over classes
  of frames or models (`IsValidUniv`, `EntailsOnClass`, `EntailsModUniv`,
  `logicOfClosureModelsUniv`, `logicOfNeighborhoodModelsUniv`, `logicOfFMTModelsUniv`,
  `logicOfKripkeModelsUniv`, `logicOfKRepModelsUniv`) quantify explicitly over world types
  `W : Type w`, with same-universe abbreviations (`w = u`) matching the canonical countermodels on
  `OnePointWorld` and `MCS K Λ`.

## Source & Attribution

- **Title**: *Closure Semantics for Weak Modal Logics: Completeness and Representations*
- **Author(s)**: Yuki Nishimura
- **Copyright**: Copyright © 2026 Yuki Nishimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01433 (`arXiv:2610.01433v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples in Sections 2–4
of `arXiv:2610.01433v2` (Section 1 is introductory motivation and related work; Section 5 outlines
open directions for future work without theorems) are formalized and proved in Lean 4 **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
pillars or unproven conjecture hypotheses.

Semantic structures interoperate with shared modal-logic and computability carriers:

- Neighborhood models (`NeighborhoodModel`) wrap `NeighborhoodFrame W` from
  `PaperLib.Logic.NeighborhoodModal.Defs` and bridge to `ModalFormula.NbhdSatisfies` /
  `ModalFormula.nbhdTruthSet` via `Formula.toModalFormula`.
- Fitting–Marek–Truszczyński (FMT) models (`FMTModel`) and Kripke models (`KripkeModel`) use
  `SetRel W W` and `SetRel.succ` from `PaperLib.Logic.Modal.Defs`, bridging Kripke satisfaction
  to `ModalFormula.Satisfies`.
- Primitive-recursive decidability (`primrecPred_logic`) uses `Primcodable`, `Primrec`, and
  `PrimrecPred` from `Mathlib.Computability.Primrec.Basic` and `Mathlib.Computability.Primrec.List`.

## Module Structure & Main Results

| Module | Paper Section | Principal Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2 (`main.tex:118-166`) | Primitive modal syntax `Formula K`, derived connectives, uniform substitution `Formula.subst`, classical tautologies `Formula.IsTautology`, `Formula.toModalFormula`, `ClosureFrame`, `ClosureModel`, `ClosureModel.Satisfies`, validity, and semantic consequence `Entails` |
| `Correspondence.lean` | Subsection 2.1 & Section 4 (`main.tex:167-252`, `588-595`) | Frame properties `(E), (G), (M), (C), (N), (K)`, frame correspondence (`ClosureFrame.correspondence`, Proposition 2.6), and model-level conditions `(E_M), (G_M)` (`ClosureModel.SatisfiesModelE`, `ClosureModel.SatisfiesModelG`) |
| `Logics.lean` | Section 3 (`main.tex:254-345`) | Weak modal logics `IsModalLogic`, `logic Λ`, local consequence `Derives Λ Γ φ`, soundness over `CF_Λ` (`soundness_closure_frame`, Theorem 3.3), incomparability of **E** and **N** (`logicE_logicN_incomparable`, Proposition 3.4), and Zorn-based Lindenbaum extensions |
| `OnePoint.lean` | Subsection 3.1 (`main.tex:314-471`) | Subformula closures `subSet`, `subBoxSet`, `subStarSet`, one-point closure `onePointCl` and singleton countermodel `onePointModel`, reflection/truth/correspondence lemmas (Lemmas 3.9–3.11), strong completeness (`completeness_onepoint`, Theorem 3.12), and the finite model property (`fmp_onepoint`, Corollary 3.13) for `Λ ⊆ {M, C, N, K}` |
| `PrimrecFormula.lean` | Subsection 3.1 (`main.tex:323-332`, `472-495`) | Explicit Cantor-pair Gödel coding (`Formula.instEncodable`, `Formula.instPrimcodable`) and primitive-recursive constructors, destructors, subformula lists, and finite powerset enumeration |
| `Decidability.lean` | Subsection 3.1 (`main.tex:472-503`) | Subformula-bounded closure equivalence (`mem_onePointCl_iff_mem_boundedCl`), finite-stage cardinality stabilization, verified Boolean decision procedure `decideLogicBool`, `decidable_logic`, and `primrecPred_logic` (`PrimrecPred (· ∈ logic Λ)` for `Λ ⊆ {M, C, N, K}`, Corollary 3.14) |
| `Canonical.lean` | Subsection 3.2 & Section 4 (`main.tex:504-609`) | Full canonical closure `fullCl` and canonical model `canonicalModel` over `MCS K Λ`, reflection/truth/correspondence lemmas (Lemmas 3.17–3.19), unrestricted strong completeness (`completeness_full`, `derives_iff_entailsMod`, Theorem 3.20), and equality of frame-condition and model-condition logics (`logicOfClosureModels_eq_logic`, Proposition 4.1) |
| `NeighborhoodFMT.lean` | Subsections 4.1–4.2 (`main.tex:614-839`) | Truth-preserving translations `nbhdToClosure` ($f_N$) and `closureToNbhd` ($g_N$) between neighborhood models and `(E_M)`-closure models (`neighborhood_closure_representation`, Theorem 4.10; `logicOfNeighborhoodModels_eq_logicOfClosureModels_EM`, Corollary 4.11), and `fmtToClosure` ($f_F$) and `closureToFMT` ($g_F$) between FMT models and `(G_M)`-closure models (`fmt_closure_representation`, Theorem 4.19; `logicOfFMTModels_eq_logicOfClosureModels_GM`, Corollary 4.20) |
| `Kripke.lean` | Subsection 4.3 (`main.tex:840-1081`) | Kripke representability `ClosureModel.SatisfiesKRep` and its characterizations, `(KRep) → (G_M) ∧ (K)` (Lemma 4.23), the cofinite countermodel on `ℕ` refuting `(G_M) ∧ (K) → (KRep)` (`gk_not_implies_krep`, Example 4.24), truth-preserving translations `kripkeToClosure` ($f_K$) and `closureToKripke` ($g_K$) (`kripke_closure_representation`, Theorem 4.30), and `Log(KM) = Log(CM_KRep) = Log(CM_GK) = L_GK = L_EMCN` (`kripke_closure_equivalence`, Corollary 4.31; `logicK_eq_logic_EMCN`) |
