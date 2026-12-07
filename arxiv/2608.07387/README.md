# Formalization of *Stalnaker's Logical Problem of Conditionals is Unsolvable* (`arXiv:2608.07387v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Free-variable relativization in the open-formula form of Corollary 3 and Theorem 1 (`nonaxiomatizability.tex:784-818`)**:
   In `arXiv:2608.07387v1`, Corollary 3 states that for any weakly Stalnakerian model $\mathcal{M}$ with $\mathcal{M}, w \Vdash \mathrm{AX}$, isomorphism $\sigma \colon \langle N_w/{\equiv}, <_w^* \rangle \cong \langle \omega, < \rangle$, variable assignment $g$ on $\omega$, and choice section $\rho \colon (N_w/{\equiv}) \to N_w$, every arithmetic formula $\alpha$ satisfies $\mathcal{N}, g \vDash \alpha \iff \mathcal{M}, w, \rho \circ \sigma^{-1} \circ g \Vdash \alpha^*$. For arbitrary (possibly open) formulas $\alpha$, this relies on evaluating $\alpha^*$ under an assignment $h = \rho \circ \sigma^{-1} \circ g$ whose image lies entirely in $N_w \subseteq d(w)$. In Theorem 1, the validity formulation $(\mathrm{AX} \to \alpha^*) \in \mathsf{L}(\mathcal{WS})$ quantifies over *all* variable assignments $h \colon \mathcal{V} \to D$ in arbitrary models satisfying $\mathrm{AX}$, including assignments mapping free variables of $\alpha^*$ to elements of $D \setminus N_w$. For closed sentences $\alpha$, `arithSentenceTrans α` has no free variables, so Theorem 1 holds verbatim (`models_nat_iff_mem_logicOf_weaklyStalnakerFrames`). For open formulas $\alpha$, universal validity requires explicitly guarding free variables of $\alpha^*$ with `NForm` (`relativizeFreeVars α (arithFormulaTrans α)`, formalized in `realize_forall_iff_mem_logicOf_weaklyStalnakerFrames`). Without this guard, the unguarded implication $\mathrm{AX} \to \alpha^*$ is refuted on the Stalnakerian universal-accessibility constant-domain model `extWrapAroundArithModel` (`D = Option ℕ`, $N_0 = \mathrm{some}(\mathbb{N}) \subsetneq D$) at `openEqSelfFormula` ($x_0 = x_0$): `forall_realize_openEqSelfFormula` holds in $\mathbb{N}$, whereas `not_mem_logicOf_stalnakerFrames_openEqSelfFormula` shows `axConj → arithFormulaTrans openEqSelfFormula ∉ logicOf stalnakerFrames`.

## Source & Attribution

- **Title**: *Stalnaker's logical problem of conditionals is unsolvable*
- **Author(s)**: Alexander W. Kocurek, James Walsh, Yale Weiss
- **Copyright**: Copyright © 2026 Alexander W. Kocurek, James Walsh, Yale Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07387 (`arXiv:2608.07387v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** definition, remark, lemma, theorem, and corollary compiled in `nonaxiomatizability.tex` (`arXiv:2608.07387v1`, up to `\end{document}`), formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

- The selection syntax, variable-domain set selection semantics, Gödel coding, syntactic decidability/primitive-recursiveness, and Hilbert calculus `CQ` live in `PaperLib.Logic.Modal.Conditional.*`.
- First-order arithmetic, its standard model `ℕ`, Gödel coding, non-RE truth, and Tarski undefinability live in `PaperLib.ModelTheory.Arithmetic.*`.
- All paper-specific results live inside `namespace Papers.arxiv_2608_07387` across six focused Lean 4 modules exported by `Papers.arxiv_2608_07387`.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_07387.lean` | Umbrella export | Publicly re-exports all six paper modules |
| `Papers/arxiv_2608_07387/SelectionSemantics.lean` | Section 2 (`sec:sem`) | Elementary Stalnakerian properties, rational monotonicity (`lem:rat`), WLA, proper inclusion $\mathcal{S} \subsetneq \mathcal{WS}$, selection-accessibility $R_f$, modal truth conditions, frame conversion (`lem:convert`), and $\mathsf{L}(\mathcal{WS}) = \mathsf{L}(\mathcal{S})$ (`cor:equiv`) |
| `Papers/arxiv_2608_07387/WorldAndDomainOrders.lean` | Section 3, Part 1 | Well-ordering $\preceq_w$ on $R_f(w)$ (`lem:world-order`), predicates $F, A, M$, abbreviations $N, <, \equiv$, unique world witness $\bar{a}$ (`lem:Nw`), order correspondence (`lem:order`), preorder/equivalence (`cor:preorder`), and quotient well-order on $N_w/\equiv_w$ (`lem:well-order`) |
| `Papers/arxiv_2608_07387/ArithmeticEncoding.lean` | Section 3, Part 2 | Abbreviations $Z, S$, axioms `(Ax1)`–`(Ax8)` (`axConj`), isomorphism `NwQuot hF w ≃o ℕ` (`lem:nat`), and semantic addition/multiplication characterization (Lemma 8) |
| `Papers/arxiv_2608_07387/StandardTranslation.lean` | Section 3, Part 3 | Standard translation $\alpha \mapsto \alpha^*$, Corollary 3 (`main-cor`), relativized open formulas, `openEqSelfFormula` boundary witness, and primitive-recursive code translation `arithCodeToCondCode` |
| `Papers/arxiv_2608_07387/ArithmeticModels.lean` | Section 3, Part 4 | Concrete weakly Stalnakerian (`stdArithModel`) and Stalnakerian (`geqAccArithModel`, `wrapAroundArithModel`, `extWrapAroundArithModel`) arithmetic selection models |
| `Papers/arxiv_2608_07387/Nonaxiomatizability.lean` | Section 3, Main Theorems | Theorem 1 (`main`), non-RE results for $\mathsf{L}(\mathcal{WS})$ and $\mathsf{L}(\mathcal{S})$ (`cor:wsnonax`, `cor:snonax`), non-arithmeticality, constant-domain / universal-accessibility / 3-predicate fragments (Remark 6), and frame incompleteness of `CQ` and its extensions (`cor:frameincomplete`) |
