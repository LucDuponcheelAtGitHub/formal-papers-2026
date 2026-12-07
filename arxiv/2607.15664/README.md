# Semantics for the minimal well-determined logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Gorbunov and Mikhail Rybakov, *Semantics for the minimal
well-determined logic* (`arXiv:2607.15664v1`, covering Sections 1–9 and Appendix A of
`main-v9-eng-arXiv.tex`).

## Formalization Notes

The notes below record a mathematical discrepancy in the compiled source preprint
(`main-v9-eng-arXiv.tex`, `arXiv:2607.15664v1` / `arXiv:2607.15664v1`)
and its formal counterexample and repair in `Papers.arxiv_2607_15664`.

### 1. Section 3 (`sec:3`): `(WD)` alone does not imply `(B2)`

- **Source location**: `main-v9-eng-arXiv.tex`, Section 3
  (`sec:3`, discussion immediately following `eq:WD`, lines 543–558).
- **Description**:
  To deduce `(B2)` ($C(\alpha \wedge \beta) = C(\alpha, \beta)$) from `(WD)`
  ($[\Gamma \to \alpha]^\wedge \subseteq C(\varnothing) \iff \alpha \in C(\Gamma)$ for every
  nonempty finite $\Gamma$), the source asserts that
  $\{\alpha, \beta\}^\ast_\wedge = \{\alpha \wedge \beta\}^\ast_\wedge$ and rewrites
  $\gamma \in C(\alpha, \beta)$ directly to
  $\{\alpha \wedge \beta \to \gamma\} \subseteq C(\varnothing)$. Under the paper's definition of
  $\Gamma^\ast_\wedge$ as all tree-shaped conjunctions built from formulas in $\Gamma$
  (`Papers.arxiv_2607_15664.BuildsConj`), $\{\alpha, \beta\}^\ast_\wedge$ contains conjunctions of
  both orders (in particular $\beta \wedge \alpha$), whereas $\{\alpha \wedge \beta\}^\ast_\wedge$
  contains only conjunctions formed from copies of $\alpha \wedge \beta$ (and hence does not contain
  $\beta \wedge \alpha$ when $\alpha, \beta$ are distinct variables). Consequently, `(WD)` alone
  does not force `(B2)` or `(C2)` even for a standard, consistent consequence operation $C$.
- **Lean counterexample**:
  Formalized on genuine conjunctive-implicative syntax `WFormula ℕ` and standard consequence
  operators `ClosureOperator (Set (WFormula ℕ))` in `Papers/arxiv_2607_15664/Counterexample.lean`:
  - `Papers.arxiv_2607_15664.buildsConj_pair_ne_singleton_and`: proves
    `BuildsConj {var 0, var 1} ((var 1).and (var 0))` and
    `¬ BuildsConj {(var 0).and (var 1)} ((var 1).and (var 0))`.
  - `Papers.arxiv_2607_15664.wdCounterexOp`: defines the standard consistent closure operator
    $C(X) = \mathrm{counterexLSet} \cup \bigcup_{\varphi \in X} \mathrm{conjSubtrees}(\varphi)$,
    satisfying `wdCounterexOp_isStandard` (structurality `(A4)` and finitariness `(A5)`),
    `wdCounterexOp_isConsistent` ($C(\varnothing) \neq \mathrm{Form}$), and
    `wdCounterexOp_satisfiesWD` (condition `(WD)` for every nonempty finite $\Gamma$), while
    `wdCounterexOp_not_b2` proves
    `wdCounterexOp {(var 0).and (var 1)} ≠ wdCounterexOp {var 0, var 1}` and
    `wdCounterexOp_empty_not_c2` proves
    `(var 0).imp ((var 0).and (var 0)) ∉ wdCounterexOp ∅`.
- **Formalized statement**:
  - The converse implication `(B1) ∧ (B2) → (WD)` holds unconditionally for any closure operator
    (`Papers.arxiv_2607_15664.IsWellDeterminedB12.satisfiesWD` in
    `Papers/arxiv_2607_15664/Consequence.lean`).
  - Whenever $L = C(\varnothing)$ satisfies conditions `(C1)`–`(C3)` (which holds for every
    well-determined logic under `(B1)`–`(B2)` by `Papers.arxiv_2607_15664.IsDeductive.isC1C2C3`),
    the equivalence `Papers.arxiv_2607_15664.isDeductive_iff_isC1C2C3` and
    `Papers.arxiv_2607_15664.buildsConj_imp_mem_of_isDeductive` in
    `Papers/arxiv_2607_15664/DeductiveCriterion.lean` hold in full without appealing to `(WD) → (B2)`.

## Source & Attribution

- **Title**: *Semantics for the minimal well-determined logic*
- **Author(s)**: Igor Gorbunov, Mikhail Rybakov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.15664 (`arXiv:2607.15664v1` / `arXiv:2607.15664v1`); arXiv math.LO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration in `Papers.arxiv_2607_15664` (and the companion complexity module
  `PaperLib.Computability.Complexity.CoNP`) depends only on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with no megatheorems.
- Complexity results for classical and minimal well-determined tautologies (`InP`, `InCoNP`,
  `IsCoNPComplete`, `PolyTimeManyOneReducible`) use the prefix-free postfix unary bit-string
  encoding `Papers.arxiv_2607_15664.encodeWFormula` and the multi-stack Turing machine complexity
  framework in `PaperLib.Computability.Complexity`.
- The negative polynomial-time many-one non-reducibility statement
  `Papers.arxiv_2607_15664.not_polyTimeManyOneReducible_classicalTautologies_logicW` in
  `Papers/arxiv_2607_15664/Fragments.lean` explicitly assumes the negated $\mathrm{P} = \mathrm{NP}$
  conjecture `¬ Computability.PEqNP` (defined in `PaperLib.Computability.MaxKCover.Basic`) as a
  hypothesis `(hPNeNP : ¬ PEqNP)`, matching the conditional statement in Section 9 (`sec:8`) of the
  paper.
- One compiled-source statement discrepancy regarding `(WD)` vs `(B2)` in Section 3 (`sec:3`) is
  documented with a formal counterexample and repaired characterization in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module |
|:--- |:--- |:--- |
| Sections 2, 4, 5, 9 (`sec:2`, `sec:4`, `sec:before:5`, `sec:8`) | Conjunctive-implicative syntax `WFormula`, substitutions, classical Boolean evaluation `ClassicalTautologies`, elementary conjuncts `WFormula.elemConj`, multiple conjunctions `BuildsConj` / `bigConj`, derivability relations `DerivesW`, `DerivesW'`, `DerivesWPlusMP` | `Papers/arxiv_2607_15664/Defs.lean` |
| Sections 2–3 & Appendix A (`sec:2`–`sec:3`, `2:IG`) | Standard consequence operators via `ClosureOperator`, equivalence with binary consequence relations, `(B1)`–`(B2)` well-determinedness, `(WD)`, deductive sets, `(C1)`–`(C3)`, extended consequence `extConsequence` | `Papers/arxiv_2607_15664/Consequence.lean` |
| Section 3 (`sec:3`, `eq:WD`) | Counterexample `wdCounterexOp` showing `(WD)` alone does not force `(B2)` or `(C2)` on a standard consistent consequence operation | `Papers/arxiv_2607_15664/Counterexample.lean` |
| Section 4 & Appendix A (`sec:4`, `1:IG`) | Basic properties of `DerivesW` and `DerivesW'`, conjunction laws $\mathcal{B}$, multiple-conjunction rules | `Papers/arxiv_2607_15664/Calculi.lean` |
| Section 3 & Appendix A (`sec:3`, `l1`, `prop:dedset:C1-C3`, `3:IG`, `4:IG`) | Equivalence of deductiveness and `(C1)`–`(C3)`, uniqueness of well-determined consequence operations, minimal well-determined logic `minimalWDOp` | `Papers/arxiv_2607_15664/DeductiveCriterion.lean` |
| Sections 4–5 (`sec:4`, `sec:before:5`, `l3`, `l4a`, `l2`, `l4`, `lem:V:consistent`, `cor:lem4`, `l5`, `c1`, `t1`, `t2`, `t2:IG`, `t3:IG`) | Elementary-conjunct characterization of implication in `logicW'`, `(MP)`-elimination `logicW'_eq_logicW`, consistency of $W$, characterizations of the theories of $W$ | `Papers/arxiv_2607_15664/Axiomatization.lean` |
| Section 6 (`sec:5`, `lem:bwedge`, `t4`, `c3`, `prop:diff`) | Frege relation `fregeRel`, quotient meet-semilattice with top `WQuot`, order characterization, non-congruence of `→`, infinitude of implication classes | `Papers/arxiv_2607_15664/FregeQuotient.lean` |
| Section 7 (`sec:6`, `lem:for:t5`, `t5`, `t6a`) | $W$-matrix semantics over meet-semilattices with top via partial implications `wPartialImp`, soundness, completeness | `Papers/arxiv_2607_15664/Semantics.lean` |
| Section 9 (`sec:8`, lines 1512–1563) | Prefix-free postfix unary encoding `encodeWFormula` and $\mathrm{coNP}$-completeness of `ClassicalTautologies ℕ` | `Papers/arxiv_2607_15664/ClassicalComplexity.lean` |
| Section 8 (`sec:7`, `alg:W`, `eq:W:IsWT`, `th:W:decidability`) | Recursive decision procedure `isWTautology`, soundness/completeness `mem_logicW_iff_isWTautology`, `instDecidableMemLogicW` | `Papers/arxiv_2607_15664/Decidability.lean` |
| Section 8 (`sec:7`, `alg:WR`, `th:W:p:decidability`) | Bottom-up postfix dynamic programming proving `computableInPolyTime_isWTautology`, `tm2Computable_isWTautology`, and `inP_logicW` | `Papers/arxiv_2607_15664/PolyTimeDecidability.lean` |
| Section 9 (`sec:8`, lines 1505–1511, 1565–1588) | Extension $W + (\mathit{MP})$ (`wPlusMPOp`), conditional non-reducibility under `¬ PEqNP`, finite-variable fragments `ClassicalFragment`, `WFragment`, `OneVarFragment` | `Papers/arxiv_2607_15664/Fragments.lean` |
| Umbrella export | Re-exports all 12 submodules under `Papers.arxiv_2607_15664` | `Papers/arxiv_2607_15664.lean` |
