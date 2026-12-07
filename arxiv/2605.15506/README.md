# Understanding CDCL Solvers via Scalability Studies and Proofdoors (`arXiv:2605.15506`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the formal definitions, propositions, lemmas, and theorems from
*Understanding CDCL Solvers via Scalability Studies and Proofdoors* (`arXiv:2605.15506`) by
Shimin Zhang, Yechuan Xia, Chunxiao Li, Jianwen Li, Moshe Y. Vardi, and Vijay Ganesh, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This package formalizes all formal mathematical definitions and results in Section 3 and
Appendix C of `arXiv:2605.15506` on canonical propositional logic and graph-decomposition carriers
from `CslibFrontier` (`Cslib.Logic.PL.{Literal, Clause, CNF}`, `CNF.unitPropagate`,
`CNF.Derives`, `CNF.IsInterpolant`) and `PaperLib` (`SimpleGraph.HasPathwidthLe`).

- **Proved faithfully**: Propositional semantic and CNF interpolants, Proposition 3.1
  (`prop:strongest-weakest-interpolant`), Davis--Putnam variable elimination soundness and
  equivalence $I_s \equiv \exists L_A.\, A$, proofdoor decompositions (`def:proofdoordecomp`),
  bounded and small proofdoors (`def:proofdoors`, `def:smallpfd`) with genuine bipartite
  clause-variable incidence pathwidth, strongest proofdoors (`def:strongest-proofdoor`), clause
  and proofdoor absorption (`def:clause-absorption`, `def:proofdoor-absorption`), and
  Lemma `lem:subsumption` (subsumption preserves absorption).
- **Formally refuted (see `## Formalization Notes`)**: The literal
  statements of Appendix C Lemma `lem:dp-completeness` (`main.tex:942-946`), Theorem
  `thm:absorption-main` (`main.tex:932-936`), and the accompanying Remark (`main.tex:1015-1022`)
  do not hold as stated for Davis--Putnam elimination of $L_A$ alone; we commit constructive
  counterexamples and direct disproofs under standard Lean axioms, together with the sharp
  mathematical repair replacing DP elimination of $L_A$ by resolution / prime-implicate closure
  over the shared variables $V_s$.
- **Out of scope**: Empirical HWMCC / CaDiCaL / iZ3 scaling experiments, regression fits, and
  heatmaps in Sections 4--5 and Appendix A are computational experiments rather than formal
  mathematical theorems.

## Source & Attribution

- **Title**: *Understanding CDCL Solvers via Scalability Studies and Proofdoors*
- **Author(s)**: Shimin Zhang, Yechuan Xia, Chunxiao Li, Jianwen Li, Moshe Y. Vardi, Vijay Ganesh
- **Copyright**: Copyright © 2026 Shimin Zhang, Yechuan Xia, Chunxiao Li, Jianwen Li, Moshe Y. Vardi, Vijay Ganesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15506 (`arXiv:2605.15506`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Statement discrepancy in Appendix C (`lem:dp-completeness`, `main.tex:942-946`;
   `thm:absorption-main`, `main.tex:932-936`; Remark, `main.tex:1015-1022`; `arXiv:2605.15506`)**:
   Eliminating only the local variables $L_A = \mathrm{Var}(A) \setminus \mathrm{Var}(B)$ from $A$
   by Davis--Putnam resolution produces a CNF $I_s$ over $V_s$ that is semantically equivalent to
   $\exists L_A.\, A$ (`eval_dpStrongestInterpolant_iff`), but it does *not* in general close
   $I_s$ under resolution over the shared variables $V_s$. Consequently, $I_s$ need not contain
   clauses subsuming every $V_s$-implicate of $A$, and absorbing $I_s$ does not guarantee
   absorbing every CNF interpolant of $(A, B)$.

   On `Fin 4` (`0 = x`, `1 = y`, `2 = z`, `3 = w`), consider the individually satisfiable,
   non-tautological, duplicate-free CNFs (`ceA`, `ceB`), whose joint standing and local
   hypotheses of Appendix C are verified under standard Lean axioms by
   `Papers.arxiv_2605_15506.standing_hypotheses_nonvacuity`:
   - $A = \{(x \vee y \vee z),\; (x \vee y \vee \neg z),\; (x \vee \neg y)\}$ with
     $L_A = \{z\}$,
   - $B = \{(\neg x \vee y \vee w),\; (\neg x \vee y \vee \neg w),\; (\neg x \vee \neg y)\}$ with
     $L_B = \{w\}$ and $V_s = \{x, y\}$.

   Then $A \wedge B$ is unsatisfiable, and eliminating $L_A = \{z\}$ by Davis--Putnam resolution
   yields $I_s = \{(x \vee \neg y),\; (x \vee y)\}$ (holding for every elimination order of $L_A$,
   and having no tautologies and no subsumed clauses, so BVE tautology/subsumption
   post-processing leaves it unchanged, also refuting the Appendix C Remark at
   `main.tex:1015-1022`). The non-tautological shared clause $C = (x)$ satisfies $A \models C$,
   yet no clause of $I_s$ subsumes $C$
   (`Papers.arxiv_2605_15506.counterexample_dp_completeness`,
   `Papers.arxiv_2605_15506.not_dp_completeness`). Moreover, $I = \{(x)\}$ is a valid CNF
   interpolant of $(A, B)$ (in fact semantically equivalent to $I_s$), and the partial-proof CNF
   $F = A \cup B \cup I_s$ extends $A \wedge B$ and absorbs $I_s$, yet every clause of $F$ has at
   least two literals so unit propagation derives nothing on $F$ and $F$ fails to absorb $I$
   (`Papers.arxiv_2605_15506.counterexample_absorption_main`,
   `Papers.arxiv_2605_15506.not_absorption_main`, confirmed also on `CslibFrontier`'s
   operational `CNF.unitPropagate`, and lifted to a 2-chunk proofdoor decomposition at
   `main.tex:687-690` in
   `Papers.arxiv_2605_15506.not_absorbsProofdoor_of_absorbs_dpStrongestProofdoor`).

   Downstream results not formalized (depending on `lem:dp-completeness`): None (both Theorem
   `thm:absorption-main` and the Appendix C Remark are directly addressed above, and their sharp
   prime-implicate repair is proved unconditionally in `Absorption.lean` and `Proofdoors.lean`).

   **Sharp mathematical repair**: Closing `dpStrongestInterpolant A B` under propositional
   resolution over $V_s$ yields a finite CNF interpolant
   `primeImplicatesCNF (dpStrongestInterpolant A B)` equivalent to $\exists L_A.\, A$ that
   subsumes every non-tautological $V_s$-implicate of $A$ (`primeImplicates_complete`). With this
   stronger hypothesis, the paper's subsumption proof goes through as an exact equivalence:
   `F` absorbs `primeImplicatesCNF (dpStrongestInterpolant A B)` if and only if `F` absorbs every
   CNF interpolant `I` of `(A, B)` (`absorbsCNF_of_absorbs_primeImplicates`,
   `absorbsCNF_primeImplicates_iff`), and analogously for proofdoor absorption
   (`absorbsProofdoor_of_absorbs_strongest_primeImplicates`).

2. **Empty-clause convention in clause absorption (`def:clause-absorption`, `main.tex:917-928` vs.
   `main.tex:987-989`)**: The displayed quantifier "for every $\ell \in C$" at `main.tex:919` is
   vacuously satisfied when $C = \bot$ (the empty clause), whereas the paper's proof of
   Lemma `lem:subsumption` (`main.tex:987-989`) uses the Atserias--Fichte--Thurley (2011)
   convention that absorbing $\bot$ requires $F \vdash_{\mathrm{UP}} \bot$. `AbsorbsClause`
   incorporates this explicit empty-clause condition so that `absorbsClause_of_subset` and
   `entails_of_absorbsClause` hold uniformly for all clauses including `[]`.

3. **Unit propagation equivalence and incidence pathwidth**: `Absorption.lean` defines
   order-independent inductive unit propagation (`UPDerivesLit`, `UPDerivesBot`) and proves its
   exact equivalence with `Cslib.Logic.PL.CNF.unitPropagate` / `CNF.unitTrail` on duplicate-free
   formulas (`upDerivesLit_of_mem_unitTrail`, `upDerivesBot_of_nil_mem_unitPropagate`,
   `mem_unitTrail_or_nil_mem_unitPropagate_of_upDerivesLit`,
   `nil_mem_unitPropagate_iff_upDerivesBot`). `Proofdoors.lean` models clause-variable incidence
   pathwidth directly on the bipartite `SimpleGraph` `incidenceGraph` using
   `SimpleGraph.HasPathwidthLe` from `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`.

## Module & Declaration Map

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Sec 3.1 Interpolant (`L350-358`) | `Interpolation.lean` | `IsSemInterpolant`, `IsCNFInterpolant`, `isInterpolant_of_isCNFInterpolant` | Faithful |
| Prop `prop:strongest-weakest-interpolant` (`L364-377`) | `Interpolation.lean` | `strongest_weakest_sem_interpolants`, `strongest_weakest_cnf_interpolants` | Faithful |
| Def `def:proofdoordecomp` (`L408-426`) | `Proofdoors.lean` | `ProofdoorDecomposition`, `prefix_entails_interpolant`, `not_satisfiable_of_proofdoor_chain` | Faithful |
| Def `def:proofdoors` (`L432-447`) | `Proofdoors.lean` | `incidenceGraph`, `ProofdoorDecomposition.HasBounds`, `HasProofdoorParams`, `hasProofdoorParams_of_card_le_and_pathwidth` | Faithful |
| Def `def:smallpfd` (`L450-454`) | `Proofdoors.lean` | `HasSmallProofdoors`, `hasSmallProofdoors_of_const_bounds` | Faithful |
| Def `def:strongest-proofdoor` (`L456-463`) | `Proofdoors.lean` | `ProofdoorDecomposition.IsStrongest`, `localVars_step_eq_chunkLocalVars`, `dpStrongestProofdoor`, `isStrongest_dpStrongestProofdoor`, `IsStrongest.entails_other` | Faithful |
| Def `def:clause-absorption` (`L474-478`, `L917-928`) | `Absorption.lean` | `UPDerivesLit`, `UPDerivesBot`, `AbsorbsClause`, `AbsorbsCNF`, `entails_of_absorbsClause`, `exists_entails_and_not_absorbsClause`, `exists_absorbsClause_and_not_mem` | Faithful |
| Def `def:proofdoor-absorption` (`L480-486`) | `Proofdoors.lean` | `AbsorbsProofdoor`, `absorbsProofdoor_of_absorbs_strongest_primeImplicates`, `not_absorbsProofdoor_of_absorbs_dpStrongestProofdoor` | Faithful |
| App C Def DP strongest interpolant (`L909-915`) | `Interpolation.lean` | `dpElimVar`, `dpElimVars`, `dpStrongestInterpolant`, `vars_dpStrongestInterpolant_subset`, `eval_dpStrongestInterpolant_iff`, `isCNFInterpolant_dpStrongestInterpolant` | Faithful |
| App C Lemma `lem:subsumption` (`L956-1004`) | `Absorption.lean` | `absorbsClause_of_subset`, `absorbsCNF_of_subsumes` | Faithful |
| App C Lemma `lem:dp-completeness` (`L942-946`) | `Absorption.lean` | `not_dp_completeness`, `counterexample_dp_completeness`; repair `primeImplicates_complete` | Refuted (+ repair) |
| App C Theorem `thm:absorption-main` (`L932-936`) | `Absorption.lean` | `not_absorption_main`, `counterexample_absorption_main`; repair `absorbsCNF_of_absorbs_primeImplicates`, `absorbsCNF_primeImplicates_iff` | Refuted (+ repair) |
| App C Remark (`L1015-1022`) | `Absorption.lean` | `counterexample_dp_completeness` (`countingNormalize` clause) | Refuted |
| Non-vacuity witnesses | `Interpolation.lean`, `Absorption.lean`, `Proofdoors.lean` | `interpolation_nonvacuity`, `standing_hypotheses_nonvacuity`, `proofdoor_nonvacuity` | Verified |
