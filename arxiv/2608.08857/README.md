# Formalization of *Termination analysis with interpolation-based transition invariant generation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, soundness proofs, and worked
Linear Integer Arithmetic (LIA) examples from Konstantin Britikov, Martin Blicha, Grigory
Fedyukovich, and Natasha Sharygina, *Termination analysis with interpolation-based transition
invariant generation* (`arXiv:2608.08857v1`).

All proofs are `sorry`-free and verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 5 of the paper (*Implementation and Evaluation*,
describing the Golem/OpenSMT prototype and TermComp benchmark timings) is empirical and outside
the formal proof scope. Three subtle discrepancies between the paper's formal definitions /
algorithmic pseudocode and its prose proofs are documented with compiling counterexamples and
sharp repairs in [## Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Termination analysis with interpolation-based transition invariant generation*
- **Author(s)**: Konstantin Britikov, Martin Blicha, Grigory Fedyukovich, Natasha Sharygina
- **Copyright**: Copyright © 2026 Konstantin Britikov, Martin Blicha, Grigory Fedyukovich, Natasha Sharygina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08857 (`arXiv:2608.08857v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_08857/Defs.lean` | Transition systems, traces, reachability, safety problems, inductive invariants, Definitions 1–6, ranking functions, and König's lemma for finitely branching systems |
| `Papers/arxiv_2608_08857/TransitionInvariant.lean` | Podelski–Rybalchenko transition invariant theorem (via `Cslib.infinite_graph_ramsey`), Algorithm 3 (`TrInvGen`), and Lemma 2 (`Lem:Term`) |
| `Papers/arxiv_2608_08857/BlockTerm.lean` | Algorithm 2 (`BlockTerm`, `Alg:SNABlock`) in repaired (`i ≥ 0`) and literal (`i > 0`) forms, with termination preservation proofs |
| `Papers/arxiv_2608_08857/Algorithms.lean` | Operational semantics for Algorithms 1 (`Alg:SNA`), 4 (`Alg:SNA_Term`), and 5 (`Alg:SNA_Refined`) and soundness Lemmas 1, 3, 4, 5, and 6 |
| `Papers/arxiv_2608_08857/Examples.lean` | Formalized worked LIA examples (`Ex:SNA`, `Ex:Tn`, `Ex:C`, and the two-variable system from Section 3.2), serving as intended-domain non-vacuity witnesses |
| `Papers/arxiv_2608_08857/Counterexamples.lean` | Compiling LIA counterexamples for the statement and pseudocode notes documented below |

## Correspondence with Source Paper (`arXiv:2608.08857v1`)

All declarations reside in `namespace Papers.arxiv_2608_08857`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Transition system & safety problem (`main.tex:404-423`) | `TransitionSystem`, `TransitionSystem.Trace`, `TransitionSystem.Reachable`, `SafetyProblem`, `SafetyProblem.IsSafe`, `SafetyProblem.IsInductiveInvariant` |
| Definition 1: Recurrent Set (`main.tex:430-434`) | `IsRecurrentSet`, `nonterminating_of_isRecurrentSet` |
| Definition 2: Transition invariant (`main.tex:448-451`) | `IsTransitionInvariant` |
| Definition 3: Well-founded Relation & ranking functions (`main.tex:453-460`) | `IsWellFoundedRel`, `isWellFoundedRel_iff_no_infinite_chain`, `HasRankingFunction`, `HasBoundedIntRankingFunction`, `HasLinearRankingFunction` |
| Podelski–Rybalchenko theorem (`main.tex:462-464`) | `podelski_rybalchenko_terminating`, `terminating_iff_exists_disjunctivelyWellFounded_transitionInvariant` |
| Definition 4: Disjunctively well-founded relation (`main.tex:465-467`) | `IsDisjunctivelyWellFounded` |
| Craig interpolant (`main.tex:470-474`) | `IsCraigInterpolant` |
| Definition 5: Sink states (`main.tex:482-486`) | `TransitionSystem.sink` (via `Relation.Normal`), `TransitionSystem.toSinkSafetyProblem` |
| Algorithm 1 (`Alg:SNA`, `main.tex:501-530`) & Lemma 1 (`Lem:NONTERM`, `main.tex:598-600`) | `SNAExec`, `SNAReturns`, `lemma_nonterm`, `lemma_nonterm_unbounded` |
| Algorithm 2 (`Alg:SNABlock`, `main.tex:552-583`) | `traceSlice`, `blockTerm`, `blockTerm_terminating_iff`, `blockTerm_nonterminating_imp` |
| Example 1 (`Ex:SNA`, `main.tex:601-638`) | `exSNA`, `exSNA_snaReturns_nonterm`, `exSNA_nonterminating`, `exSNATerm`, `exSNATerm_terminating` |
| Algorithm 3 (`Alg:SNA_TrInv`, `main.tex:687-708`) | `ntSet`, `ntSet_interpolation_unsat`, `IsUnderApproxDNF`, `coverageFormula`, `TrInvGenStep` |
| Example 2 (`Ex:Tn`, `main.tex:727-740`) & Example 3 (`Ex:C`, `main.tex:816-822`) | `exTn`, `exTn_sink_iff`, `exTn_nt1_iff`, `exTn_coverage_iff` |
| Definition 6: Coverage formula (`main.tex:803-811`) | `IsCoverageFormula`, `coverageFormula_isCoverageFormula`, `isCoverageFormula_le_coverageFormula` |
| Lemma 2 (`Lem:Term`, `main.tex:829-883`) | `isTransitionInvariant_of_coverage`, `lemma_term`, `lemma_term_bounded_of_finitelyBranching` |
| Algorithm 4 (`Alg:SNA_Term`, `main.tex:905-936`) | `SNATermExec`, `SNATermReturns` |
| Example 4 (`main.tex:964-1009`) | `exTn_snaTermReturns_term`, `exTn_boundedTerminating`, `exTwoVar`, `exTwoVar_terminating`, `exTwoVar_snaRefinedReturns_term`, `exTwoVar_boundedTerminating` |
| Lemma 3 (`Lem:TERM_N`, `main.tex:1021-1037`) | `lemma_term_n`, `lemma_term_n_bounded_of_finitelyBranching` |
| Lemma 4 (unlabeled, `main.tex:1040-1047`) | `lemma_snaTerm_nonterm`, `lemma_snaTerm_nonterm_unbounded` |
| Algorithm 5 (`Alg:SNA_Refined`, `main.tex:1090-1135`) | `uncoveredSlice`, `SNARefinedExec`, `SNARefinedReturns` |
| Lemma 5 (`Lem:FinalTermination`, `main.tex:1179-1197`) | `lemma_final_termination`, `lemma_final_termination_bounded_of_finitelyBranching` |
| Lemma 6 (`Lem:FinalNontermination`, `main.tex:1199-1207`) | `lemma_final_nontermination`, `lemma_final_nontermination_unbounded` |

## Upstream Dependencies Reused

- `Cslib.Foundations.Combinatorics.InfiniteGraphRamsey` (`Cslib.infinite_graph_ramsey`) for the
  unconditional proof of the Podelski–Rybalchenko transition invariant theorem.
- `Cslib.Foundations.Relation.RelatesInSteps` (`Relation.RelatesInSteps` and step-composition
  lemmas) for finite transition traces `Trⁿ`, trace slices `S_k`, and `NTⁿ`.
- `Cslib.Foundations.Relation.Defs` (`Relation.Normal`, `Relation.Terminating`) for sink states
  and well-founded transition relations.
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`, `Relation.TransGen`) and
  `Mathlib.Order.WellFounded` (`not_acc_iff_exists_descending_chain`, `InvImage.wf`).

## Formalization Notes

During formalization of `arXiv:2608.08857v1`, we identified three statement/pseudocode
discrepancies between the literal displayed formulas or algorithm listings and the paper's prose
proofs, together with two minor typographical slips in Examples 2 and 3. Each item below is
supported by a compiling counterexample theorem in `Counterexamples.lean` and a sharp repair.

1. **Bounded-length termination vs. absence of infinite runs (`main.tex:426-445`, `main.tex:829-839`)**:
   - *Discrepancy*: The displayed termination formula in `main.tex:443-445` requires that for every
     initial state `x`, there is a uniform bound `n ∈ ℕ` with no `n`-step trace from `x`
     (`TransitionSystem.BoundedTerminating`), whereas the proof of Lemma 2 (`main.tex:843`) cites
     the Podelski–Rybalchenko theorem (LICS 2004), which establishes absence of infinite executions
     (`TransitionSystem.Terminating`). On infinitely-branching LIA transition systems, these two
     notions differ.
   - *Counterexample*: `Papers.arxiv_2608_08857.lemma_term_bounded_counterexample` constructs the
     1-variable LIA system `infBranchTS` (`Init(x) := x = 0`,
     `Tr(x, x') := (x = 0 ∧ x' > 0) ∨ (x > 1 ∧ x' = x - 1)`), which satisfies all hypotheses of
     Lemma 2 with `C = ⊤` and a two-disjunct transition invariant admitting bounded integer ranking
     functions, yet fails `BoundedTerminating` because `x = 0` admits finite traces of arbitrary
     length.
   - *Repair*: `lemma_term`, `lemma_term_n`, and `lemma_final_termination` prove Lemmas 2, 3, and 5
     unconditionally for standard infinite-run termination (`TransitionSystem.Terminating`), and
     `lemma_term_bounded_of_finitelyBranching`, `lemma_term_n_bounded_of_finitelyBranching`, and
     `lemma_final_termination_bounded_of_finitelyBranching` recover the literal bounded-length
     conclusion (`TransitionSystem.BoundedTerminating`) for finitely branching systems via König's
     lemma (`TransitionSystem.terminating_iff_boundedTerminating_of_finitelyBranching`).

2. **`BlockTerm` loop bound `while i > 0` vs. `while i ≥ 0` (`main.tex:571`, Lemmas 3 & 5 at
   `main.tex:1021`, `main.tex:1179`)**:
   - *Discrepancy*: Algorithm 2 (`BlockTerm`, `main.tex:570-581`) initializes `i ← n - 1` and loops
     `while i > 0`, omitting the `i = 0` nondeterminism check `S₀(X) ∧ Tr(X, X') ∧ ¬ S₁(X')`.
     Consequently, for any 1-step terminating trace (`n = 1`), line 580 removes from `Init` every
     initial state that *can* step to a sink, even if that initial state also has a nonterminating
     branch. This contradicts the assumption in `main.tex:595, 1034, 1187` that every blocked state
     deterministically leads to termination, and causes literal Algorithms 4 and 5 to return `TERM`
     on nonterminating LIA systems.
   - *Counterexamples*:
     - `Papers.arxiv_2608_08857.blockTermLiteral_drops_nonterminating_init` shows that on the
       nonterminating 1-variable LIA system `nondetInitTS` (`Init(x) := x = -1 ∨ x = 2`,
       `Tr(x, x') := (x = -1 ∧ (x' = -1 ∨ x' = 0)) ∨ (x ≥ 1 ∧ x' = x - 1)`), literal
       `blockTermLiteral` on a 1-step trace produces a terminating system.
     - `Papers.arxiv_2608_08857.snaTermLiteral_unsound_term_counterexample` constructs a full
       2-iteration execution of literal Algorithm 4 returning `TERM` on `nondetInitTS`.
     - `Papers.arxiv_2608_08857.snaRefinedLiteral_unsound_term_counterexample` constructs a full
       3-iteration execution of literal Algorithm 5 returning `TERM` on the nonterminating 1-variable
       LIA system `refinedLitTS`.
   - *Repair*: Scanning `i` from `n - 1` down to `0` (`while i ≥ 0`, formalized in `blockTerm`)
     checks step `i = 0` before blocking `S₀` from `Init`, aligning Algorithm 2 with the prose at
     `main.tex:595` and restoring unconditional soundness in `blockTerm_terminating_iff`,
     `lemma_term_n` (Lemma 3), and `lemma_final_termination` (Lemma 5).

3. **Recurrent-set nonemptiness guard (`main.tex:521, 929, 1122`, Lemmas 1, 4, 6)**:
   - *Discrepancy*: Definition 1 (`main.tex:430-434`) defines a recurrent set `N` by two
     conditions: (1) `∀ X, N(X) → ∃ X', Tr(X, X') ∧ N(X')` and (2) `∃ X, N(X) ∧ Init(X)`. While the
     accompanying prose (`main.tex:545, 961, 1159, 1204`) states that the `SAFE` branch tests
     whether the invariant `φ` is a recurrent set, the pseudocode guards at `main.tex:521, 929, 1122`
     display only condition (1). Once `BlockTerm` eliminates all initial states (`Init' = ⊥`), the
     empty inductive invariant `φ = ⊥` vacuously satisfies condition (1), causing the literal
     algorithms to return `NONTERM` on terminating systems (and preventing Algorithm 5 from
     reaching the simple termination check at `main.tex:1125`).
   - *Counterexamples*: `Papers.arxiv_2608_08857.snaLiteral_unsound_nonterm_counterexample`,
     `Papers.arxiv_2608_08857.snaTermLiteral_unsound_nonterm_counterexample`, and
     `Papers.arxiv_2608_08857.snaRefinedLiteral_unsound_nonterm_counterexample` show that on the
     terminating 1-step system `oneStepTS` (`Init(x) := x = 0`, `Tr(x, x') := x = 0 ∧ x' = 1`, on
     which repaired and literal `BlockTerm` agree), all three literal algorithms return `NONTERM`.
   - *Repair*: Checking both conditions of Definition 1 (adding `∃ x, φ x ∧ x ∈ P.init`) yields
     unconditional soundness in `lemma_nonterm` (Lemma 1), `lemma_snaTerm_nonterm` (Lemma 4), and
     `lemma_final_nontermination` (Lemma 6).

4. **Minor notes in Examples 2 and 3 (`main.tex:736`, `main.tex:818`)**:
   - In Example 2 (`Ex:Tn`, `main.tex:736`), `NT¹(X)` is printed as `x > 1 ∧ x < -10` (which is
     unsatisfiable) rather than `x > 1 ∨ x < -10`. The exact equivalence is proved in
     `exTn_nt1_iff`, and the printed conjunction is disproved at `x = 2` in
     `exTn_nt1_conjunction_counterexample`.
   - In Example 3 (`Ex:C`, `main.tex:818`), the illustrative interpolant
     `x' < x ∧ (x > 0 ∨ x < -10)` is jointly satisfiable with `¬ NT¹(x) ∧ ¬ Sink(x')` at
     `(x = 1, x' = -11)` (`exC_interpolant_sat_counterexample`). Strengthening the first disjunct
     with `x' ≥ -1` yields a valid LIA Craig interpolant with the same well-founded filtering
     behavior and coverage formula (`exTn_snaTermReturns_term`).
