# Learning Tree Automata with Term Rewriting (`arXiv:2605.07710`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jakub Kopystiański and Jan Otop,
*"Learning Tree Automata with Term Rewriting"* (`arXiv:2605.07710`), proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom
axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Learning Tree Automata with Term Rewriting*
- **Author(s)**: Jakub Kopystiański, Jan Otop
- **Copyright**: Copyright © 2026 Jakub Kopystiański, Jan Otop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07710 (`arXiv:2605.07710v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_07710` and are re-exported by the root
umbrella module [Papers/arxiv_2605_07710.lean](Papers/arxiv_2605_07710/Umbrella.lean):

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2605_07710/Defs.lean) | Ranked signatures, terms, trees, contexts, DFTAs, TRSs (via `Cslib.Foundations.Relation`), full/positive/negative consistency (`def:consistent`), active learning with advice, counterexample soundness, convergent membership-query caching |
| [MyhillNerode.lean](Papers/arxiv_2605_07710/MyhillNerode.lean) | Tree language congruence `~_L`, Myhill–Nerode theorem for regular tree languages, existence and uniqueness of minimal DFTAs up to isomorphism |
| [Consistency.lean](Papers/arxiv_2605_07710/Consistency.lean) | State-transformation characterizations of full and positive/negative consistency, linear-term state-counting DP `#_A[t]` and consistency check, greatest-fixed-point subsumption `≤_A`, cumulative state counts `Σ#_A[t]`, and ground-RHS counterexample + sharp repair |
| [Associativity.lean](Papers/arxiv_2605_07710/Associativity.lean) | Regularity characterization of associativity-consistent tree languages (`l:associativity`) and non-regularity of associativity-consistent odd-palindrome trees |
| [Encoding.lean](Papers/arxiv_2605_07710/Encoding.lean) | Polynomial-time binary/framed encodings (`EncTerm`, `EncRule`, `EncTRS`, `EncDFTA`), well-formedness checkers, and stack-based term evaluation |
| [PolyAlgorithms.lean](Papers/arxiv_2605_07710/PolyAlgorithms.lean) | Polynomial-time reachability, state-subsumption `≤_A`, and state-equivalence `≡_A` fixed-point algorithms |
| [Complexity.lean](Papers/arxiv_2605_07710/Complexity.lean) | `coNP` membership of consistency and positive consistency; `P`-time decidability for bounded variable count `N` |
| [Hardness.lean](Papers/arxiv_2605_07710/Hardness.lean) | `coNP`-hardness of single ground-RHS consistency (`l:consistency-np-hard`) via `CookLevin.UNSAT` and `coNP`-completeness of `ConsistencyProblem` |
| [LinearPosHardness.lean](Papers/arxiv_2605_07710/LinearPosHardness.lean) | `coNP`-hardness of single linear-rule positive consistency (`main.tex:674-677`) via 4-state monotone `monEvalDFTA` and `ThreeSATThree`; `coNP`-completeness of `PosConsistencyProblem` |
| [Synthesis.lean](Papers/arxiv_2605_07710/Synthesis.lean) | Finite ground characterizing TRS `R_A` (`main.tex:1037-1039`), rule synthesis definitions (`main.tex:1050-1055`), Černý pair-mergeability for DFTAs, and `P`-time decidability of consistent context-to-ground rule existence (`main.tex:1102-1127`) |
| [UnarySync.lean](Papers/arxiv_2605_07710/UnarySync.lean) | Unary signature `SigUnary = {#/0, a/1, b/1, c/1}` and the synchronizing-word bridge `optSyncLen ≤ minRuleSize ≤ 2 * optSyncLen + 2` (`main.tex:1084-1095`) |
| [SynthesisInapprox.lean](Papers/arxiv_2605_07710/SynthesisInapprox.lean) | Gap-preserving polytime reduction from `GapSetCover` and constant-factor inapproximability of shortest consistent unary rules assuming `P ≠ NP` (`main.tex:1078-1082`) |
| [../arxiv-2605.07710.lean](Papers/arxiv_2605_07710/Umbrella.lean) | Root umbrella re-exporting all 12 submodules plus unconditional non-degenerate intended-domain non-vacuity witnesses |

## Formalized Results

Every compiled definition, lemma, proposition, corollary, fact, and remark in
`main.tex` is mapped 1:1 below (all names inside
`Papers.arxiv_2605_07710`):

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2 Preliminaries: Terms, Trees, Contexts, DFTAs, TRSs (`L235-350`) | `Signature`, `Term`, `Tree`, `Context`, `DFTA`, `IsRegularTreeLang`, `RewriteRule`, `TRS`, `TermStep`, `GroundStep`, `IsNormalForm`, `IsTerminating`, `IsConfluent`, `IsConvergent` |
| Lemma (`L291-293`): Myhill–Nerode for regular tree languages | `treeCongruence`, `myhillNerodeDFTA`, `myhill_nerode_tree`, `DFTA.exists_minimal_dfta`, `DFTA.IsMinimal.unique_iso` |
| Definition `def:consistent` (`L363-374`): Full, positive, negative consistency | `Consistent`, `PosConsistent`, `NegConsistent`, `consistent_iff_pos_and_neg` |
| Definition (`L381-391`): Active learning of tree automata with advice | `AdviceLearningInstance`, `inconsistency_yields_counterexample`, `posInconsistency_yields_counterexample`, `negInconsistency_yields_counterexample` |
| Remark (`L406-422`): Rewrite rules vs. regular languages (odd palindromes) | `PalTree`, `palTreeLang`, `isRegularTreeLang_palTreeLang`, `not_isRegular_oddPalindromeLang`, `no_assoc_regular_oddPalindrome_treeLang` |
| Definition (`L437-443`): State-transformation function `δ_A(t)` | `DFTA.evalTerm`, `DFTA.evalTermOnVars` |
| Lemma `l:compute-inconsistency-witnesses` (`L447-453`) | `consistent_iff_evalTerm_eq`, `consistent_iff_evalTerm_stateEquiv`, `exists_inconsistency_witness_trees` |
| Remark (`L484-489`): Non-linear rule `f(X, X) → a` consistency | `nonLinear_rule_same_state_remark` |
| Proposition (`L499-503`): Consistency in `coNP`; bounded variables in `P` | `ConsistencyProblem`, `consistencyProblem_mem_coNP`, `BoundedVarConsistencyProblem`, `boundedVarConsistencyProblem_mem_P` |
| Lemma `l:consistency-np-hard` (`L528-532`): Ground-RHS consistency `coNP`-hard | `SingleGroundConsistencyProblem`, `singleGroundConsistencyProblem_coNPHard`, `consistencyProblem_coNPComplete` |
| Definition (`L559-563`): State-counting function `#_A[t]` | `DFTA.stateCount`, `DFTA.varStateCount`, `DFTA.stateCount_eq_pow_mul_varStateCount` |
| Lemma (`L570-572`): `O(|A| · |t|)` DP for `#_A[t]` on linear terms | `DFTA.countStatesDP`, `DFTA.countStatesDP_eq_varStateCount`, `DFTA.countStatesDP_ops_le` |
| Corollary (`L585-590`): `O((|l| + |r|) · |A|)` consistency check for linear `l`, ground `r` | `DFTA.checkLinearGroundDP`, `DFTA.checkLinearGroundDP_eq_true_iff`, `DFTA.checkLinearGroundDP_ops_le` |
| Definition (`L604-608`): State subsumption order `≤_A` | `DFTA.StateSubsumed`, `DFTA.ContextSubsumed`, `DFTA.stateSubsumed_iff_contextSubsumed`, `DFTA.subsumedIter_card_sq_iff` |
| Definition (`L621-626`): Transformation subsumption order `≼_A` | `DFTA.TransformSubsumed`, `DFTA.transformSubsumed_iff` |
| Lemma `l:compute-inconsistency-witnesses-positive` (`L630-635`) | `DFTA.posConsistent_iff_transformSubsumed`, `DFTA.negConsistent_iff_transformSubsumed_rev` |
| Inline proposition (`L661-663`): Positive consistency in `coNP`; bounded vars in `P` | `PosConsistencyProblem`, `posConsistencyProblem_mem_coNP`, `BoundedVarPosConsistencyProblem`, `boundedVarPosConsistencyProblem_mem_P` |
| Prose remark (`L665-667`): Ground-RHS positive vs. full consistency | `ground_rhs_posConsistent_not_consistent_counterexample`, `posConsistent_iff_consistent_of_ground_rhs_minimal_state` (see Formalization Notes) |
| Lemma (`L674-677`): Single linear-rule positive consistency `coNP`-hard | `SingleLinearPosConsistencyProblem`, `singleLinearPosConsistencyProblem_coNPHard`, `posConsistencyProblem_coNPComplete` |
| Lemma (`L714-717`): Cumulative state-count inequality `#_A[l](q) ≤ Σ#_A[r](q)` | `DFTA.cumStateCount`, `DFTA.stateCount_le_cumStateCount` |
| §3.3 (`L739-746`): Convergent membership-query caching soundness | `membership_cache_sound_of_convergent` |
| Lemma `l:associativity` (`L885-890`): Associativity-consistent languages iff regular yields | `assocSig`, `assocRule`, `yield`, `treeLangFromWords`, `consistent_assoc_iff_regular_yield`, `isRegularTreeLang_treeLangFromWords` |
| Fact (`L1037-1039`): Ground TRS `R_A` completely characterizing `L(A)` | `DFTA.groundTRSOfDFTA`, `DFTA.groundTRSOfDFTA_finite`, `DFTA.groundTRSOfDFTA_ground`, `DFTA.groundTRSOfDFTA_consistent`, `DFTA.groundTRSOfDFTA_reduces`, `DFTA.groundTRSOfDFTA_completely_characterizes` |
| Definition (`L1050-1055`): Rule synthesis & minimum rule size | `DFTA.IsConsistentNonGroundRule`, `DFTA.IsConsistentNonGroundGroundRule`, `EncDFTA.IsConsistentNonGroundGroundRule`, `EncDFTA.HasConsistentNonGroundGroundRule`, `EncDFTA.minNonGroundGroundRuleSize` |
| Lemma (`L1078-1082`): Constant-factor inapproximability over `SigUnary` assuming `P ≠ NP` | `unary_optSyncLen_le_minRuleSize_le`, `unaryDFTAOfSetSystem_complete`, `unaryDFTAOfSetSystem_sound`, `no_polyTime_const_approx_unary_rule_synthesis`, `no_polyTime_const_approx_unary_rule_synthesizer` |
| Lemma (`L1102-1127`): `P`-time decidability of consistent context-to-ground rule existence | `DFTA.hasSyncContext_iff_allPairsMergeable`, `DFTA.exists_consistent_context_ground_rule_iff_hasSyncContext`, `ExistsConsistentContextGroundRule`, `EncDFTA.hasConsistentContextGroundRuleDec_eq_true_iff`, `existsConsistentContextGroundRule_mem_P` |

## Upstream Libraries Reused

- **`Mathlib`**: finite sets/cardinalities, `Language.IsRegular` and `DFA` (`Mathlib.Computability.RegularExpressions` / `DFA`), `Nat.log`, and algebraic/list infrastructure.
- **`Cslib`**: `Cslib.Foundations.Relation` (`Relation.Normal`, `Relation.Terminating`, `Relation.Confluent`, `Relation.Convergent`, `Relation.Convergent.unique_normal`).
- **`CslibFrontier`**:
  - Complexity classes and reductions: `Cslib.Complexity.{P, NP, coNP, coNPHard, coNPComplete, PromiseP, PromiseProblem}`, `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`, `Cslib.Complexity.ThreeSATThree_npHard`, and `Cslib.Complexity.GapSetCover_notMem_PromiseP` (unconditional PCP-based inapproximability of Set Cover).
  - Propositional CNF helpers: `Cslib.Logic.PL.{CNF, Clause, Literal, CNF.occurrenceClauses, CNF.occurrenceCopies}` and `ThreeSATThree.numberCopy`.
  - Multi-tape Turing machine polynomial-time calculus: `Turing.MultiTapeTM.{ComputableInPolyTime, PolyBounded, encNat, encUnary, encBool, encBits, encList, encPair, encOption, enc_structure}`.

## Formalization Notes

1. **Ground-RHS positive consistency vs. full consistency (`main.tex:665-667`, `arXiv:2605.07710`)**:
   An informal remark in Section 3.2 notes that when a rewrite rule `l → r` has a ground right-hand
   side `r` (such as `r ∈ L`), positive consistency would coincide with full consistency. Because
   positive consistency (`s ∈ L → t ∈ L`) holds vacuously whenever `s ∉ L`, a rule rewriting a
   rejected tree to an accepted ground tree `r ∈ L` can be positively consistent without being
   fully consistent. `Papers.arxiv_2605_07710.ground_rhs_posConsistent_not_consistent_counterexample`
   verifies this on a minimal 2-state DFTA `twoConstDFTA` over `{a/0, b/0}` with `L = {b}` and
   rule `a → b` (`r = b ∈ L`), while
   `Papers.arxiv_2605_07710.posConsistent_iff_consistent_of_ground_rhs_minimal_state` establishes
   the sharp condition under which positive and full consistency coincide (namely when the state
   reached by `r` is minimal with respect to `≤_A`, e.g., when `r` evaluates to a rejecting state
   subsumed by no distinct state).
2. **Proof construction for linear positive consistency `coNP`-hardness (`main.tex:674-705`, `arXiv:2605.07710`)**:
   The lemma statement at `main.tex:674-677` holds unconditionally and is proved in
   `Papers.arxiv_2605_07710.singleLinearPosConsistencyProblem_coNPHard`. In the paper's proof
   sketch (`main.tex:685-695`), the gadget automaton includes a unary negation operator over a
   2-state DFTA (which causes the state subsumption preorder `≤_A` to collapse to equality, since
   negating contexts reverse acceptance) and writes ternary agreement `all-eq(x_1, x_2, x_3)` as
   if every variable occurred exactly three times. In `LinearPosHardness.lean`, we construct a
   minimal 4-state monotone DFTA `monEvalDFTA` (`0 = v0`, `1 = v1`, `2 = f0`, `3 = f1`, accepting
   `{3}`) in which every non-constant operator maps into `{2, 3}` monotonically so `2 ≤_A 3` while
   `3 ≰_A 2`, together with `1`-, `2`-, and `3`-ary agreement symbols `eq1`, `eq2`, `eq3` to handle
   any 3SAT-3 formula with at most three occurrences per variable directly from
   `Cslib.Complexity.ThreeSATThree_npHard`.
3. **Arity condition in context-rule synthesis (`main.tex:1110`, `arXiv:2605.07710`)**:
   In the proof of polynomial-time decidability for consistent context-to-ground rule existence,
   the context-letter alphabet is indexed over symbols of arity `k > 1`; to include unary symbols
   (which also form height-1 contexts with zero sibling trees), `Synthesis.lean` quantifies over
   all symbols of arity `k ≥ 1`.
4. **Ground characterizing TRS (`main.tex:1037-1039`, `arXiv:2605.07710`)**:
   `DFTA.groundTRSOfDFTA` consists of the finite set of ground transition-table rules
   `f(rep(u 0), ..., rep(u (k - 1))) → rep(δ(f, u))` over canonical trees representing reachable
   states (without identifying distinct accepting states that differ under some context), ensuring
   full consistency under arbitrary context substitution and complete characterization of `L(A)`
   from the membership of the `≤ |Q|` state representatives.
