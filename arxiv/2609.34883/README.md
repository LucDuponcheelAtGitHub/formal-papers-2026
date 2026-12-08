# Formalization of arXiv:2609.34883v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, data structures, intermediate lemmas, concrete
applications, and meta-theorems from Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu,
*"The Formalization of two Computational Models in Dafny"* (`arXiv:2609.34883v1`, *EPTCS* 452,
2026, pp. 82–91, `doi:10.4204/EPTCS.452.6`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *The Formalization of two Computational Models in Dafny*
- **Authors**: Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu
- **Copyright**: Copyright © 2026 Ş. Ciobâcă, D.E. Gratie, D.I. Rotariu (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2609.34883 (`arXiv:2609.34883v1`, submitted 2026-09-28; published in *Electronic Proceedings in Theoretical Computer Science* 452, 2026, pp. 82–91, doi:10.4204/EPTCS.452.6)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind as described in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_34883/` (`Papers/arxiv_2609_34883.lean`) and this `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2609.34883v1`. Mathematical statements, specifications, and proofs have been translated into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## File & Theorem Map

Umbrella module: `Papers/arxiv_2609_34883.lean` (`Papers.arxiv_2609_34883`).

| Module | Source Reference (`paper.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_34883/TuringMachine.lean` | Section 3 (, lines 133–215, 275–287) | `TuringMachine`, `TuringMachine.WellFormed`, `TuringMachine.IsDeterministic`, `Conclusion`, `MachineControl`, `TapeSymbol`, `Configuration`, `Transitions`, `DeterministicTransitions`, `IsDeterministicTransitions`, `ntmToDtm`, `dtmToNtm`, `ntmToDtm_dtmToNtm`, `dtmToNtm_ntmToDtm`, `applyTransition`, `applyTransitionDTM`, `isThereAClosedTransitionInNSteps`, `isThereAClosedTransition`, `isThereAClosedTransitionInNStepsForDTM`, `isThereAClosedTransitionDTM`, `traceExecution`, `linkTransitions`, `isAcceptedInTM`, `haltsInDTM`, `haltsInTM_iff_haltsInDTM`, `isAcceptedInTM_iff_isAcceptedInDTM`, `isRejectedInTM_iff_isRejectedInDTM`, `toTextbookTM_wellFormed` |
| `Papers/arxiv_2609_34883/ParityMachine.lean` | Section 3 (, Figure 1, lines 217–288) | `parityTransitions`, `parityTransitions_isDeterministic`, `parityDTM`, `parityTextbookTM`, `parityTextbookTM_wellFormed`, `parityTextbookTM_isDeterministic`, `isInputCorrect`, `traceExecution_parity_mid`, `parityStep_final`, `correctInputHalts`, `correctInputHaltsNTM`, `parityDTM_halts_in_exact_steps`, `parityDTM_accepts_iff_even`, `parityTM_accepts_iff_even`, `parityDTM_rejects_iff_odd`, `parityTM_rejects_iff_odd`, `HaltsInPolySteps`, `parityDTM_haltsInPolySteps` |
| `Papers/arxiv_2609_34883/LambdaSyntax.lean` | Section 4 (, lines 291–342, 404–405) | `LambdaTerm`, `LambdaTerm.height`, `LambdaTerm.freeVars`, `LambdaTerm.boundVars`, `LambdaTerm.allVars`, `UniqueVarList`, `termVarList`, `freeVarList`, `nat_exists_succ_gt`, `not_mem_of_gt_all`, `maxVar`, `freshVar`, `freshVar_not_mem`, `rawSubst`, `rawSubst_capture_example`, `height_rawSubst_var`, `caSubstWithIds`, `caSubst`, `alphaEquivAux`, `AlphaEquiv`, `DeBruijnTerm`, `toDeBruijn`, `alphaEquiv_iff_toDeBruijn_eq`, `alphaEquiv_equivalence`, `alphaEquiv_freeVars_eq`, `toDeBruijnAux_caSubstWithIds`, `alphaEquiv_caSubstWithIds`, `alphaEquiv_caSubstWithIds_of_superset`, `alphaEquiv_caSubst`, `freeVars_caSubst` |
| `Papers/arxiv_2609_34883/ChurchEncoding.lean` | Section 4 (, lines 344–390) | `numRedexes`, `betaReductionStep`, `BetaStep`, `BetaStar`, `betaStep_iff_exists_betaReductionStep`, `normalOrderStep`, `normalOrderAux`, `normalOrderEndsInNSteps`, `normalOrderStepsUnique`, `normalOrderHalts`, `normalOrder`, `alphaEquiv_normalOrder`, `trueVar`, `falseVar`, `andVar`, `orVar`, `notVar`, `trueVal`, `falseVal`, `andVal`, `orVal`, `notVal`, `isTrue`, `isFalse`, `isAND`, `isOR`, `isNOT`, `andTrueTrue_trace`, `andTrueTrue`, `church_and_spec`, `church_or_spec`, `church_not_spec` |
| `Papers/arxiv_2609_34883/ChurchRosser.lean` | Section 4 (, lines 392–409) | `ParRed`, `ParRedStar`, `parRed_refl` (Lemma 1), `parRed_of_betaStep` (Lemma 2), `betaStar_of_parRed` (Lemma 3), `parRed_caSubst_alpha` (Lemma 4), `parRed_diamond_alpha` (Lemma 5), `parRed_strip_alpha` (Lemma 6), `betaStar_iff_parRedStar` (Lemma 7), `parRedStar_diamond_alpha`, `church_rosser`, `betaNormalForm_unique_alpha` |
| `Papers/arxiv_2609_34883/Counterexamples.lean` | Sections 3 & 4 (`paper.tex`, lines 249, 305, 314, 317–320, 394, 401) | `HaltsInExactPowerSteps`, `parityDTM_haltsInExactPowerSteps_empty`, `not_parityDTM_haltsInExactPowerSteps_of_pos`, `parityDTM_single_one_not_exactPower`, `singleBracketRenSubst`, `singleBracketRenSubst_captures_nested`, `freeOnly_fresh_renaming_captures_inner_binder`, `crDivergentTerm`, `naive_syntactic_church_rosser_counterexample` |

## Formalization Notes

### Integer-Indexed Unbounded Tapes and NTM/DTM Translation

Following Section 3 (`paper.tex`, lines 151–168), unbounded tapes are formalized as functions `Tape := ℤ → TapeSymbol` so left (`head - 1`) and right (`head + 1`) movements are total without natural-number subtraction truncation at `0`. In partial transition tables (such as Figure 1, where final controls $q_{\mathrm{acc}}$ and $q_{\mathrm{rej}}$ have no outgoing edges), determinism (`IsDeterministicTransitions`) means each `(control, symbol)` key admits *at most* one action (`(δ k).length ≤ 1`), under which `ntmToDtm` and `dtmToNtm` form an exact round-trip correspondence (`ntmToDtm_dtmToNtm`, `dtmToNtm_ntmToDtm`) and induce equivalent reachability, halting, acceptance, and rejection predicates.

### Polynomial-Time Halting Bound vs. Exact Power Display

In Section 3 (`paper.tex`, line 249), polynomial-time halting is illustrated informally by the equality $\exists m.\; n = |\mathrm{input}|^m$. As verified in `Counterexamples.lean` (`not_parityDTM_haltsInExactPowerSteps_of_pos` and `parityDTM_single_one_not_exactPower`), on the paper's Figure 1 linear-time parity machine every valid unary `"1"`-input of length $k \ge 1$ halts uniquely at $n = k + 1$ steps, which satisfies $k + 1 \neq k^m$ for all $m \in \mathbb{N}$ (while $k = 0$ satisfies $1 = 0^0$ at $m = 0$). The sharp polynomial-time predicate `HaltsInPolySteps` bounds the step count by $n \le c \cdot |\mathrm{input}|^m + c$, witnessed on Figure 1 with $c = 1, m = 1$ (`parityDTM_haltsInPolySteps`).

### Capture-Avoiding Substitution Recursion and Variable Freshness

In Section 4 (`paper.tex`, line 305), the $\alpha$-renaming clause of capture-avoiding substitution is printed inline as $(\lambda y.\, t)[[x/t']] = \lambda y'.\, ((t[y/y'])[x/t'])$ with single outer brackets, whereas line 314 clarifies that the recursive call is capture-avoiding $t_1[y/y'][[x/t']]$ (with a minor subscript slip $y \in \mathrm{free}(t_1)$ on line 314 for line 305's $y \in \mathrm{free}(t')$). Likewise, lines 317–320 clarify that $y'$ is generated outside the list `ids` of *all* variables (`freeVars ∪ boundVars`) rather than only `freeVars`. Both points are confirmed by concrete counterexamples (`singleBracketRenSubst_captures_nested` and `freeOnly_fresh_renaming_captures_inner_binder`) alongside the sharp `caSubst` implementation (`freeVars_caSubst`).

### Confluence Modulo Alpha-Equivalence vs. Syntactic Equality

As emphasized in Section 4 (`paper.tex`, lines 394 and 401), deterministic fresh-name selection (`maxVar ids + 1`) depends on the ambient variable set at the moment a $\beta$-redex is contracted, so distinct $\beta$-reduction paths from a common term can terminate at syntactically unequal yet $\alpha$-equivalent normal forms. `naive_syntactic_church_rosser_counterexample` exhibits this phenomenon explicitly on $(\lambda 0.\, (\lambda 3.\, \lambda 1.\, 0)\;2)\;1$ (reducing to $\lambda 4.\, 1$ and $\lambda 2.\, 1$), complementing the general `church_rosser` and `betaNormalForm_unique_alpha` theorems.

### Qualitative Sections Outside Deductive Scope

Sections 1, 2, 5, and 6 contain qualitative methodological discussion (comparisons between Dafny and interactive theorem provers, proposed future work on NP-completeness and evaluation-strategy comparisons, and observations on using conversational and autonomous AI assistants during development) that carry no additional theorem obligations beyond Sections 3 and 4.

## Related formalizations

- **Original Dafny/F* formalization (Ştefan Ciobâcă, Diana-Elena Gratie, Dragoş-Irinel Rotariu)** — Original Dafny/F* formalization described in arXiv:2609.34883; this Lean 4 package is an independent AI-generated formalization from the paper.
