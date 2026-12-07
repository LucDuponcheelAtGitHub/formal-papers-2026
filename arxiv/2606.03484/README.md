# Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents (`arXiv:2606.03484`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim S. Lyon and Omar Y. A. A. Taher's paper introducing a linearized,
$\mathsf{PSPACE}$-optimal depth-first proof-search procedure for Gödel–Löb provability logic
$\mathsf{GL}$ in the labeled tree-sequent calculus $\mathsf{CSGL}$, complete with proof and
counter-model extraction and linear nested sequent calculus correspondence.

## Source & Attribution

- **Title**: *Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents*
- **Author(s)**: Tim S. Lyon, Omar Y. A. A. Taher
- **Copyright**: Copyright © 2026 Tim S. Lyon, Omar Y. A. A. Taher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03484 (`arXiv:2606.03484v3`); DOI: https://doi.org/10.4204/EPTCS.454.11; EPTCS 454, 2026, pp. 148–164
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formal definitions, calculi, structural admissibility/invertibility theorems, semantic
completeness, proof-search termination, proof and counter-model extraction, worked examples,
linear nested sequent correspondence, and the deterministic polynomial-space (`Turing.FinTM2`)
decision complexity proof in the source archive are formalized and proved
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero external axiomatized theorems.

- **Universe generality**: Syntax, Kripke-model semantics (`GLModel`), `TreeSequent`, `CSGLProof`,
  admissibility/invertibility, semantic completeness, `prove`, computation trees, extraction, and
  `LNSCalcProof` are universe-polymorphic across arbitrary `{Atm : Type u}` and `{Lab : Type v}`
  (requiring `[Infinite Lab]` where fresh labels are generated).
- **Complexity model**: Following the paper's countable set of propositional atoms
  $\mathsf{Atm} = \{p, q, r, \ldots\}$ and labels $\mathsf{Lab}$, the `Turing.FinTM2` bitstring
  encoding (`encodeFormula`), explicit stack machine (`dfProveInit`, `dfProveStep`), quartic
  workspace bound `dfSpacePoly`, `ComputableInPolySpace`, and `InPSPACE` membership
  (`inPSPACE_glSet`, `inPSPACE_proveAccepted`) are formalized on `Formula ℕ` and arbitrary label
  `x : ℕ` (with `prove_initSequent_eq_zero` showing invariance under label choice).
- **Out-of-scope background remarks**: Historical/external citations mentioned purely for context in
  prose (Solovay's arithmetical completeness for PA, $\mathsf{PSPACE}$-hardness of $\mathsf{GL}$,
  and $\mathsf{PTIME}$-equivalence with $\mathsf{G3KGL}$) are not claimed as formal results here.

## Module Map

### Paper Modules (`Papers.arxiv_2606_03484.*`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2606_03484.Defs` | Modal syntax `Formula`, `GLModel`, `IsRelTree`, `TreeSequent`, `scomp`, and `TreeSequent.IsValid`. |
| `Papers.arxiv_2606_03484.SequentHelpers` | Tree-sequent constructors, label maps, freshness, and subformula closure lemmas. |
| `Papers.arxiv_2606_03484.Calculus` | $\mathsf{CSGL}$ (`CSGLProof`), derivations, soundness, rule schemata, $\Box\mathsf{L}'$, and Löb's axiom proof. |
| `Papers.arxiv_2606_03484.CalculusAdmissibility` | Height-preserving weakening admissibility and invertibility of $\to\mathsf{L}$, $\mathsf{4L}$, $\to\mathsf{R}$, $\Box\mathsf{L}$. |
| `Papers.arxiv_2606_03484.ProofSearch` | Saturation, stability, $\Box_{\mathsf{DB}}$, terminating `prove`, `CanProve`, and trace independence `EvalProve`. |
| `Papers.arxiv_2606_03484.CompTree` | Globally fresh `computationTree`, line-like/end-active invariants, and interior-slice preservation. |
| `Papers.arxiv_2606_03484.CompTreeBounds` | Diagonal-formula edge bound ($|\mathcal{T}| \le N$), sequent-size bound ($2N^2 + 3N$), and branch-length bound. |
| `Papers.arxiv_2606_03484.Completeness` | Semantic completeness of $\mathsf{CSGL}$, $\Box\mathsf{R}$ invertibility, cut admissibility, and Theorem 3.4(1)–(5). |
| `Papers.arxiv_2606_03484.Extraction` | Proof extraction (`true` runs), pruned `false` computation trees, counter-model extraction, and biconditionals. |
| `Papers.arxiv_2606_03484.ExtractionExamples` | Worked $\Box_{\mathsf{DB}}$, proof extraction, and 3-world counter-model extraction examples. |
| `Papers.arxiv_2606_03484.FormulaEncoding` | Prefix-free 3-bit Polish `encodeFormula` and polynomial-time subformula rank indexing. |
| `Papers.arxiv_2606_03484.LinearNested` | `LinearNestedSequent`, semantics, and round-trip translations with line tree sequents. |
| `Papers.arxiv_2606_03484.LinearNestedCalculus` | Extracted calculus `LNSCalcProof`, soundness, mutual translation with $\mathsf{CSGL}$, and extraction. |
| `Papers.arxiv_2606_03484.ComplexityMachine` | Deterministic DFS stack machine (`dfProveInit`, `dfProveStep`) and `ComputableInPolyTime` transitions. |
| `Papers.arxiv_2606_03484.ComplexityLineState` | Fixed-width `(N + 1) × N` line-sequent bit matrices and single-step transition lemmas. |
| `Papers.arxiv_2606_03484.Complexity` | Halting, exact equivalence with `prove`, quartic bound `dfSpacePoly`, `ComputableInPolySpace`, `InPSPACE`. |
| `Papers.arxiv_2606_03484.MainResults` | End-to-end characterization, `inPSPACE_glSet`, `linearization_complexity_summary`, and sanity witness. |

### Supporting Library Prerequisites

- `PaperLib.Logic.Modal.Correspondence`: modal Kripke formula semantics bridged in `Defs.lean`.
- `PaperLib.Computability.Complexity.PolySpaceLoop`: general polynomial-space `while`-loop
  simulation (`ComputableInPolySpace.evalWhileBool`, `InPSPACE`) over `Turing.FinTM2`.

## Source Correspondence

| Source Location | Lean Declaration(s) |
|:--- |:--- |
| Section 2 (`def:model`, `def:semantics`) | `Formula`, `GLModel`, `GLModel.Satisfies`, `Formula.IsValid`, `GLSet` |
| Section 3 (`def:seq-interp`, `fig:lab-calc`) | `TreeSequent`, `TreeSequent.SatisfiedBy`, `CSGLProof`, `CSGLProof.isValid` |
| Remark 3.2 (`rmk:box-left-premise`), Example 3.3 (`ex:lob-proof`) | `boxLPrimeRule`, `CSGLProof.boxLPrimeLeft`, `lobExampleProof` |
| Theorem 3.4 (`thm:tree-seq-properties`, `fig:admiss-rules-lab`) | `tree_sequent_calculus_properties`, `isInvertible_nonInitialRules`, `isHPAdmissible_wkRule`, `isAdmissible_cutRule` |
| Section 4 (`def:saturatedsequent`, `alg:Proof-search`) | `TreeSequent.IsSaturated`, `TreeSequent.IsStable`, `BoxDBSchematicRule`, `prove`, `CanProve`, `EvalProve` |
| Computation tree (`app:extra-material-sec-proof-search`) | `CompTreeNode`, `ComputationTree`, `computationTree`, `computationTree_isLineLike`, `computationTree_isEndActive` |
| Worked examples (`fig:proof-from-comp-tree`, `fig:eg-extract-proof`, `fig:failed-proof-search-counter-model`) | `compRuleStep_boxDB_example`, `egExtractCSGLProof`, `egFailCounterModel`, `not_satisfies_egFailCounterModel_root` |
| Theorem 4.6 (`lem:true-gives-proof`) | `exists_lineLike_endActive_proof_of_prove_eq_true`, `isValid_of_prove_eq_true` |
| Theorem 4.8 (`lem:false-gives-refute`) | `composedStableSequent`, `extractedCounterModel`, `exists_countermodel_of_prove_eq_false`, `not_isValid_of_prove_eq_false` |
| Theorem 4.9 (`thm:termination`) | `card_rel_le_of_mem_computationTree`, `size_le_of_mem_computationTree`, `branch_steps_le_of_computationTree`, `exists_whileHaltsAt_dfProve`, `computableInPolySpace_prove_initSequent`, `inPSPACE_proveAccepted`, `inPSPACE_glSet` |
| Linear nested sequents (`fig:lns-calc`) | `LinearNestedSequent`, `TreeSequent.toLNS`, `LNSCalcProof`, `LNSCalcProof.toCSGLProof`, `CSGLProof.toLNSCalcProof`, `lnsCalcProof_sound`, `lnsCalcProof_of_prove_eq_true` |
