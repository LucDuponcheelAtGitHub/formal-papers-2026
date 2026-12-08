# Formalization of `arXiv:2604.18403v1`: Nested Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability Rules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, construction, lemma, proposition, theorem, corollary, remark, and example in Tim S. Lyon and Eugenio Orlandelli, *Nested Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability Rules* (`arXiv:2604.18403v1`), placed inside `namespace Papers.arxiv_2604_18403` and exported through [`Papers/arxiv_2604_18403.lean`](Papers/arxiv_2604_18403/).

All theorems, counterwitnesses, and repairs are verified solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems. Four source discrepancies identified during verification (fixed-`ι` formula-interpretation equivalence, `dp` soundness under `S4 ∪ S(G) = S5` collapse, premise vs. conclusion reachability in `shift`, and consequence closure of `dd` under `{id, gpc 1 1}`) are proved via concrete counterexample theorems and repaired cleanly as detailed in [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records discrepancies identified during the Lean 4 formalization of Tim S. Lyon and Eugenio Orlandelli, *Nested Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability Rules* (`arXiv:2604.18403v1`, 2026). Every counterwitness and amended theorem below is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2604_18403`.

---

### Note 1: Formula-Interpretation Equivalence Requires Universal Quantification Over `ι` and Well-Namedness

- **Source location**: Proposition `prop:equiv-model-form-interp` (`body-nested-systems2.tex:74-76`, `arXiv:2604.18403v1`).
- **Source statement**: For every model `M`, assignment `σ`, world interpretation `ι`, and nested sequent `G` with root name `w`, `M, σ, ι ⊩ G` iff `M, ι(w), σ ⊩ fm(G)`.
- **Issue**:
  1. For a fixed world interpretation `ι`, the forward direction (`→`) does not hold when `G` has non-empty children. Sequent satisfaction `M, σ, ι ⊩ G` is an implication conditioned on `(ι(u), ι(v)) ∈ M.R` for tree edges `(u, v)` of `G` and evaluates children only at the designated worlds `ι(u)`, whereas `fm(G)` evaluates `□ fm(H)` universally over all `M.R`-successors of `ι(w)`. Thus `M, σ, ι ⊩ G` holds whenever `ι` maps a child onto an `M.R`-successor satisfying `P` while `P` does not hold at another `M.R`-successor (or whenever some edge of `G` fails to map into `M.R`).
  2. In the backward direction (`←`), constructing a single refuting interpretation `ι'` with `ι'(w) = ι(w)` from `M, ι(w), σ ⊮ fm(G)` requires `G` to be well-named (`G.WellNamed`, distinct component names across disjoint subtrees) so independent child refutations combine without name collisions.
- **Formal counterexample** (`Papers/arxiv_2604_18403/SequentSemantics.lean`):
  - `Papers.arxiv_2604_18403.prop_equiv_model_form_interp_counterexample` constructs a 3-world model `M` (`W := Fin 3`, `R := {(0, 1), (0, 2)}`, `P` true at `1` and false at `2`), the well-named nested sequent `G := .node 0 [] [] [.node 1 [] [P] []]`, and `ι := fun n ↦ if n = 0 then 0 else 1`, proving `G.WellNamed ∧ M.SeqSatisfies σ ι G ∧ ¬ M.Satisfies (ι G.name) σ G.fm`.
- **Formal repair** (`Papers/arxiv_2604_18403/SequentSemantics.lean`):
  - `Papers.arxiv_2604_18403.prop_equiv_model_form_interp_bwd` proves the unconditional backward direction `M.Satisfies (ι G.name) σ G.fm → M.SeqSatisfies σ ι G`.
  - `Papers.arxiv_2604_18403.prop_equiv_model_form_interp_repaired` proves the sharp equivalence for every well-named nested sequent `G`:
    `M.Satisfies (ι G.name) σ G.fm ↔ ∀ ι' : Name → M.W, ι' G.name = ι G.name → M.SeqSatisfies σ ι' G`.
  - `Papers.arxiv_2604_18403.seqValid_iff_valid_fm` deduces that nested-sequent validity (`SeqValid C G`) equals frame-class validity of `G.fm` (`ValidOnFrameClass (FrameClass C) G.fm`) whenever `G.WellNamed`.

---

### Note 2: Unsoundness of the Literal `dp` Side Condition Under `S4 ∪ S(G) = S5` Collapse

- **Source location**: Figure `fig:side-conditions` (`body-nested-systems2.tex:248-252`) and Theorem `thm:soundness-nested` (`body-nested-systems2.tex:468`, `arXiv:2604.18403v1`).
- **Source statement**: When `id ∈ C` and `dd ∉ C`, Figure `fig:side-conditions` defines `†₃(C)` for `dp` as `w ~>^{L} u` with `L := L_{S4 ∪ S(G)}(fwd)` (and symmetrically `L := L_{S4 ∪ S(G)}(bwd)` when `dd ∈ C` and `id ∉ C`). The proof of `thm:soundness-nested` (`body-nested-systems2.tex:468`) invokes Lemma `lem:S4-with-S(G)-is-S4-or-S5` (`body-grammar-prelims2.tex:39-50`) and states that the `L_{S5}` case is similar to `L_{S4}`.
- **Issue**:
  - When `C` induces `S4 ∪ S(G) = S5` (for example, Euclideanity `gpc 1 1 ∈ C`) without enforcing symmetry of `R` or both `id` and `dd`, the language `L_{S4 ∪ S(G)}(fwd)` equals `Σ*`, so `[.bwd] ∈ L_{S4 ∪ S(G)}(fwd)` (and `[.fwd] ∈ L_{S4 ∪ S(G)}(bwd)`).
  - Consequently, the literal side condition allows `dp` to move a term backwards from child `1` to parent `0` under `{id, gpc 1 1}` (or forwards from `0` to `1` under `{dd, gpc 1 1}`), making `[E(a)]₀, [a]₁` derivable under `{id, gpc 1 1}` (and `[a]₀, [E(a)]₁` derivable under `{dd, gpc 1 1}`), whereas non-symmetric 2-world Euclidean frames satisfy `{id, gpc 1 1}` with `D(0) = ∅, D(1) = {0}` (and `{dd, gpc 1 1}` with `D(0) = {0}, D(1) = ∅`) and provide countermodels to these sequents.
- **Formal counterexamples & non-vacuity** (`Papers/arxiv_2604_18403/Soundness.lean`):
  - `Papers.arxiv_2604_18403.exists_nontrivial_frame_id_gpc11` and `Papers.arxiv_2604_18403.exists_nontrivial_frame_dd_gpc11` exhibit nontrivial 2-world frames in `FrameClass {.id, .gpc 1 1}` and `FrameClass {.dd, .gpc 1 1}`.
  - `Papers.arxiv_2604_18403.erratum2_literal_unsound_id` proves that for `C := {.id, .gpc 1 1}` and `G := .node 0 [] [.existsPred (.con ())] [.node 1 [.con ()] [] []]`, `G.WellNamed ∧ Derivable C .literal 3 G ∧ ¬ SeqValid C G`.
  - `Papers.arxiv_2604_18403.erratum2_literal_unsound_dd` proves that for `C := {.dd, .gpc 1 1}` and `G := .node 0 [.con ()] [] [.node 1 [] [.existsPred (.con ())] []]`, `G.WellNamed ∧ Derivable C .literal 3 G ∧ ¬ SeqValid C G`.
- **Formal repair** (`Papers/arxiv_2604_18403/{Propagation,Calculus,Soundness,Completeness}.lean`):
  - `DpMode.repaired` replaces `L_{S4 ∪ S(G)}(fwd)` / `L_{S4 ∪ S(G)}(bwd)` in `dpSideCond` by the sequential Kleene-star closures `kleeneFwd C` (`(L_{S(G)}(fwd))*`) and `kleeneBwd C` (`(L_{S(G)}(bwd))*`), preserving `M.D (ι w₀) ⊆ M.D (ι u₀)` along every word in the language.
  - `Papers.arxiv_2604_18403.thm_soundness_repaired` proves unconditional soundness for `DpMode.repaired` across all `C : Set FrameCond`.
  - `Papers.arxiv_2604_18403.thm_soundness_literal_of_balanced` proves that `DpMode.literal` remains sound whenever `id ∈ C ↔ dd ∈ C` or `S4 ∪ S(G)` does not collapse to `S5`.
  - Completeness (`Papers.arxiv_2604_18403.thm_completeness_nested`, `thm_completeness_formula`) holds in both `DpMode.literal` and `DpMode.repaired`.

---

### Formalization note 3a: Premise Reachability vs. Conclusion Reachability in `shift`

- **Source location**: Figure `fig:admiss-rules` (`body-proof-prop2.tex:121-132`) and Lemma `lem:shift-admiss` (`body-proof-prop2.tex:299-357`, `arXiv:2604.18403v1`).
- **Source statement**: The `shift` rule transfers a child `[H]_u` from parent `w` to target `v` under the side condition `†(C) := w ~>^{L_{S(G)}(fwd)} v`. Both Figure `fig:admiss-rules` and the inductive permutation proof (`body-proof-prop2.tex:305-327`) treat this reachability condition as holding in the premise sequent `G₀` (`PG(G₀) ⊨ w ~>^{L_{S(G)}(fwd)} v`).
- **Issue**: Shifting `[H]_u` from `w` to `v` removes the tree edge `(w, u)` in the conclusion `G₁`. A premise path from `w` to `v` in `PG(G₀)` can traverse the very edge `(w, u)` being removed — for instance when `v = w`, `C := {.gpc 1 0, .gpc 0 2}`, and `G₀ := [◇(P ∨ ¬̇P), [∅]₁]₀`, where `0 ~>^{fwd} 1 ~>^{bwd} 0` yields `[.fwd, .bwd] ∈ L_{S(G)}(fwd)` in `PG(G₀)` whereas `G₁ = [◇(P ∨ ¬̇P)]₀` has no edges and is invalid. Even if `v ≠ w`, the permutation of `dia` with `shift` (`body-proof-prop2.tex:327`) replaces `(u, u')` with `u ~>^{L} v` and therefore cannot recover removed paths if `w ~>^{L} v` depended on `(w, u)`.
- **Formal counterexample** (`Papers/arxiv_2604_18403/ShiftAndEBR.lean`):
  - `Papers.arxiv_2604_18403.erratum3a_premise_shift_unsound` proves that for `C := {.gpc 1 0, .gpc 0 2}` and `G₀ := .node 0 [] [(P ∨ ¬̇P).dia] [.node 1 [] [] []]`, `G₀` is well-named, satisfies the premise reachability condition `G₀.PropPathLang 0 ((ofGpcSet (gpcSet C)).lang [.fwd]) 0`, and satisfies `Derivable C .repaired 2 G₀`, yet `¬ SeqValid C (G₀.shiftChild 0 1 0)` and `¬ Provable C .repaired (G₀.shiftChild 0 1 0)`.
- **Formal repair** (`Papers/arxiv_2604_18403/{ShiftPaths,ShiftAndEBR,CutEliminationCases,CutElimination}.lean`):
  - Requiring reachability `(G.shiftChild w u₁ v).PropPathLang w ((ofGpcSet (gpcSet C)).lang [.fwd]) v` in the **conclusion** yields height-preserving admissibility `Papers.arxiv_2604_18403.lem_shift_admiss` (and `lem_shift_admiss_box_child`) in `DpMode.repaired`, and is sufficient for every modal cut-elimination reduction in `thm_cut_elim`.

---

### Formalization note 3b: Consequence Closure Does Not Exclude `S4 ∪ S(G) = S5` When `dd ∉ C`

- **Source location**: Lemma `lem:shift-admiss` (`body-proof-prop2.tex:351-352`) and Remark `rmk:axs-closed-under-consequence` (`body-prelims2.tex:186-188`, `arXiv:2604.18403v1`).
- **Source statement**: In the `dp` case of `lem:shift-admiss`, assuming `id ∈ C` and `dd ∉ C`, the proof cites `lem:S4-with-S(G)-is-S4-or-S5` and `rmk:axs-closed-under-consequence` to rule out `L_{S4 ∪ S(G)}(fwd) = L_{S5}(fwd)`.
- **Issue**: A set of frame conditions `C` can induce `L_{S4 ∪ S(G)}(fwd) = L_{S5}(fwd)` while `FrameClass C` still contains non-symmetric frames not satisfying `dd`. For `C := {.id, .gpc 1 1}`, `S4 ∪ S(G)` collapses to `S5`, yet the 2-world Euclidean increasing-domain frame `W = {0, 1}`, `R = {(0, 1), (1, 1)}`, `D(0) = ∅`, `D(1) = {0}` belongs to `FrameClass C` without satisfying `dd`, so `FrameCond.dd ∉ FrameCond.closure C`.
- **Formal counterexample** (`Papers/arxiv_2604_18403/ShiftAndEBR.lean`):
  - `Papers.arxiv_2604_18403.erratum3b_closure_not_dd_of_id_gpc11` proves under standard Lean axioms that for `C := {.id, .gpc 1 1}`, `(s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s5.lang [.fwd]` while `FrameCond.dd ∉ FrameCond.closure.{0, 0} C`.
- **Formal repair** (`Papers/arxiv_2604_18403/{ShiftPaths,ShiftAndEBR}.lean`):
  - Under `DpMode.repaired` (Note 2), `dpSideCond` uses `kleeneFwd` / `kleeneBwd` instead of `L_{S4 ∪ S(G)}`, so `dpSideCond_shiftChild` (`ShiftPaths.lean`) and `lem_shift_admiss` (`ShiftAndEBR.lean`) lift `dp` directly without relying on `L_{S4 ∪ S(G)} ≠ L_{S5}`.

## Source & Attribution

- **Title**: *Nested Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability Rules*
- **Author(s)**: Tim S. Lyon, Eugenio Orlandelli
- **Copyright**: Copyright © 2026 Tim S. Lyon, Eugenio Orlandelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18403 (`arXiv:2604.18403v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Canonical Foundations Used

The formalization builds directly on canonical shared declarations from `Mathlib` and `PaperLib`:

- `Papers.arxiv_2604_18403.Prerequisites.Logic.Modal.PathConditions`: `SetRel.PathLetter` (`fwd`, `bwd`), `SetRel.PathWord`, `SetRel.PathWord.converse`, `SetRel.PathRule`, `SetRel.PathGrammar`, `SetRel.PathGrammar.ofGpcSet`, `SetRel.PathGrammar.Step`, `SetRel.PathGrammar.Derives`, `SetRel.PathGrammar.lang`, `SetRel.PathGrammar.IsSymm`, `SetRel.letterRel`, `SetRel.wordRel`, `SetRel.GpcSatisfied`, and `SetRel.IsGpcFrame`.
- `PaperLib.Logic.Modal.Correspondence`: `SetRel.IsSerial`.

## Module Inventory (30 Submodules + Umbrella)

| Module | File | Role |
|:--- |:--- |:--- |
| `Papers.arxiv_2604_18403` | [`../arxiv-2604.18403.lean`](Papers/arxiv_2604_18403/) | Root export umbrella importing all 30 submodules |
| `.Syntax` | [`Syntax.lean`](Papers/arxiv_2604_18403/Syntax.lean) | Locally nameless NNF terms/formulas, `neg`, `length`, `subst`, `openAt`, `absAt`, `freeVars` |
| `.PathGrammars` | [`PathGrammars.lean`](Papers/arxiv_2604_18403/PathGrammars.lean) | `s4`, `s5`, language characterizations, `lem:S4-with-S(G)-is-S4-or-S5` |
| `.SyntaxOps` | [`SyntaxOps.lean`](Papers/arxiv_2604_18403/SyntaxOps.lean) | Commutation laws, literals, `weakenAt`, `swap01`, `boxIter`, `diaIter`, `boxedChain`, `IsPropTaut` |
| `.Semantics` | [`Semantics.lean`](Papers/arxiv_2604_18403/Semantics.lean) | `Frame`, `Model`, `FrameCond`, `FrameClass`, `closure`, `Satisfies`, `QML`, `prop:eq-sat-global` |
| `.HilbertCalculus` | [`HilbertCalculus.lean`](Papers/arxiv_2604_18403/HilbertCalculus.lean) | `Formula.reindexBVar`, `Formula.subst0With1`, `HProof` (`H Q°.K(C)`), `HProof.sound`, `UI°` witnesses, nontrivial multi-condition model witness |
| `.NestedSequent` | [`NestedSequent.lean`](Papers/arxiv_2604_18403/NestedSequent.lean) | `NestedSequent`, `WellNamed`, `components`, `names`, `vertices`, `edges`, `findNode?`, `subst`, `renameName` |
| `.SequentOps` | [`SequentOps.lean`](Papers/arxiv_2604_18403/SequentOps.lean) | Local node operations `mapNode`, `mapLocal`, `addForm`, `addTerm`, `setForms`, `setSig` |
| `.SequentTreeOps` | [`SequentTreeOps.lean`](Papers/arxiv_2604_18403/SequentTreeOps.lean) | Child attachment `addChild` and structural invariants |
| `.NodeEqv` | [`NodeEqv.lean`](Papers/arxiv_2604_18403/NodeEqv.lean) | Node-wise multiset equivalence `NodeEqv` and congruences |
| `.Propagation` | [`Propagation.lean`](Papers/arxiv_2604_18403/Propagation.lean) | `gpcSet`, `kleeneFwd`, `kleeneBwd`, `PropPath`, `PropPathLang`, `lem_reversing_paths`, Example 3.1 |
| `.SequentSemantics` | [`SequentSemantics.lean`](Papers/arxiv_2604_18403/SequentSemantics.lean) | `Model.SeqSatisfies`, `SeqValid`, `NestedSequent.fm`, Note 1 counterexample & repair |
| `.Calculus` | [`Calculus.lean`](Papers/arxiv_2604_18403/Calculus.lean) | `DpMode` (`literal`/`repaired`), `dpSideCond`, `Derivable`, `Provable`, Example 3.2, Remark 3.1 |
| `.Soundness` | [`Soundness.lean`](Papers/arxiv_2604_18403/Soundness.lean) | Lemmas 3.4–3.5, `thm_soundness_repaired`, `thm_soundness_literal_of_balanced`, Note 2 witnesses |
| `.ProofSearch` | [`ProofSearch.lean`](Papers/arxiv_2604_18403/ProofSearch.lean) | Fair bottom-up proof search `stepChildren`, `stepChildren_sound`, `unprovableBranch`, saturation |
| `.Countermodel` | [`Countermodel.lean`](Papers/arxiv_2604_18403/Countermodel.lean) | `branchTermRel`, canonical `countermodel`, predicate consistency, `countermodel_in_frameClass` |
| `.Completeness` | [`Completeness.lean`](Papers/arxiv_2604_18403/Completeness.lean) | Truth lemma `countermodel_truth`, `countermodel_refutes_root`, `thm_completeness_nested`, formula corollary |
| `.SequentSplit` | [`SequentSplit.lean`](Papers/arxiv_2604_18403/SequentSplit.lean) | `Formula.neg_ne_self`, edit commutations, `eraseForm`, `eraseTerm`, `NodeEqv` splitting/cancellation |
| `.MergeOps` | [`MergeOps.lean`](Papers/arxiv_2604_18403/MergeOps.lean) | Child lookup invariants and target-node merging `mergeInto` |
| `.DetachOps` | [`DetachOps.lean`](Papers/arxiv_2604_18403/DetachOps.lean) | Direct child detachment `removeChild` and structural invariants |
| `.ShiftOps` | [`ShiftOps.lean`](Papers/arxiv_2604_18403/ShiftOps.lean) | `nec`, `shiftChild` (`shift`), `mergeChild` (`ec`), vertex/edge laws, `ec` path lifting |
| `.ShiftComm` | [`ShiftComm.lean`](Papers/arxiv_2604_18403/ShiftComm.lean) | Local multiset commutations of `shiftChild` with `addForm`, `addTerm`, `addChild` |
| `.ShiftPaths` | [`ShiftPaths.lean`](Papers/arxiv_2604_18403/ShiftPaths.lean) | Propagation-path and repaired `dpSideCond` lifting across `shiftChild` (Formalization note 3a) |
| `.Substitution` | [`Substitution.lean`](Papers/arxiv_2604_18403/Substitution.lean) | `Derivable.rename_fresh_child`, `lem_generalized_id`, `lem_ps_admiss` |
| `.Weakening` | [`Weakening.lean`](Papers/arxiv_2604_18403/Weakening.lean) | `lem_ew_admiss`, `lem_nec_admiss`, `lem_wk_admiss`, `lem_tw_admiss` |
| `.Invertibility` | [`Invertibility.lean`](Papers/arxiv_2604_18403/Invertibility.lean) | Height-preserving invertibility `lem_*_inver` for all 14 non-initial rules and `lem_hp_inver` |
| `.Contraction` | [`Contraction.lean`](Papers/arxiv_2604_18403/Contraction.lean) | `lem_tc_admiss`, `lem_ctr_admiss`, `lem_ec_admiss` (and variants) |
| `.ShiftAndEBR` | [`ShiftAndEBR.lean`](Papers/arxiv_2604_18403/ShiftAndEBR.lean) | `lem_shift_admiss`, Formalization notes 3a–3b counterwitnesses, `theoremEBR` |
| `.CutEliminationCases` | [`CutEliminationCases.lean`](Papers/arxiv_2604_18403/CutEliminationCases.lean) | Case 1 (`cut_ax_*`), Case 2 (`cut_classify_step`), Case 3 (`cut_principal_*`) reductions |
| `.CutElimination` | [`CutElimination.lean`](Papers/arxiv_2604_18403/CutElimination.lean) | Lexicographic cut-elimination `thm_cut_elim_derivable`, `thm_cut_elim`, `cut_admiss_nodeEqv` |
| `.EqualityRules` | [`EqualityRules.lean`](Papers/arxiv_2604_18403/EqualityRules.lean) | `prop_sym`, `prop_tra_provable`, `prop_id_axs`, `prop_admiss_equality_rules` (`grp_≠`) |

## Paper-to-Lean Correspondence

| Paper Reference | Topic | Lean 4 Declaration(s) | Notes |
|:--- |:--- |:--- |:--- |
| §2.1 (`body-prelims2.tex:4-12`) | Locally nameless NNF language `L`, `neg`, `length`, substitution | `Term`, `ScopedTerm`, `Formula`, `Formula.neg`, `Formula.length`, `Formula.subst`, `Formula.openAt`, `Formula.absAt`, `Formula.freeVars` | `Syntax.lean`, `SyntaxOps.lean` |
| §2.1 (`def:frame`, `def:model`) | Normal constant-outer-domain frames and models with locally rigid constants | `Frame`, `Model`, `Model.Satisfies`, `ValidOnFrameClass`, `Model.satisfies_existsPred_iff` | `Semantics.lean` |
| §2.1 (`prop:eq-sat-global`) | Global rigidity and truth invariance of equality literals on connected components | `Model.IsConnected`, `prop_eq_sat_global_one`, `prop_eq_sat_global_two` | `Semantics.lean` |
| §2.1 (`fig:axioms-baselog`, `fig:axioms-related-conditions`, `rmk:axs-closed-under-consequence`) | Hilbert system `H Q°.K(C)`, frame conditions, consequence closure, soundness | `FrameCond`, `FrameClass`, `FrameCond.closure`, `QML`, `HProof`, `HProof.sound`, `HProof.axUI0_named`, `HProof.axUI0_neq_self`, `exists_nontrivial_model_all_conds` | `Semantics.lean`, `HilbertCalculus.lean`; `HProof.ebr` uses `boxedChain` (`SyntaxOps.lean`) matching `BR(n + 1)` |
| §2.2 (`def:grammar`, `def:semi-thue-deriv-lang`) | Semi-Thue path grammars `S4`, `S5`, `S(G)` and languages | `s4`, `s5`, `SetRel.PathGrammar.ofGpcSet`, `mem_s4_lang_iff`, `s5_lang_eq_univ` | `PathGrammars.lean` + `Papers.arxiv_2604_18403.Prerequisites.Logic.Modal.PathConditions` |
| §2.2 (`lem:S4-with-S(G)-is-S4-or-S5`) | Converse closure of `S(G)` and `S4 ∪ S(G) ∈ {S4, S5}` dichotomy | `mem_ofGpcSet_lang_converse_iff`, `s4_union_ofGpcSet_lang_eq` | `PathGrammars.lean` |
| §3.1 (`definition:tns`, `def:sequent-semantics`, `fm`) | Nested sequents, trees `tr(G)`, sequent satisfaction, formula interpretation | `NestedSequent`, `WellNamed`, `vertices`, `edges`, `NodeEqv`, `Model.SeqSatisfies`, `SeqValid`, `NestedSequent.fm` | `NestedSequent.lean`, `NodeEqv.lean`, `SequentSemantics.lean` |
| §3.1 (`prop:equiv-model-form-interp`) | Model vs. formula-interpretation equivalence | `prop_equiv_model_form_interp_bwd`, `prop_equiv_model_form_interp_counterexample`, `prop_equiv_model_form_interp_repaired`, `seqValid_iff_valid_fm` | **Note 1** (`## Formalization Notes`) |
| §3.1 (`def:propagation-graph`, `def:propagation-path`, `lem:reversing-paths`, `ex:propagation-graph-path`) | Propagation graphs `PG(G)`, propagation paths, path reversal, Example 3.1 | `gpcSet`, `kleeneFwd`, `kleeneBwd`, `NestedSequent.PropPath`, `NestedSequent.PropPathLang`, `lem_reversing_paths`, `ex_propagation_graph_path` | `Propagation.lean` |
| §3.1 (`fig:nested-calculi`, `fig:side-conditions`, `def:nested-systems`, `rmk:all-rule-subsumes-EBR`, Ex. 3.2) | Nested calculi `NQ°.K(C)`, side conditions, BF/CBF examples, Remark 3.1 | `DpMode`, `dpSideCond`, `Derivable`, `Provable`, `ex_bf_derivable`, `ex_cbf_derivable`, `rmk_all_rule_subsumes_EBR` | `Calculus.lean` |
| §3.2 (`lem:paths-implies-edge-in-model`, `lem:paths-imply-relation`, `thm:soundness-nested`) | Path-to-edge soundness and soundness of `NQ°.K(C)` | `lem_paths_implies_edge_in_model`, `lem_paths_imply_relation`, `thm_soundness_repaired`, `provable_repaired_sound`, `validOnFrameClass_of_provable_repaired`, `thm_soundness_literal_of_balanced`, `erratum2_literal_unsound_id`, `erratum2_literal_unsound_dd`, `exists_nontrivial_frame_id_gpc11`, `exists_nontrivial_frame_dd_gpc11` | `Soundness.lean`; **Note 2** (`## Formalization Notes`) |
| §3.2 & App. A.2 (`thm:completeness-nested`) | Fair proof search, canonical countermodel extraction, truth lemma, completeness | `stepChildren`, `stepChildren_sound`, `unprovableBranch`, `countermodel`, `countermodel_in_frameClass`, `countermodel_truth`, `countermodel_refutes_root`, `thm_completeness_nested`, `thm_completeness_formula` | `ProofSearch.lean`, `Countermodel.lean`, `Completeness.lean` |
| §4.1 (`lem:generalized-id`, `lem:ps-admiss`) | Generalized initial axioms and hp-admissibility of substitution | `lem_generalized_id`, `lem_ps_admiss` | `Substitution.lean` |
| §4.1 (`lem:wk-admiss`) | Height-preserving external weakening, necessitation, formula/term weakening | `lem_ew_admiss`, `lem_nec_admiss`, `lem_wk_admiss`, `lem_tw_admiss` | `Weakening.lean` |
| §4.1 (`lem:hp-inver`) | Height-preserving invertibility of all 14 non-initial rules | `lem_or_inver`, `lem_and_inver_left`, `lem_and_inver_right`, `lem_all_inver`, `lem_box_inver`, `lem_ex_inver`, `lem_dia_inver`, `lem_nidref_inver`, `lem_idrep_inver`, `lem_drep_inver`, `lem_idrig_inver`, `lem_dp_inver`, `lem_d_inver`, `lem_ne_inver`, `lem_cd_inver`, `lem_hp_inver` | `Invertibility.lean` |
| §4.1 (`lem:ec-admiss`) | Height-preserving term, formula, and sibling contraction | `lem_tc_admiss`, `lem_tc_admiss_of_mem`, `lem_ctr_admiss`, `lem_ctr_admiss_of_mem`, `lem_ec_admiss`, `lem_ec_admiss_child` | `Contraction.lean` |
| §4.1 (`lem:shift-admiss`, `fig:admiss-rules`) | Height-preserving `shift` admissibility | `lem_shift_admiss`, `lem_shift_admiss_box_child`, `erratum3a_premise_shift_unsound`, `erratum3b_closure_not_dd_of_id_gpc11` | `ShiftAndEBR.lean`; **Formalization notes 3a & 3b** (`## Formalization Notes`) |
| §4.1 (`theoremEBR`) | Admissibility of the Extended Barcan Rule (`EBR`) | `boxedChain`, `theoremEBR` | `SyntaxOps.lean`, `ShiftAndEBR.lean` |
| §4.2 (`thm:cut-elim`) | Syntactic cut-elimination in `NQ°.K(C)` (`DpMode.repaired`) | `cut_ax_left`, `cut_ax_right`, `cut_classify_step`, `cut_principal_*`, `thm_cut_elim_derivable`, `thm_cut_elim`, `cut_admiss_nodeEqv` | `CutEliminationCases.lean`, `CutElimination.lean` |
| §4.2.1 (`prop:sym`, `prop:id-axs`, `prop:admiss-equality-rules`) | Admissibility of `sym_≠`, `tra_≠`, equality axioms, and `grp_≠` | `prop_sym_derivable`, `prop_sym_provable`, `prop_tra_derivable`, `prop_tra_provable`, `prop_sym`, `prop_id_axs_eq_refl`, `prop_id_axs_rep`, `prop_id_axs`, `prop_admiss_equality_rules` | `EqualityRules.lean` |

## Verification

All 30 modules and [`../arxiv-2604.18403.lean`](Papers/arxiv_2604_18403/) depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_18403'
```
