# arXiv:2602.06253v1 — Second-Order (Intuitionistic) Tense Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2602.06253v1` (*"The proof theory and semantics of second-order (intuitionistic) tense logic"*, Justus Becker, Anupam Das, Sonia Marin, Paaras Padhiar) in Lean 4 inside `namespace Papers.arxiv_2602_06253`.

## Source & Attribution

- **Title**: *The proof theory and semantics of second-order (intuitionistic) tense logic*
- **Author(s)**: Justus Becker, Anupam Das, Sonia Marin, Paaras Padhiar
- **Copyright**: Copyright © 2026 Justus Becker, Anupam Das, Sonia Marin, Paaras Padhiar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06253 (`arXiv:2602.06253v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source discrepancies & repairs**: Five source discrepancies discovered during formalization are logged in [Formalization Notes](#formalization-notes) with explicit Lean counterexamples and sharp repairs (`SOIKt.tex:383-384`, `CutElim.tex:84-88`, `CutElim.tex:134`, `semantics.tex:39`, `labelled-proofs-axiomat.tex:1337-1341, 1479`). All downstream theorems, grand tours, and cut-admissibility results are proved intact using the repaired statements.
- **Section 8.2 / Section 9 remarks**: Section 8.2's cut-free `LabIKt2` derivation of `¬¬□⊥ → □⊥` illustrating non-analyticity via `■` is formalized (`labIKt2_dne_box_bot_example`). The informal discussion in Section 8.2 and Section 9 (sublogics, modal lambda calculi, global modality `⊞`) contains no formal theorems.

## Module Map

- [Papers/arxiv_2602_06253.lean](Papers/arxiv_2602_06253/) — Public entrypoint re-exporting all 16 leaf modules.
- [Syntax.lean](Papers/arxiv_2602_06253/Syntax.lean) — Section 2.1: negative-fragment formula syntax (`Formula`), de Bruijn substitution (`psubst`, `subst0`, `substProp`), `ClosedAt`/`IsClosed`, `propSyms`, impredicative connectives (`bot`, `neg`, `top`, `or`, `and`, `iff`, `ex`, `dia`, `bdia`), Gödel–Gentzen translation `negTrans`, and `Countable`/`LinearOrder` instances.
- [AxiomaticsCore.lean](Papers/arxiv_2602_06253/AxiomaticsCore.lean) — Section 2.2: expanded diamond language `FormulaDia` and `IKt2DiaProvable`, diamond definability equivalences (`dia_iff_so_dfn`, `bdia_iff_so_dfn`), redundancy equivalence `ikt2Core_iff_ikt2`, box/black-box duality (`ikt2_swapBox`), and symbol renaming (`ikt2_renameProp`).
- [AxiomaticsProps.lean](Papers/arxiv_2602_06253/AxiomaticsProps.lean) — Sections 2.2–2.4: derived intuitionistic modal/quantifier helper library, Barcan-style distributivity (`ikt2_box_dist_forall`, `ikt2_forall_dist_box`), repaired Proposition 2.11 (`ikt2_dia_imp_repaired`, `ikt2_bdia_imp_repaired`), classical axiomatic calculus `Kt2Provable`, and classical modal/De Morgan dualities.
- [Semantics.lean](Papers/arxiv_2602_06253/Semantics.lean) — Sections 3.1–3.4: birelational structures & Henkin models (`BirelStruct`, `BirelModel`, `ikt2_sound_birel`), constant-domain predicate models (`PredStruct`, `PredModel`, `birelCollapse`, `birel_valid_to_pred_valid`, `ikt2_sound_pred`), classical relational models (`RelStruct`, `RelModel`, `kt2_sound_rel`), and counterexamples to literal Proposition 2.11 items 5–6 (`not_kt2_prop_IK_thm_5_literal`, `not_kt2_prop_IK_thm_6_literal`) and literal birelational `□` forcing (`BirelStruct.satLiteral`, `not_birel_satLiteral_mono_and_sound`).
- [SequentCalculi.lean](Papers/arxiv_2602_06253/SequentCalculi.lean) — Section 4.1: labelled syntax (`WorldSym`, `RelAtom`, `LabFormula`, `RelCtx`, `Cedent`), labelled calculi `LabKt2`, `LabIKt2`, `MLabIKt2`, and `LabIKt2DNE`, closedness invariants, cut monotonicity, and embeddings.
- [SequentAdmissibility.lean](Papers/arxiv_2602_06253/SequentAdmissibility.lean) — Sections 4.2–4.4: weakening, contraction, world/propositional equivariance, set-level cedent transfer, Lemma 4.3 (`labIKt2_simbotrule`), Lemma 4.4 (`mlabIKt2_to_labIKt2`), Proposition 4.5 (`mlabIKt2_to_labIKt2_formula`), and cut-free proof examples (`labIKt2_diaimpbox_example`, `labIKt2_forall_box_example`, `labIKt2_dne_box_bot_example`).
- [ClassicalCompleteness.lean](Papers/arxiv_2602_06253/ClassicalCompleteness.lean) — Section 5: countable fair activity enumeration (`ClassActivity`), proof-search branch, limit disjointness (`classBranch_disjoint`), partial valuation & possible extensions (`classical_compatibility`), canonical model (`counterRelModel_isComprehensive`, `counterRelModel_refutes`), and `classical_cut_free_completeness`.
- [IntuitionisticCompleteness.lean](Papers/arxiv_2602_06253/IntuitionisticCompleteness.lean) — Section 6: infinite sequents, countable left proof-search activities (`IntActivity`), proof-search tree (`TreeNode`, `nodeAt`) with Finite Core Reduction (`TreeNode.core`, `TreeNode.coreRed`) repairing `CutElim.tex:84-88` (witnessed by `erratum_unstratified_propSyms_eq_univ`), literal `∀ τ ⊑ σ` counterexample (`not_tree_partial_boxL_literal`), canonical constant-domain `PredModel` (`counterPredModel`), `intuitionistic_cut_free_completeness`, and `birel_cut_free_completeness`.
- [NegativeTranslation.lean](Papers/arxiv_2602_06253/NegativeTranslation.lean) — Section 8.1: negativity lemmas (Lemma 8.3), double-negation stability (`ikt2_neg2_negTrans_iff`, `ikt2_bot_iff_negTrans_bot`), substitution coherence (`ikt2_negTrans_subst0_iff`), and `kt2_negTrans_sound` (Theorem 8.2).
- [Polytrees.lean](Papers/arxiv_2602_06253/Polytrees.lean) — Section 7.1: polytree relational contexts (`IsPolytreeRel`, `IsPolytreeSeq`), tree-like calculi (`TreeLabIKt2`, `TreeLabKt2`), and Lemma 7.2 (`labIKt2_tree_like`, `labKt2_tree_like`).
- [FormulaInterpretation.lean](Papers/arxiv_2602_06253/FormulaInterpretation.lean) — Section 7.1: polytree component excision (`relWithout`, `relComponent`), `lfm`, `rfm`, `cfm`, `ifm`, closedness, weakening, and component splitting.
- [FormulaContexts.lean](Papers/arxiv_2602_06253/FormulaContexts.lean) — Sections 7.2–7.3: paired conjunction/implication contexts (`FormulaCtx`), generalized modal/quantifier context lemmas (`ikt2_impCtx_nec`, `ikt2_impCtx_kBox`, `ikt2_ctx_kDia`, `ikt2_ctx_fsDiaBox`, `ikt2_ctx_interDiaBox`, `ikt2_impCtx_gen`), `fm_ctx`, `fm_ctx_two`, and polytree crossing/collapse lemmas.
- [IntuitionisticAxiomaticSoundness.lean](Papers/arxiv_2602_06253/IntuitionisticAxiomaticSoundness.lean) — Section 7.4: local soundness for all `LabIKt2` rules, `treeLabIKt2_ifm_sound`, `labIKt2_ifm_sound` (Lemma 7.17), and `labIKt2_axiomatic_soundness` (Theorem 7.1 item 1).
- [LabIKt2DNEInterpretation.lean](Papers/arxiv_2602_06253/LabIKt2DNEInterpretation.lean) — Section 7.5: negated right cedents (`negCedent`), `TreeLabIKt2DNE`, `labIKt2DNE_tree_like`, `Kt2` local soundness of `∀_r` and `(¬¬)`, and `labIKt2DNE_ifm_sound`.
- [ClassicalAxiomaticSoundness.lean](Papers/arxiv_2602_06253/ClassicalAxiomaticSoundness.lean) — Section 7.5: `labKt2_to_labIKt2DNE` (Lemma 7.33), `kt2_neg_lfm_negCedent_iff_rfm`, counterexample to literal Lemma 7.32 (`not_kt2_cfm_literal`) and sharp repairs (`labKt2_neg_lfm_sound`, `labKt2_cfm_sound_empty_lhs`, `labKt2_cfm_sound_empty_rel`), and `labKt2_axiomatic_soundness` (Theorem 7.1 item 2).
- [MainTheorems.lean](Papers/arxiv_2602_06253/MainTheorems.lean) — Main theorems, grand tours, unprovability witness, and non-vacuity / separation witnesses.

## Key Theorems & Paper Correspondence

| Paper Reference | Lean Declaration (`Papers.arxiv_2602_06253`) | Description |
| :--- | :--- | :--- |
| Theorem 2.7 | `dia_iff_so_dfn`, `bdia_iff_so_dfn` | Impredicative diamond definitions recover `IKt2Dia` |
| Remark 2.5 | `ikt2Core_iff_ikt2` | Redundancy of the four explicit diamond axioms |
| Proposition 2.11 (1–4, 5'–6') | `AxiomaticsProps.lean` (`ikt2_dia_imp_repaired`, `ikt2_bdia_imp_repaired`) | Derived `IKt` principles (repaired items 5–6; see [Formalization Notes](#formalization-notes)) |
| Theorem 3.5, Proposition 3.11 | `ikt2_sound_birel`, `birel_valid_to_pred_valid`, `ikt2_sound_pred` | Intuitionistic soundness over birelational & predicate models |
| Theorem 3.15 | `kt2_sound_rel` | Classical soundness over relational models |
| Lemma 4.3, Proposition 4.5 | `labIKt2_simbotrule`, `mlabIKt2_iff_labIKt2_formula` | Admissible `⊥_l` and single-/multi-succedent equivalence |
| Section 4 (`labelledPT.tex:210`) | `not_labIKt2_cutFree_bot_to_prop` | Unprovability of disconnected `∅ \| v : ⊥ ⇒ w : P` |
| Theorem 5.1 | `classical_cut_free_completeness` | Cut-free completeness of `LabKt2` over `RelModel` |
| Theorem 6.1, Corollary 6.2 | `intuitionistic_cut_free_completeness`, `birel_cut_free_completeness` | Cut-free completeness of `MLabIKt2`/`LabIKt2` over `PredModel` & `BirelModel` |
| Lemma 7.2, Theorem 7.1 | `labIKt2_tree_like`, `labKt2_tree_like`, `labIKt2_axiomatic_soundness`, `labKt2_axiomatic_soundness` | Polytree restructuring & axiomatic soundness (`IKt2`, `Kt2`) |
| Classical Soundness & Completeness | `soundness_completeness_classical` | `Kt2 ⊢ A ↔ ∀ R, R.IsComprehensive → R.Valid A` |
| Intuitionistic Soundness & Completeness | `soundness_completeness_intuitionistic`, `soundness_completeness_intuitionistic_pred` | `IKt2 ⊢ A ↔ ∀ B, B.IsComprehensive → B.Valid A` |
| Cut-Admissibility (Hauptsatz) | `hauptsatz_classical`, `hauptsatz_intuitionistic`, `hauptsatz_mlabIKt2` | Cut-admissibility for `LabKt2`, `LabIKt2`, `MLabIKt2` |
| Figure 1a, Figure 1b | `classical_grand_tour`, `intuitionistic_grand_tour` | Full equivalence cycles across axiomatic, semantic, and sequent systems |
| Theorem 8.2 | `kt2_negTrans_sound` | Soundness of Gödel–Gentzen negative translation `Kt2 → IKt2` |
| Non-vacuity & separation | `nonVacuousRelModel_witness`, `nonVacuousBirelModel_witness`, `nonVacuousPredModel_witness`, `not_ikt2_dne` | Explicit comprehensive non-trivial models and strict `Kt2`/`IKt2` separation |

## Verification

All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Run the scoped build and axiom check from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2602_06253
```

## Formalization Notes

During the formalization of `arXiv:2602.06253v1` (*"The proof theory and semantics of second-order (intuitionistic) tense logic"*, Justus Becker, Anupam Das, Sonia Marin, Paaras Padhiar), five discrepancies were identified between literal statements in the preprint source and valid mathematical statements. Each is a repairable discrepancy: we provide an explicit counterexample to the literal source claim in `Papers.arxiv_2602_06253`, commit a sharp repaired formulation matching the surrounding proofs, and formalize all downstream theorems intact.

### 1. `SOIKt.tex:383-384` (Proposition 2.11, items 5 and 6)

- **Source statement**: Proposition 2.11 states items 5 and 6 as
  `◇(A → B) → (◇A → □B)` and `◆(A → B) → (◆A → ■B)`.
- **Issue**: Both literal formulas are false even in classical second-order tense logic `Kt2` (and hence also in `IKt2`). Taking `A = P₀` and `B = P₁` on a two-world `Bool` relational model `counterPropIK5Model` (edges `false → false` and `false → true`, `P₀` holding at `true` only, `P₁` everywhere false) satisfies `◇(P₀ → P₁)` (via `false → false`) and `◇P₀` (via `false → true`) at `false` while falsifying `□P₁` at `false`; dually `counterPropIK6Model` (edges `false → false` and `true → false`, `P₀` at `true` only, `P₁` everywhere false) falsifies item 6 at `false`.
- **Lean counterexamples** (`Semantics.lean`):
  - `Papers.arxiv_2602_06253.not_kt2_prop_IK_thm_5_literal`
  - `Papers.arxiv_2602_06253.not_ikt2_prop_IK_thm_5_literal`
  - `Papers.arxiv_2602_06253.not_kt2_prop_IK_thm_6_literal`
  - `Papers.arxiv_2602_06253.not_ikt2_prop_IK_thm_6_literal`
- **Sharp repair** (`AxiomaticsProps.lean`): The valid Fischer Servi / intuitionistic distribution axioms are `◇(A → B) → (□A → ◇B)` and `◆(A → B) → (■A → ◆B)`, matching the paper's actual proof usage in Lemma 7.14 (`labelled-proofs-axiomat.tex:665`):
  - `Papers.arxiv_2602_06253.ikt2_dia_imp_repaired`
  - `Papers.arxiv_2602_06253.ikt2_bdia_imp_repaired`

### 2. `CutElim.tex:84-88` (Definition 6.4, proof search tree)

- **Source statement**: In the LHS phase of the intuitionistic proof-search tree definition (`CutElim.tex:84-88`), `Γ^σ` is saturated under `∀_l` (`allL`) over *all* formulas `C ∈ Fm` before passing to RHS `∀_r` steps that pick a fresh propositional symbol `P ∉ Γ^σ, Δ^σ`.
- **Issue**: Whenever the LHS contains a formula such as `0 : ∀ X, (P₀ → X)` (already arising from `¬¬(0 : ∀ X, ...)` or directly as a subformula), closing under `allL` for all `C ∈ Formula` instantiates `X := P` for every `P ∈ ℕ`, making the propositional symbols of `Γ^σ` equal to all of `ℕ` and leaving no fresh propositional symbol `P` for `∀_r`.
- **Lean counterexample** (`IntuitionisticCompleteness.lean`):
  - `Papers.arxiv_2602_06253.erratum_unstratified_propSyms_eq_univ`
- **Sharp repair** (`IntuitionisticCompleteness.lean`): Instead of assuming `Γ^σ` has finite propositional footprint, we maintain a finite LHS core (`TreeNode.core`) via a Finite Core Reduction invariant (`TreeNode.coreRed`, `TreeNode.limitRed`) in `nodeAt`. Every `∀_r` child selects `P ∉ propSymsCedent N.core ∪ B.propSyms` (which is always finite), while building the canonical constant-domain `PredModel` (`counterPredModel`) directly and establishing `intuitionistic_cut_free_completeness` and `birel_cut_free_completeness` intact.

### 3. `CutElim.tex:134` (Proposition 6.7, item 3)

- **Source statement**: Item 3 literally writes
  `v : □A ∈ Γ^σ ⇒ ∀ τ ⊑ σ, ∀ w ∈ W^τ, (v R^τ w ⇒ w : A ∈ Γ^τ)`.
- **Issue**: `τ ⊑ σ` is reversed; information grows upward along the proof-search tree (`τ ⊒ σ`, i.e. `σ <:+ τ` in reversed branch paths). Indeed, if `τ` precedes `σ` (`τ ⊑ σ`), `v : □A` may only enter `Γ^σ` via an intermediate `→_r` step at `σ` while `v R^τ w` already holds at `τ`, so `w : A` need not belong to `Γ^τ`. Both the paper's proof (`CutElim.tex:147`) and the compatibility proof (`CutElim.tex:246`) use `τ ⊒ σ`.
- **Lean counterexample** (`IntuitionisticCompleteness.lean`):
  - `Papers.arxiv_2602_06253.not_tree_partial_boxL_literal` (exhibits `τ = []`, `σ = [⟨0, □P₀ → P₁⟩]` on root `{⟨0, 1⟩} | ∅ ⇒ {⟨0, □P₀ → P₁⟩}` where `τ ⊑ σ`, `⟨0, □P₀⟩ ∈ Γ^σ`, `⟨0, 1⟩ ∈ R^τ`, and `⟨1, P₀⟩ ∉ Γ^τ`).
- **Sharp repair** (`IntuitionisticCompleteness.lean`): Formalized with `σ <:+ τ` (`τ ⊒ σ`) in `tree_partial_boxL`, matching the paper's proofs.

### 4. `semantics.tex:39` (Birelational structures definition)

- **Source statement**: In the definition of birelational structures (`semantics.tex:39`), the satisfaction clause for `□A` reads `v ⊨ □A` iff *"for every `v' ⊒ v` and `w'` such that `v R_B w'`, we have `w' ⊨ A`"*.
- **Issue**: Using `v R_B w'` instead of `v' R_B w'` breaks persistence/monotonicity (Lemma 3.4, `semantics.tex:86-107`) and `IKt2` soundness (Theorem 3.5, `semantics.tex:109-164`; Proposition 3.9, `semantics.tex:264-296`), all of which quantify over `v' R_B w'`.
- **Lean counterexample** (`Semantics.lean`):
  - `Papers.arxiv_2602_06253.BirelStruct.satLiteral` and `Papers.arxiv_2602_06253.not_birel_satLiteral_mono_and_sound` (on the comprehensive `Fin 3` birelational model `counterBirelBoxModel` with `0 ≤ 1` and `rel 1 2`, literal `v R_B w'` violates both Lemma 3.4 monotonicity for `□P₀` and `IKt2` soundness for `□P₀ → (P₁ → □P₀)`).
- **Sharp repair** (`Semantics.lean`): `BirelStruct.sat` uses `∀ v' w', S.le v v' → S.rel v' w' → ...`, restoring monotonicity (`BirelModel.sat_mono`) and soundness (`ikt2_sound_birel`).

### 5. `labelled-proofs-axiomat.tex:1337-1341, 1479` (Lemma 7.32)

- **Source statement**: Lemma 7.32 literally claims *"If `LabKt2 ⊢ R | Γ ⇒ Δ`, then `Kt2 ⊢ cfm u R Γ Δ` for any label `u` in `R, Γ, Δ`"*, where `cfm u R Γ Δ := lfm u R Γ → rfm u R Δ`.
- **Issue**: The claim is false whenever `R ≠ ∅` and `Γ ≠ ∅`, because the proof's step `lfm u R (Γ, ¬Δ) = lfm u R Γ ∧ lfm u R ¬Δ` (`labelled-proofs-axiomat.tex:1479`) fails under outer `◇`/`◆` modalities (`◇(A ∧ B)` is not equivalent to `◇A ∧ ◇B`). On the cut-free polytree sequent `{⟨0, 1⟩} | {⟨1, P₀⟩} ⇒ {⟨1, P₀⟩}` rooted at `u = 0`, `cfm 0 R Γ Δ` evaluates to `◇P₀ → □P₀`, which is unprovable in `Kt2` (falsified on the three-world classical relational model `counterCfmRelModel`).
- **Lean counterexample** (`ClassicalAxiomaticSoundness.lean`):
  - `Papers.arxiv_2602_06253.not_kt2_cfm_literal`
- **Sharp repairs** (`ClassicalAxiomaticSoundness.lean`):
  - `Papers.arxiv_2602_06253.labKt2_neg_lfm_sound`: `Kt2Provable ((lfm u R (Γ + negCedent Δ)).neg)` for every `LabKt2`-derivable polytree sequent (the actual invariant obtained from Lemma 7.33).
  - `Papers.arxiv_2602_06253.labKt2_cfm_sound_empty_lhs`: `Kt2Provable (cfm u R 0 Δ)` when `Γ = 0` (the case used by Theorem 7.1 item 2, `labKt2_axiomatic_soundness`).
  - `Papers.arxiv_2602_06253.labKt2_cfm_sound_empty_rel`: `Kt2Provable (cfm u ∅ Γ Δ)` when `R = ∅`.

  With these sharp statements, Theorem 7.1 item 2 (`labKt2_axiomatic_soundness`) and all downstream results (`soundness_completeness_classical`, `hauptsatz_classical`, `classical_grand_tour`) hold intact.
