# DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Chen Peng, *DEKL 2.0: Trace-Indexed Knowledge Evolution in
Dependent Type Theory* (`arXiv:2604.22530v1`). All 22 formal definitions, lemmas, propositions,
theorems, and corollaries in `main.tex` are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2604_22530`, exported
via `Papers/arxiv_2604_22530.lean`.

## Source & Attribution

- **Title**: *DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory*
- **Author(s)**: Chen Peng
- **Copyright**: Copyright © 2026 Chen Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22530 (`arXiv:2604.22530v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_22530.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2604_22530/Traces.lean` | Transition systems (`Cslib.LTS`), finite & infinite traces (`Cslib.ωSequence`), Theorems 4.1, 4.2, 6.1 (`CategoryTheory.Paths`) |
| `Papers/arxiv_2604_22530/Presheaf.lean` | Finite-trace category `T_f` (Def 5.1), knowledge presheaves (Def 5.2), Lemma 5.3, Theorem 5.4, Proposition 5.6, proposition-layer subobject fixed points |
| `Papers/arxiv_2604_22530/Syntax.lean` | Universe sorts (`Uc_i`, `TypeL_i`, `Prop`), de Bruijn syntax, renaming/substitution algebra, `quoteTrace`, `trace-elim` schemas |
| `Papers/arxiv_2604_22530/Reduction.lean` | Operational reduction (`β`, `trace-elim` `ι`, `restrict` laws), parallel reduction, confluence (`Relation.Diamond.to_confluent`), constructor injectivity |
| `Papers/arxiv_2604_22530/Typing.lean` | Context/typing derivations, Theorem 7.3 (weakening), Theorem 7.4 (substitution), regularity, Theorem 7.5 (subject reduction) |
| `Papers/arxiv_2604_22530/Eval.lean` | Denotational evaluation of extensions (`ExtEval`) and knowledge/restrictions (`KnowEval`), stratified binary PER type semantics (`SemTy`) |
| `Papers/arxiv_2604_22530/Soundness.lean` | Fundamental soundness (`deriv_sound`), Theorem 7.2 (consistency), Lemmas 6.2, 6.3, B.3, Theorem 6.4 (trace adequacy) |
| `Papers/arxiv_2604_22530/Semantics.lean` | CwF model (`DEKLCwF`, `setCwF`), Theorem 7.1 (semantic soundness), Lemma B.1, Lemma B.2, Corollary B.4 |
| `Papers/arxiv_2604_22530/Applications.lean` | Theorem 5.5 (conceptual consequence), Proposition 8.1 (index shift), Section 8 case studies (runtime monitoring, credential revocation, defeasible defaults), non-vacuity witnesses |

## Paper-to-Lean Correspondence (22/22 Compiled Items)

All Lean names below live in `namespace Papers.arxiv_2604_22530`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 4.1 (Trace--Proof Correspondence, `L339`) | `trace_proof_correspondence`, `trace_to_canReach` | `Traces.lean` |
| Theorem 4.2 (Trace Completeness, `L355`) | `trace_completeness`, `trace_reachability_iff` | `Traces.lean` |
| Definition 5.1 (Finite-trace category `T_f`, `L374`) | `FiniteTraceObj`, `TraceExtension`, `FiniteTraceCat` | `Presheaf.lean` |
| Definition 5.2 (Trace-indexed knowledge `K_f`, `L382`) | `KnowledgePresheaf`, `restrict` | `Presheaf.lean` |
| Lemma 5.3 (Restriction Functoriality, `L395`) | `restrict_id`, `restrict_comp` | `Presheaf.lean` |
| Theorem 5.4 (Non-monotonicity Characterization, `L412`) | `nonmonotonicity_characterization`, `nonmonotonicity_iff_exists_not_epi` | `Presheaf.lean` |
| Theorem 5.5 (Conceptual Consequence, `L442`) | `conceptual_consequence`, `nonvacuity_conceptual_consequence` | `Applications.lean` |
| Proposition 5.6 (Prefix-Stability Criterion, `L459`) | `prefix_stability_criterion`, `extensionStable_iff_not_nonMonotone` | `Presheaf.lean` |
| Theorem 6.1 (Free Trace Category, `L491`) | `FreeTraceCat`, `FreeTraceCat.lift`, `FreeTraceCat.lift_unique`, `FreeTraceCat.equivPaths` | `Traces.lean` |
| Lemma 6.2 (Adequacy, soundness direction, `L526`) | `adequacy_sound`, `interpTrace` | `Soundness.lean` |
| Lemma 6.3 (Adequacy, completeness direction, `L540`) | `adequacy_complete` | `Soundness.lean` |
| Theorem 6.4 (Trace Adequacy, `L553`) | `traceAdequacyEquiv`, `trace_adequacy` | `Soundness.lean` |
| Theorem 7.1 (Semantic Soundness, `L573`) | `semantic_soundness`, `deriv_sound` | `Semantics.lean`, `Soundness.lean` |
| Theorem 7.2 (Consistency, `L611`) | `consistency`, `perQuot_bot_isEmpty` | `Soundness.lean`, `Semantics.lean` |
| Theorem 7.3 (Weakening, `L673`) | `weakening` | `Typing.lean` |
| Theorem 7.4 (Substitution, `L687`) | `substitution` | `Typing.lean` |
| Theorem 7.5 (Subject Reduction, `L702`) | `subject_reduction`, `subject_reduction_multi` | `Typing.lean` |
| Proposition 8.1 (Application-level index shift, `L822`) | `application_index_shift`, `monitoring_index_shift`, `revocation_index_shift`, `defeasible_index_shift` | `Applications.lean` |
| Lemma B.1 (Interpretation respects substitution, `L1058`) | `interp_subst` | `Semantics.lean` |
| Lemma B.2 (Functorial coherence of restrictions, `L1079`) | `restrict_coherence` | `Semantics.lean` |
| Lemma B.3 (Trace constructor adequacy, `L1097`) | `trace_constructor_adequacy` | `Soundness.lean` |
| Corollary B.4 (Adequacy bridge, `L1111`) | `adequacy_bridge` | `Semantics.lean` |

## Upstream Libraries Reused

- **CSLib**: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.OmegaExecution`,
  `Cslib.ωSequence`, and `Relation.Diamond.to_confluent` (`Cslib.Foundations.Relation.Confluence`).
- **Mathlib**: `CategoryTheory.Paths`, `Quiver.Path`, `CategoryTheory.Under`,
  `CategoryTheory.Functor`, `CategoryTheory.Opposite`, `CategoryTheory.Epi`,
  `OrderHom.lfp`, and `OrderHom.gfp`.

## Architecture Notes

- **Stratified PER-CwF model**: To interpret the full cumulative universe hierarchy
  `Uc_0 : Uc_1 : ...`, `TypeL_0 : TypeL_1 : ...`, `Prop : TypeL_0` inside `Type u` under standard
  Lean axioms without extra universe axioms, `Eval.lean` defines a rank-stratified binary PER
  type semantics `SemTy` by well-founded recursion on a bijective universe rank, and
  `Semantics.lean` lifts derivations into the Set/PER-quotient Category with Families `setCwF`.
- **Composition order in restriction laws**: `main.tex` (Lemma 5.3 and Appendix A.4) writes
  `restrict(ε₁ ∘ ε₂, k) = restrict(ε₁, restrict(ε₂, k))` using diagrammatic composition order
  (`ε₁ : τ₁ ⟶ τ₂`, `ε₂ : τ₂ ⟶ τ₃`). In Lean this is written `ε₁ ≫ ε₂` in `FiniteTraceCat ts`,
  giving the exact contravariant functor identity `Kf.map (ε₁ ≫ ε₂).op k = Kf.map ε₁.op (Kf.map ε₂.op k)`.
- **Explicit Church-style annotations**: Lambdas carry domain annotations (`Term.lam A b`) and
  `Term.step σ₁ τ e π` carries the intermediate state `σ₁` so that inversion and subject reduction
  (Theorem 7.5) hold directly by confluence without requiring a separate type-erasure pass.
