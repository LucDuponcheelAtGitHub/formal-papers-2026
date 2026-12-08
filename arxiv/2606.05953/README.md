# A Proof in Coq that Core Logic is not Paraconsistent (`arXiv:2606.05953`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled definitions, derivations, invertibility lemmas, semantic arguments, refutation theorems, corollaries, and diagnostic results in the staged source `core_logic_is_not_paraconsistent.tex` (`arXiv:2606.05953`, dated 2026-07-17) hold as formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Proof in Coq that Core Logic is not Paraconsistent*
- **Author(s)**: Joseph Vidal-Rosset
- **Copyright**: Copyright © 2026 Joseph Vidal-Rosset (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05953 (`arXiv:2606.05953v3`, staged source dated 2026-07-17); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, sequent calculi, derivations, invertibility theorems, semantic proofs, Łukasiewicz–Tiomkin–Goranko refutation arguments, negated-conclusion corollaries, and proof-theoretic diagnostic results in `core_logic_is_not_paraconsistent.tex` (Sections 1–4 and Appendix A, Blocks A–F). All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem`s, and zero open-conjecture hypotheses.

Building on the paper-independent refutation framework in [`PaperLib.Logic.ProofTheory.RefutationSystem`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/ProofTheory/RefutationSystem.lean), every paper-specific declaration is placed strictly inside `namespace Papers.arxiv_2606_05953` and parameterized universe-polymorphically over an arbitrary variable type `α : Type u`.

## Highlights & Key Formalized Results

1. **Fragment $\mathcal{F}$, Monotone Calculus, and Strict Tennant Calculus (`Defs.lean`, `Fragment.lean`)**:
   - Propositional syntax without primitive $\bot$ (`CoreFormula α`), syntactic degree/variable support, subformula relation (`CoreFormula.IsSubformula`), reading indicator (`CoreReading.minimal` vs. `CoreReading.core`), monotone-pool sequent calculus (`CoreDeriv`, `CoreDerivable`) with height-preserving context monotonicity (`CoreDeriv.height_mono`), and Tennant's strict finite-set calculus (`StrictCoreDeriv`, `StrictCoreDerivable`) with soundness into `CoreDerivable`.
   - Direct derivations of modus ponens (`modus_ponens_derivable`), ex-contradictione conditional in $\mathcal{F}_{\mathbb{C}}$ (`neg_imp_derivable_core`), Belnap's positive paradox (`belnap_paradox_derivable`), `DNS.1` uniformly across both readings (`dns1`, `dns1_in_fragment`), and `DNS.2` in $\mathcal{F}_{\mathbb{C}}$ (`dns2`, `dns2_instantiated`, `dns2_collision_core`, `dns2_claim2_collision_core`), along with strict zero-dilution witnesses (`strict_modus_ponens`, `strict_belnap_paradox`, `strict_imp_id`, `strict_imp_self`, `strict_neg_imp_core`, `strict_dns1_disjoint_var`, `strict_dns2_collision_core`).
   - Note on the strict calculus vs. Claim 2: in Tennant's five-rule atomic calculus `StrictCoreDeriv` (which restricts initial sequents to atoms and omits right negation $R\lnot$), negated succedents are unprovable (`not_strictCoreDerivable_neg_succedent`), so the negated-conclusion collision `dns2_claim2_collision_core` and collapse `claim2_false` operate in the schematic monotone-pool calculus `CoreDerivable` (matching Section 3's substitution of $\lnot B$ for $B$), whereas Claim 1 is proved in both `CoreDerivable` and `StrictCoreDerivable`.
   - Parametric negation-value and Boolean truth-table semantics (`CoreFormula.eval`, `CoreFormula.SequentValid`), yielding Quine's semantic invertibility equivalence for `DNS.1` (`CoreFormula.dns1_sequentValid_iff`), consistency of $\mathcal{F}_{\mathbf{M}}$ and $\mathcal{F}_{\mathbb{C}}$ (`not_coreDerivable_nil_none`), and underivability of $\lnot A \vdash A \to B$ in $\mathcal{F}_{\mathbf{M}}$ (`not_coreDerivable_neg_imp_minimal`, proving $\mathbb{C} \not\subseteq \mathbf{M}$).

2. **Syntactic Inversion, Cut Admissibility, and Block C (`Inversion.lean`)**:
   - Constructive syntactic inversion of $R\to$ in $\mathcal{F}_{\mathbf{M}}$ (`CoreDeriv.invImpR`, `CoreDerivable.impR_iff`), subsequential $R\to$ inversion in the strict calculus (`StrictCoreDeriv.invImpR_subseq`) paired with an exact-context counterexample on vacuous $R\to$ (`exists_strictCoreDerivable_imp_not_inv`), syntactic Cut admissibility in $\mathcal{F}_{\mathbf{M}}$ (`CoreDeriv.cut`, `CoreDerivable.cut`), and general `DNS.1` invertibility (`CoreDerivable.dns1_iff`).
   - Cut-free generalized structural inversion lemma (`dns1_inversion_lemma_gen`), specializing to Block C (`dns1_inversion_lemma`, `dns1_invertible_at_decisive_instance_minimal`, `claim1_holds_minimal`, `dns1_conclusion_underivable_minimal`), strict *a fortiori* underivabilities (`strict_claim1_holds_minimal`, `strict_dns1_conclusion_underivable_minimal`), and negated-conclusion minimal underivabilities (`claim2_holds_minimal`, `dns1_claim2_conclusion_underivable_minimal`).

3. **Refutation Systems, Theorem 1, Block F, and Claim 2 (`Refutation.lean`)**:
   - Exact correspondence between inductive `CoreRefutable` and `ProofTheory.Refutable (claim1RejectAxioms α) (antiDns1InstanceRules α)` (`coreRefutable_iff_refutable`), Ł-correctness for $\mathcal{F}_{\mathbf{M}}$ (`refutation_system_LCorrect_minimal`, `refutation_system_general_LCorrect_minimal`), Ł-incorrectness for $\mathcal{F}_{\mathbb{C}}$ (`refutation_system_LIncorrect_core`, `strict_refutation_system_LIncorrect_core`), and conditional collapses (`claim1_false`, `claim1_false_at_0_1`, `strict_claim1_false`, `strict_claim1_false_at_0_1`).
   - Block F analysis: validity of Claim 1 inside $\mathcal{F}_{\mathbb{C}}$ (`claim1_holds_core`, `strict_claim1_holds_core`), refutation of the contrapositive `DNS.1` commitment inside $\mathcal{F}_{\mathbb{C}}$ (`anti_dns1_LIncorrect_core`), and abstract separation + rule-failure localization (`core_separation_and_rule_failure`).
   - Explicit negated-conclusion collapse (`claim2_refutation_system_LCorrect_minimal`, `claim2_refutation_system_LIncorrect_core`, `claim2_false`, `claim2_false_at_0_1`, `claim2_holds_core`, `anti_dns1_claim2_LIncorrect_core`) and joint non-vacuity check on `ℕ` (`joint_nonvacuity_witness_nat`).

4. **Proof-Theoretic Diagnosis (`Diagnosis.lean`)**:
   - Subformula property in $\mathcal{F}_{\mathbf{M}}$ (`CoreDeriv.hasSubformulaProperty_minimal`), non-grounding of $R\to_{\mathbb{C}}$ (`impRCore_not_grounding`), equi-expressiveness $\mathbf{M} + R\to_{\mathbb{C}} + \mathrm{Cut} = \mathbf{I} + \mathrm{Cut}$ (`coreCutDerivable_iff_intCutDerivable`), and failure of the subformula property in $\mathcal{F}_{\mathbb{C}} + \mathrm{Cut}$ (`no_subformula_coreCutDeriv_claim1`).
   - Tennant's restricted $\mathbb{C}\mathrm{ut}$ fixed-point loop (`coreRestrictedCut_loop_witness`) and preservation of Claim 1 under restricted Cut (`not_coreRestrictedCutDerivable_claim1`).
   - Natural deduction equivalence $\mathbf{M} + R\to_{\mathbb{C}} = \mathbf{I}$ (`ndDerivable_minimalCore_iff_intuitionistic`), *ex falso* derivation (`nd_efq_of_minimalCore`), and normalization failure (`not_exists_normal_ndDeriv_efq`).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 | Lewis paradoxes in **I**/**M**, overlap claims, non-inclusion $\mathbb{C} \not\subseteq \mathbf{M}$ | `Fragment.lean`, `Diagnosis.lean` |
| Section 2.1 | Fragment $\mathcal{F}$, monotone & strict calculi, Belnap paradox | `Defs.lean`, `Fragment.lean` |
| Section 2.2 | Context monotonicity, derivations of `DNS.1` and `DNS.2` | `Defs.lean`, `Fragment.lean` |
| Section 2.3 | Syntactic and semantic proofs of `DNS.1` invertibility | `Inversion.lean`, `Fragment.lean` |
| Section 2.4 | Rule $\overline{DNS.1}$, Goranko criterion, refutation system $\mathsf{R}$, Ł-correctness | `PaperLib/Logic/ProofTheory/RefutationSystem.lean`, `Refutation.lean` |
| Section 2.5 | Ł-incorrectness for $\mathcal{F}_{\mathbb{C}}$, `claim1_false`, Block F reply | `Refutation.lean` |
| Section 3 | Explicit collapse of the negated-conclusion antisequent $\lnot A, A \nvdash \lnot B$ | `Fragment.lean`, `Inversion.lean`, `Refutation.lean` |
| Section 4 | Consistency, Cut admissibility in $\mathcal{F}_{\mathbf{M}}$, subformula failure, $\mathbb{C}\mathrm{ut}$ loop, ND normalization failure | `Fragment.lean`, `Inversion.lean`, `Diagnosis.lean` |
| Appendix A (`\label{app:coq}`, Blocks A–F) | Certified Coq blocks A–F replayed in Lean 4 | `Defs.lean`, `Fragment.lean`, `Inversion.lean`, `Refutation.lean` |

## Related formalizations

- **Companion Rocq/Coq formalization (Joseph Vidal-Rosset)** ([https://github.com/joseph-vidal-rosset/core_logic_is_not_paraconsistent](https://github.com/joseph-vidal-rosset/core_logic_is_not_paraconsistent)) — Original Rocq/Coq formalization referenced in arXiv:2606.05953; this Lean 4 package is an independent AI-generated formalization from the paper.
