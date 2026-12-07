# Continuations and Completeness in Proof-theoretic Semantics (`arXiv:2605.04689`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a formalization discrepancy encountered in the compiled LaTeX source
`main.tex` (`arXiv:2605.04689v1`, submitted 2026-05-06, updated 2026-05-07) together with
its machine-checked counterexample witnesses in [ErrataWitnesses.lean](Papers/arxiv_2605_04689/ErrataWitnesses.lean).

### 1. Value vs. Computation Type in the Plotkin CBV CPS Typing Remark (§5, lines 841–843)

- **Source location**: `main.tex`, Section 5 (`sec:Continuations`),
  lines 841–843 (`arXiv:2605.04689v1`, submitted 2026-05-06, updated 2026-05-07).
- **Source statement**: After displaying Plotkin's call-by-value CPS equations
  $\db{x} = \lambda k.\, k x$, $\db{\lambda x.\, e} = \lambda k.\, k (\lambda x.\, \db{e})$, and
  $\db{f\, e} = \lambda k.\, \db{f} (\lambda f.\, \db{e} (\lambda e.\, f e k))$ (lines 819–821),
  lines 841–843 remark that if $x$ and $e$ have type $A$, $e'$ has type $B$, and $f$ has type
  $A \to B$, then $\db{x}$ and $\db{e}$ have type $(A \to R) \to R$, $\db{e'}$ has type
  $(B \to R) \to R$, and "$\db{f}$ as having type $A \to (B \to R) \to R$. So we can take the
  CPS-transform as mapping a type $A$ to $(A \to R) \to R$."
- **Note**: Under Plotkin's call-by-value CPS transform `StlcTerm.cps R`
  (see `ContinuationsCPS.lean`), a source type $T$ splits into:
  1. a **value type** translation `SimpleTy.cpsValueTy R T` ($T^\ast$, with $p^\ast = p$ on base
     types and $(A \to B)^\ast = A^\ast \to (B^\ast \to R) \to R$), and
  2. a **computation type** translation `SimpleTy.cpsCompTy R T = (T^\ast \to R) \to R`.

  Every CPS-translated term $\db{t}$ (`StlcTerm.cps R t`) has computation type
  `cpsCompTy R T = (T^\ast \to R) \to R`. For $f : A \to B$, its CPS transform $\db{f}$ therefore
  has computation type `cpsCompTy R (.arr A B) = ((A^* → (B^* → R) → R) → R) → R` rather than the
  value type `A^* → (B^* → R) → R` (which is the type of the inner abstraction $\lambda x.\, \db{e'}$
  passed to the continuation $k$ in $\db{\lambda x.\, e'} = \lambda k.\, k (\lambda x.\, \db{e'})$).
  Moreover, even for higher-order $A$, `cpsValueTy R (.arr A B)` uses `cpsValueTy R A` and
  `cpsValueTy R B` recursively rather than bare $A$ and $B$.
- **Machine-checked counterexamples** ([ErrataWitnesses.lean](Papers/arxiv_2605_04689/ErrataWitnesses.lean)):
  - `simpleTy_size_cpsValueTy_lt_cpsCompTy` and `cpsCompTy_ne_cpsValueTy`:
    `SimpleTy.cpsCompTy R τ ≠ SimpleTy.cpsValueTy R τ` for all `R` and `τ`.
  - `cpsCompTy_arr_ne_source_remark`: for every `R A B : SimpleTy P`,
    `SimpleTy.cpsCompTy R (.arr A B) ≠ SimpleTy.arr A (SimpleTy.arr (SimpleTy.arr B R) R)`.
  - `cps_idTerm_type_witness`: explicit typed counterexample for the identity term
    `idTerm : StlcTerm [] (.arr A A)` (`A = .base 0`, `R = .base 1`), whose CPS transform
    `idTerm.cps R` has computation type `((0 → (0 → 1) → 1) → 1) → 1 ≠ 0 → (0 → 1) → 1`.

## Source & Attribution

- **Title**: *Continuations and Completeness in Proof-theoretic Semantics*
- **Author(s)**: Tao Gu, David Pym, Eike Ritter, Edmund Robinson
- **Copyright**: Copyright © 2026 Tao Gu, David Pym, Eike Ritter, Edmund Robinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04689 (`arXiv:2605.04689v1`); arXiv math.LO (submitted 2026-05-06, updated 2026-05-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and
worked examples from Sections 2–9 of `main.tex` inside
`namespace Papers.arxiv_2605_04689`, built on shared upstream `IntFormula`, `IntProvable`,
`IntFormula.Forces`, `UpperSet`, `OrderDual`, `Order.Frame`, `Nucleus`, and `Nucleus.codenseNucleus`
carriers.

All declarations compile with zero `sorry`s under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). Theorem `sec:s-and-c` (`njProves_iff_validEntails`) is stated
universe-polymorphically over any `[Infinite At]` and finite contexts `Γ : List (IntFormula At)`
(matching `NJDeriv` and Sandqvist's finite-context setup), while Proposition `prop:completeness`
(`sandqvistBase_completeness`) establishes completeness over `sandqvistBase At` for arbitrary
(possibly infinite) premise sets `Φ : Set (IntFormula At)` against `IntProvable Φ ψ`. A minor
typing remark in Section 5 is clarified in `## Formalization Notes` with machine-checked witnesses in
[ErrataWitnesses.lean](Papers/arxiv_2605_04689/ErrataWitnesses.lean).

## Module Map & Source Correspondence

| Module | Source Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| [AtomicBases.lean](Papers/arxiv_2605_04689/AtomicBases.lean) | §2 (`sec:PtSbasics`, `lem:derives-is-consequence`, `lemm:derives-monotonic-in-base`, `lem:derives-deduction`) | `BaseExtension.AtomicRule`, `BaseExtension.Base`, `Base.Derives`, `Base.DerivesFin`, `Base.derives_cut`, `Base.derives_mono_base`, `Base.derives_deduction_tfae` |
| [NaturalDeduction.lean](Papers/arxiv_2605_04689/NaturalDeduction.lean) | §2, §4, §6 (NJ calculus & subformulas) | `NJDeriv`, `NJProves`, `njProves_iff_intProvable`, `njProves_eval_eq_top`, `intSubformulas`, `intVarFinset` |
| [BaseSemantics.lean](Papers/arxiv_2605_04689/BaseSemantics.lean) | §2 (`def:sandqvist-support`, `def:validity`, `lem:support-eq-derives-atoms`, `sec:s-and-c` soundness), §3 (`sec:KripkeHeyting`, `lem:kripke-eq-derives-atoms`) | `Base.Support`, `Base.SupportInf`, `Base.ValidEntails`, `Base.supportInf_var_iff_derives`, `njProves_sound_valid`, `baseKripkeVal`, `Base.kripkeInf_var_iff_derives`, `baseHeytingVal` |
| [SandqvistEncoding.lean](Papers/arxiv_2605_04689/SandqvistEncoding.lean) | §4 (`sec:Completeness1`, `prop:validity-reflection`, Kripke failure for $\vee$) | `BaseExtension.IsSandqvistRule`, `sandqvistRestrictedBase`, `sandqvistBase`, `atomEquivRules_interderivable`, `sandqvistBase_derives_iff_njProves`, `exists_finset_oval_embedding`, `exists_base_extends_sandqvistBase_forces_oval_or_not_forces_or` |
| [NucleiHeyting.lean](Papers/arxiv_2605_04689/NucleiHeyting.lean) | §7 (`sec:Nuclei`, `def:nucleus`, $H_j$, $j$-interpretation) | `galoisInsertion_comp_eq_sSup`, `nucleus_sSup_range_eq`, `nucleus_coe_himp_range`, `codenseNucleus_apply`, `iInf_nuclei_apply`, `nucleusEval`, `nucleusEval_eq_coe_eval_range` |
| [NucleusCompleteness.lean](Papers/arxiv_2605_04689/NucleusCompleteness.lean) | §8 (`sec:Completeness2`, `prop:prop-equiv-atom`, `prop:completeness`), §2 (`sec:s-and-c`) | `sandqvistNucleus`, `mem_ofDual_nucleusEval_sandqvistNucleus_iff_support`, `support_oval_iff_support_map`, `mem_ofDual_eval_oval_iff_nucleusEval`, `sandqvistRestrictedBase_support_oval_iff_support`, `sandqvistBase_completeness`, `njProves_iff_validEntails` |
| [ContinuationLogic.lean](Papers/arxiv_2605_04689/ContinuationLogic.lean) | §6 (`sec:ContinuationsAndLogic`, $\vee E$ reduction, LP trace) | `ContDirectDeriv`, `ContStackDeriv`, `contDirectProves_iff_njProves`, `contStackProves_iff_njProves`, `NJDeriv.orE_orIL_reduce`, `lpProgram`, `not_njProves_lp_branch1`, `njProves_lp_goal` |
| [ContinuationsCPS.lean](Papers/arxiv_2605_04689/ContinuationsCPS.lean) | §5 (`sec:Continuations`), §9 (`sec:proof-relevance`) | `LambdaTerm`, `LambdaTerm.cps`, `LambdaTerm.WeakSteps.cps_weakSteps`, `LambdaTerm.cps_weakSteps_app`, `SimpleTy`, `SimpleTy.cpsValueTy`, `SimpleTy.cpsCompTy`, `StlcTerm.cps`, `LambdaCPS.cpsEmbed`, `LambdaCPS.cpsRetract`, `LambdaCPS.cpsRetract_cpsEmbed` |
| [ErrataWitnesses.lean](Papers/arxiv_2605_04689/ErrataWitnesses.lean) | §5 (L841–843 typing remark) | `SimpleTy.size`, `cpsCompTy_ne_cpsValueTy`, `cpsCompTy_arr_ne_source_remark`, `cps_idTerm_type_witness` |
