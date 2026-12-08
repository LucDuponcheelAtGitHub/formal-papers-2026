# Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean*
by Alexandru Oltean, Bogdan Macovei, and Ioana Leuştean (`arXiv:2606.27041`).

## Source & Attribution

- **Title**: *Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean*
- **Author(s)**: Alexandru Oltean, Bogdan Macovei, Ioana Leuştean
- **Copyright**: Copyright © 2026 Alexandru Oltean, Bogdan Macovei, Ioana Leuştean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27041 (`arXiv:2606.27041`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

The paper develops a deep embedding of the many-sorted hybrid polyadic modal logic
$\mathcal{H}_{\mathbf{\Sigma}}(@, \forall)$ in Lean 4, proves frame-soundness for arbitrary
axiomatic extensions $\Lambda$ (**Theorem 1**), and demonstrates the framework
across four case studies: a multi-sorted signature with subsorts, Plotkin's SMC abstract machine,
security protocol verification (BAN logic / NSPK and a hybrid epistemic protocol logic / OSS), and
the mono-sorted modal fragment with S5 reasoning.

All declarations live in `namespace Papers.arxiv_2606_27041`, organized across the five modules
under [`Papers/arxiv_2606_27041/`](Papers/arxiv_2606_27041/).

### Module Architecture

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| [`Syntax.lean`](Papers/arxiv_2606_27041/Syntax.lean) | §2, §3.1–3.2, App. Table 2 | `Signature`, `Symbols`, `FormL`, `Form`, `FormL.OccursFree`, `FormL.FreeFor`, `FormL.substVar`, `Context`, `Context.substNotIso`, `Proof` (15 axioms + 7 rules), `LocalDerives` |
| [`Semantics.lean`](Papers/arxiv_2606_27041/Semantics.lean) | §2, §3.3, App. Table 1 | `Frame`, `Model`, `Assignment`, `Sat`, coincidence/substitution lemmas, `soundness`, `frame_soundness` (**Theorem 1**), `barcan_without_sidecondition_unsound`, `frame_soundness_nonvacuous` |
| [`Applications/DSLAndS5.lean`](Papers/arxiv_2606_27041/Applications/DSLAndS5.lean) | §4.1, §4.4 | `exampleSymbols` (3-sorted subsort example), `modalBaseSymbols` (mono-sorted hybrid signature), `Fragment`, `isBase`, `Proof.inFragment`, `S5Schema`, `S5Proof.posNecActual` ($\Diamond\Box\varphi \to \varphi$), `Cslib.Logics.Modal.Unimodal.Basic` semantic bridge |
| [`Applications/SMC.lean`](Papers/arxiv_2606_27041/Applications/SMC.lean) | §4.2 | 10-sorted `smcSymbols`, `IsSMCTerm`, `SMCAxiom`, `SMC.aid`, `SMC.conditional`, `SMC.swapCorrect`, `SMC.incrementMaxCorrect`, `SMC.ifCorrOfAuxZero`, concrete Plotkin frame `SMC.smcStandardFrame` + `SMC.smcStandardFrame_mem_frClass` |
| [`Applications/Protocols.lean`](Papers/arxiv_2606_27041/Applications/Protocols.lean) | §4.3 | `banSymbols`, `BAN.BANAxiom`, `BAN.nspkMutualAuthentication`, `BAN.banStandardFrame` + `BAN.banStandardFrame_mem_frClass`; `protSymbols`, `Protocols.IsProtTerm`, `Protocols.ProtAxiom`, `Protocols.ossCorrect`, `Protocols.protStandardFrame` + `Protocols.protStandardFrame_mem_frClass` |

### Main Results

1. **Syntax, Contexts & Hilbert Calculus** ([`Syntax.lean`](Papers/arxiv_2606_27041/Syntax.lean)):
   - Universe-polymorphic many-sorted signatures `Signature.{u}` and `Symbols.{u}` with
     propositional variables, nominals, constant nominals, and state variables.
   - The list-indexed formula family `FormL` (`Form symbs s := FormL symbs [s]`), avoiding mutual
     inductive boilerplate when defining polyadic operator applications.
   - Single-hole contexts `Context` with `Context.subst`, `Context.substContext`,
     `Context.AllElseNotFree`, and the occurrence-preservation theorem `Context.substNotIso` showing
     that if `C₁` and `C₂` point to distinct (non-isomorphic) occurrences within the same formula
     list `τ`, then substituting any formula `δ` at `C₁` yields a context `C₃` pointing to `C₂`'s
     target at an isomorphic position in `C₁.subst δ`.
   - The full Hilbert deductive system `Proof` matching Appendix Table 2 (extension axioms `ax`,
     propositional tautologies `Prop`, `K`, `Dual`, `K@`, `SelfDual`, `Agree`, `Back`, `Intro`,
     `Ref`, `Q1`, `Q2`, `Barcan` with free-variable side condition `AllElseNotFree`, `Barcan@`,
     `Nom`, `Name`, plus deduction rules `MP`, `UG`, `BroadcastS`, `Gen@`, `Name@`, `Paste`, `Gen`)
     and local syntactic consequence `LocalDerives` ($\Gamma \vdash^s_\Lambda \varphi$).
2. **Semantics & Frame-Soundness — Theorem 1** ([`Semantics.lean`](Papers/arxiv_2606_27041/Semantics.lean)):
   - Many-sorted Kripke frames `Frame.{u, v}`, models `Model.{u, v}`, state-variable assignments
     `Assignment`, satisfaction `Sat`, frame validity `ValidInFrame`, frame class `FrClass`
     ($\mathrm{Fr}(\Lambda)$), and local semantic entailment `LocalEntails`
     ($\Gamma \vDash^s_{\mathcal{C}} \varphi$).
   - `soundness`: every derivable theorem `Proof Λ s φ` is valid in every model
     `M ∈ FrClass Λ`.
   - `frame_soundness` (**Theorem 1**):
     `LocalDerives Λ Γ φ → LocalEntails (FrClass Λ) Γ φ`.
   - `barcan_without_sidecondition_unsound` (§3.3): concrete 2-world polyadic countermodel showing
     that dropping `Context.AllElseNotFree` from the polyadic Barcan axiom yields an unsound
     formula.
   - `frame_soundness_nonvacuous`: concrete multi-sorted, multi-world non-degenerate witness
     inhabiting `FrClass Λ`, a non-empty premise set `Γ`, and a non-tautological derivation.
3. **Applications & Upstream `Cslib` Integration**:
   - **DSL Subsort Example (§4.1)** ([`Applications/DSLAndS5.lean`](Papers/arxiv_2606_27041/Applications/DSLAndS5.lean)):
     3-sorted signature `exampleSymbols` (`One`, `Two`, `Three`, built-in `Nat` constant nominals,
     subsort embedding `one2Three`) with satisfaction characterization
     `exampleSubsortFormula_sat_iff`.
   - **Modal Fragment, S5 & `Cslib` Bridge (§4.4)**
     ([`Applications/DSLAndS5.lean`](Papers/arxiv_2606_27041/Applications/DSLAndS5.lean)): syntactic fragment predicate
     `Fragment`, basic modal fragment `isBase`, proof-fragment membership `Proof.inFragment`
     (non-vacuous on the mono-sorted hybrid signature `modalBaseSymbols`),
     axiomatic extension `S5Schema` / `s5Axioms`, derivation `S5Proof.posNecActual` of
     $\Diamond\Box\varphi \to \varphi$, and a semantic isomorphism (`sat_modal_iff_cslib`,
     `modalFrameOfRel_mem_s5FrClass`, `s5Proof_valid_cslib`, `posNecActual_valid_cslib`) connecting
     the paper's `ModalBase` models to upstream `Cslib.Logics.Modal.Unimodal.Basic` (`Cslib.Frame.ofRelation`,
     `Cslib.Logic.Modal.Unimodal.Model`, `Cslib.Logic.Modal.Satisfies.unimodal_t`,
     `Cslib.Logic.Modal.Satisfies.unimodal_five`).
   - **SMC Abstract Machine (§4.2)** ([`Applications/SMC.lean`](Papers/arxiv_2606_27041/Applications/SMC.lean)): 10-sorted
     signature `smcSymbols`, term-fragment predicate `IsSMCTerm`, operational and algebraic axioms
     `SMCAxiom`, derived rules `SMC.aid` and `SMC.conditional` (supporting arbitrary `IsSMCTerm`
     branch statements `SMCForm .stmt` and side-effecting boolean guards), program correctness
     derivations `SMC.swapCorrect`, `SMC.incrementMaxCorrect`, and `SMC.ifCorrOfAuxZero`, plus a
     concrete big-step operational Kripke frame `SMC.smcStandardFrame` verified in
     $\mathrm{Fr}(\Lambda_{\mathrm{SMC}})$ (`SMC.smcStandardFrame_mem_frClass`) with semantic
     corollaries `SMC.swapCorrect_semantic` and `SMC.incrementMaxCorrect_semantic`.
   - **Security Protocols (§4.3)** ([`Applications/Protocols.lean`](Papers/arxiv_2606_27041/Applications/Protocols.lean)):
     - *BAN Logic*: `banSymbols`, axioms `MMSK`/`MMPK`/`NV`/`JR`, Needham–Schroeder Public Key
       mutual authentication `BAN.nspkMutualAuthentication`, concrete non-degenerate sound frame
       `BAN.banStandardFrame` (`BAN.banStandardFrame_mem_frClass`,
       `BAN.banStandardFrame_nondegenerate`), and semantic corollary
       `BAN.nspk_mutual_authentication_semantic`.
     - *Hybrid Epistemic Protocol Logic (`Protocols`)*: `protSymbols`, term-fragment predicate
       `Protocols.IsProtTerm`, `OSS` axioms (`ProtAxiom.oss1`, `ProtAxiom.ossSendConfig`,
       `ProtAxiom.oss2`, `ProtAxiom.believeToKnow`), verification `Protocols.ossCorrect`, concrete
       non-degenerate sound frame `Protocols.protStandardFrame`
       (`Protocols.protStandardFrame_mem_frClass`, `Protocols.protStandardFrame_nondegenerate`),
       and semantic corollary `Protocols.oss_correct_semantic`.

## Formalization Notes

- **Signature DSL (§4.1)**: The paper's `hybrid_def` Lean macro elaborator is not formalized as
  a metaprogramming command; instead, each application signature (`exampleSymbols`,
  `modalBaseSymbols`, `smcSymbols`, `banSymbols`, `protSymbols`) is written directly via
  `Signature` and `Symbols` structures matching the elaborated definitions of Section 4.1.
- **SMC Post-State & Polyadic Diamond Term Guards (§4.2)**:
  - The paper's `ifCorr` postcondition omits the `aux ↦ 0` mutation performed by `aux ::= x` inside
    `swapPgm` (`SMC.ifCorr_literal_unsound` gives a concrete counterexample on `smcStandardFrame`
    when `aux` initially holds a non-zero value). `SMC.incrementMaxCorrect` tracks `aux ↦ 0`
    explicitly, and `SMC.ifCorrOfAuxZero` recovers the paper's post-state when `aux` begins at `0`.
  - Under the Table 1 Kripke semantics of $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall)$, any
    polyadic modal application $\sigma(\varphi_1, \dots, \varphi_n)$ is false whenever any argument
    $\varphi_i$ is unsatisfiable (e.g., $\bot$). Consequently, `SMCAxiom.aPDLUnionL`,
    `SMCAxiom.aPDLUnionR`, and `SMC.conditional` include the syntactic term-fragment guard
    `IsSMCTerm` on branch/untaken formulas so that every well-formed syntactic term—including
    constant and non-constant nominals, state variables, and compound SMC statements—remains
    satisfiable (`SMC.aPDLUnionL_unrestricted_unsound` and `SMC.conditional_unrestricted_unsound`
    refute the unguarded variants).
  - Similarly, `SMCAxiom.aMemSwap` (and `SMC.swapCorrect` / `SMC.incrementMaxCorrect`) uses
    distinct `String` constant nominals `varLit`, because syntactic inequality `x ≠ y` on
    arbitrary `SMCForm .var` terms permits two distinct non-constant nominals to denote the same
    variable in a model (`SMC.memSwap_nonCtNom_unsound`).
- **BAN & Hybrid Protocol Axioms (§4.3)**:
  - In `BAN`, `BANOp.shareKey` has argument order `(Agent, Message, Agent)` matching the grammar
    declaration in Section 4.3 (the prose `MMSK` snippet in Section 4.3 writes `shareKeyOp i j k`).
  - In `Protocols` (`OSS`), the paper presents `OSS₁` and `OSS₂` as illustrative excerpts and omits
    the send-configuration preservation axiom and belief-to-knowledge promotion rule needed to
    chain `OSS₁` with `OSS₂` into `K r (X i n)`; `ProtAxiom` supplies these explicitly via
    `ossSendConfig` and `believeToKnow`. As in `SMC`, `ProtAxiom.oss1`, `ProtAxiom.ossSendConfig`,
    `ProtAxiom.oss2`, and `Protocols.ossCorrect` include the syntactic term-fragment guard
    `Protocols.IsProtTerm` on arguments not already constrained by the antecedent so that
    unsatisfiable arguments like $\bot$ do not break soundness (`Protocols.oss1_unrestricted_unsound`
    and `Protocols.oss2_unrestricted_unsound`).
- **Modal Fragment (`ModalBase` / S5, §4.4)**: `modalBaseSymbols` populates `ctNom`, `nom`, and
  `svar` with `ULift String` so `ModalBase` remains a genuine mono-sorted hybrid signature on which
  `isBase` and `Proof.inFragment isBase` are non-vacuous (`isBase_nom_false`, `isBase_svar_false`,
  `inFragment_nonvacuous`).

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Alexandru Oltean, Bogdan Macovei, Ioana Leuştean)** ([https://github.com/alexoltean61/msphml-lean](https://github.com/alexoltean61/msphml-lean)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2606.27041; this Lean 4 package is an independent AI-generated formalization from the paper.
