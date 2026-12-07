# Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth (`arXiv:2604.18526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Abilio Rodrigues and Marcelo E. Coniglio, *Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth* (`arXiv:2604.18526v1`), covering Sections 2–5 (`TwistAlgebra` through `FirstOrderProps`, plus counterexample verification in `Errata`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2604_18526`.

## Formalization Notes

Notes on three compiled statement discrepancies in `QLETF+.tex` (`arXiv:2604.18526v1`, 2026-04-20), together with compiling counterexamples on genuine carriers in [Papers/arxiv_2604_18526/Errata.lean](Papers/arxiv_2604_18526/Errata.lean).

### 1. Freshness Side Condition on $I\forall F$ vs. $E\forall F$ (Definition 4.1)

- **Source location**: Section 4.1, **Definition 4.1** (label `def.ND.qf`, `QLETF+.tex`, lines 1667–1669).
- **Note**: In the printed list of quantifier restrictions, the freshness condition requiring the witness constant $c$ not to occur in $A$, $C$, or any undischarged hypothesis on which $C$ depends (except $(A(c/x))^F$) is attached to the unary rule $I\forall F$ ($\neg\forall$ introduction for $F$), whereas the binary discharge rule $E\forall F$ ($\forall x\,A$ negated under $F$, discharging $(A(c/x))^F$) is left without that restriction.
- **Counterexample (`Errata.lean`)**:
  - `NDQFPaperDef41` literalizes Definition 4.1 with the freshness restriction on `allNegRelIntro` ($I\forall F$) and no freshness restriction on `allNegRelElim` ($E\forall F$).
  - Over the countable-constant unary-predicate language `errataLang1`, `errata_def41_derivable` shows that `NDQFPaperDef41` derives $(P(c_0))^F$ from $(\forall x_0\, P(x_0))^F$ by taking $C := (P(c_0))^F$.
  - `errataStruct1` (a two-element `Bool` structure with $c_0 \mapsto \mathsf{false}$, $P(\mathsf{false}) = v_T$, and $P(\mathsf{true}) = v_F$) satisfies $(\forall x_0\, P(x_0))^F$ (`errataStruct1_models_premise`) and refutes $(P(c_0))^F$ (`errataStruct1_not_models_concl`), proving `not_sound_ndqfPaperDef41`.
- **Formalization resolution**: In `FirstOrderDeduction.lean`, `NDQF` places the freshness restriction on binary `NDQF.allNegRelElim` ($E\forall F$) while leaving unary `NDQF.allNegRelIntro` ($I\forall F$) unrestricted (matching $E\exists T$), under which soundness (**Theorem 4.13**) and completeness (**Theorem 4.18**) hold.

### 2. Omission of Unrestricted $CD$ from $ND'_{QF}$ (Proposition 4.2)

- **Source location**: Section 4.1, **Proposition 4.2** (label `prop.ND.con.qf`, `QLETF+.tex`, lines 1739–1744).
- **Note**: Proposition 4.2 characterizes the primitive-connective natural deduction system $ND'_{QF}$ as adding the eight quantifier rules ($\forall I, \forall E, \exists I, \exists E, \neg\forall I, \neg\forall E, \neg\exists I, \neg\exists E$), the six $\circ$-quantifier rules, and $CD^\circ$ to $ND'_F$, omitting the unrestricted constant-domain rule $CD$: from $\forall x\,(B \lor A)$ with $x$ not free in $B$, infer $B \lor \forall x\,A$. Without unrestricted $CD$, the constant-domain schema $\forall x_0\,(q \lor P(x_0)) \vdash q \lor \forall x_0\,P(x_0)$ is underivable when $q$ is non-classical.
- **Counterexample (`Errata.lean`)**:
  - `NDQFPrimeNoCD` formalizes $ND'_{QF}$ without `cd` while retaining `cdPosRel` ($CD^\circ$) and all listed quantifier and $\circ$-quantifier rules.
  - Over `errataLang2` (infinitely many constants, nullary predicate `qSent`, unary predicate `pForm`), `ndqf_cd_instance` shows `NDQF {(qSent.or pForm).all 0} (qSent.or (pForm.all 0))`.
  - A two-world variable-domain Kripke semantics (`evalTrue` over `Bool` at the upper world and `evalFalse` at the root with a reduced domain, `ndqfPrimeNoCD_kripke_sound`) preserves every rule of `NDQFPrimeNoCD` without validating the $CD$ instance, proving `not_ndqfPrimeNoCD_cd_instance` and `exists_ndqf_not_ndqfPrimeNoCD`.
- **Formalization resolution**: In `FirstOrderPrimeSystem.lean`, `NDQFPrime` includes `NDQFPrime.cd` alongside `NDQFPrime.cdPosRel` ($CD^\circ$), establishing `ndqfPrime_iff_ndqf : NDQFPrime Γ A ↔ NDQF Γ A`.

### 3. Omission of Unary $\circ$-Rules ($I\circ\circ, I\circ\neg, E\circ\neg$) from $ND'_F$ (Proposition 3.1)

- **Source location**: Section 3, **Proposition 3.1** (label `prop.ND.con.letfp`, `QLETF+.tex`, lines 793–838).
- **Note**: Proposition 3.1 states that $ND_F'$ is obtained by adding the ten binary $\circ$-propagation rules for $\land$ and $\lor$ to the minimal system $LET_F^-$ (**Definition 2.1**, `QLETF+.tex`, lines 287–329), omitting the three unary $\circ$-rules $I\circ\circ$ (`conConIntro`), $I\circ\neg$ (`conNegIntro`), and $E\circ\neg$ (`conNegElim`) introduced in **Definition 2.2** (`QLETF+.tex`, line 352). Without these three unary rules, nothing is derivable from the empty set of premises and $\circ A$ and $\circ \neg A$ are not interderivable.
- **Counterexample (`Errata.lean`)**:
  - `NDFPrimePaperProp31` literalizes the rule list of Proposition 3.1 (`NDFMinus` plus the ten binary $\circ$-rules).
  - Every rule of `NDFPrimePaperProp31` requires at least one premise (`NDFPrimePaperProp31.nonempty_premises`), so nothing is derivable from `∅` (`not_ndfPrimePaperProp31_empty`).
  - A four-coordinate valuation semantics (`QuadVal`) preserving `NDFMinus` and all ten binary $\circ$-rules refutes both $\circ p \vdash \circ\neg p$ (`not_ndfPrimePaperProp31_con_to_con_neg`, `exists_ndf_not_ndfPrimePaperProp31`) and $\circ\neg p \vdash \circ p$ (`not_ndfPrimePaperProp31_con_neg_to_con`).
- **Formalization resolution**: In `PropositionalProps.lean` (`NDFPrime`) and `FirstOrderPrimeSystem.lean` (`NDQFPrime`), the three unary $\circ$-rules `conConIntro`, `conNegIntro`, and `conNegElim` are retained, under which `ndfPrime_iff_ndf : NDFPrime Γ A ↔ NDF Γ A` and `ndqfPrime_iff_ndqf : NDQFPrime Γ A ↔ NDQF Γ A` hold.

## Source & Attribution

- **Title**: *Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth*
- **Author(s)**: Abilio Rodrigues, Marcelo E. Coniglio
- **Copyright**: Copyright © 2026 Abilio Rodrigues, Marcelo E. Coniglio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18526 (`arXiv:2604.18526v1`, 2026-04-20); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `QLETF+.tex` (`arXiv:2604.18526v1`, 2026-04-20) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiom extensions or `sorry`.
- First-order languages are represented using Mathlib's `FirstOrder.Language.{u, v}` (`L.Constants`, `L.Relations`, constant expansions `L[[α]]`, and `L.lhomWithConstants`), and first-order structures bridge directly to `FirstOrder.Language.Structure` (`QStruct.toMathlibStructure`).
- The Lindenbaum construction (`WitnessTower.lean`, `Lindenbaum.lean`) generalizes the countable enumeration of Section 4.4 to arbitrary-cardinality first-order languages via an `ℕ`-indexed witness-language tower and Zorn's lemma, and completeness (`Completeness.lean`) is proved in arbitrary domain universes `Type w`.
- Three statement discrepancies in the compiled preprint—the printed freshness side condition on unary $I\forall F$ instead of binary $E\forall F$ in **Definition 4.1**, the omission of unrestricted $CD$ from $ND'_{QF}$ in **Proposition 4.2**, and the omission of the three Definition 2.2 unary $\circ$-rules from $ND'_F$ in **Proposition 3.1**—are amended in `NDQF`, `NDQFPrime`, and `NDFPrime`, and accompanied by compiling counterexamples in `Errata.lean` (see `## Formalization Notes`).

## Module Map

| Module | Sections / Items | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_18526/TwistAlgebra.lean` | Sec. 2.3 (Def. 2.5–2.6), Sec. 4.2 (Def. 4.6(6)–(7), Lem. 4.9) | `IsSnapshot`, `TwistVal`, `TwistVal.{and,or,negOp,conOp,forallOp,existsOp}`, `TwistVal.rel_forallOp_eq_true_iff`, `TwistVal.rel_existsOp_eq_true_iff` |
| `Papers/arxiv_2604_18526/TwistEndo.lean` | Algebraic congruence tool (Thm. 3.7, Thm. 5.4) | `TwistEndo`, `endId`, `endSwapBN`, `endCollapseB`, `endCollapseN`, `eq_of_endo_pos_eq` |
| `Papers/arxiv_2604_18526/Propositional.lean` | Sec. 2 (Def. 2.1–2.6, Thm. 2.7), Sec. 3 (Lem. 3.4, Def. 3.5–3.6), Sec. 4.2 (Prop. 4.8) | `PropFormula`, `NDFMinus`, `NDF`, `IsBivaluation`, `IsSixValuation`, `PropFormula.BivalEntails`, `PropFormula.SixValEntails`, `ndf_sixValEntails_bivalEntails_tfae`, `matImp` counterexamples |
| `Papers/arxiv_2604_18526/PropositionalProps.lean` | Sec. 3 (Prop. 3.1–3.3, Thm. 3.7, Prop. 3.8–3.11) | `NDFPrime`, `ndfPrime_iff_ndf`, `ndf_con_*`, `ndf_incon_*`, `ndf_replacement`, `IsDNF`, `IsCNF`, `exists_dnf`, `exists_cnf` |
| `Papers/arxiv_2604_18526/FirstOrderSyntax.lean` | Sec. 4.1 (syntax & substitution), Sec. 5 (Def. 5.1) | `QTerm`, `QFormula`, `NoVoidQuantifiers`, `IsSent`, `QSent`, `substConst`, `complexity` |
| `Papers/arxiv_2604_18526/FirstOrderTranslation.lean` | Sec. 4.1, 4.4, 5 syntactic transport | `QFormula.mapConst`, `QFormula.mapLang`, `ofConstMap`, `QFormula.renameVar` |
| `Papers/arxiv_2604_18526/FirstOrderDeduction.lean` | Sec. 4.1 (Def. 4.1) | `NDQF`, `NDQF.isSent`, `NDQF.mono`, `NDQF.mapLang`, `NDQF.mapConst` |
| `Papers/arxiv_2604_18526/FirstOrderCut.lean` | Sec. 4.1 syntactic metatheory | `NDQF.iff_exists_finite_subset`, `NDQF.cut`, `NDQF.cut_insert`, `QFormula.MutuallyDerivable` |
| `Papers/arxiv_2604_18526/FirstOrderPrimeSystem.lean` | Sec. 4.1 (Prop. 4.2) | `NDQFPrime`, `ndqfPrime_iff_ndqf` |
| `Papers/arxiv_2604_18526/FirstOrderSemantics.lean` | Sec. 4.2 (Def. 4.3, Prop. 4.4, Def. 4.5–4.6) | `QStruct`, `toMathlibStructure`, `QTripleStruct`, `qStructEquivTripleStruct`, `diagramVal`, `QStruct.Models`, `SixValEntailsOn`, `SixValEntails`, `QStruct.mapTwistEndo` |
| `Papers/arxiv_2604_18526/FirstOrderBivaluation.lean` | Sec. 4.2 (Def. 4.7, Prop. 4.8, Prop. 4.10–4.12) | `IsQBivaluation`, `BivalEntailsOn`, `BivalEntails`, `bivalOfVal`, `valOfBival`, `sixValEntails_iff_bivalEntails` |
| `Papers/arxiv_2604_18526/FirstOrderSoundness.lean` | Sec. 4.3 (Thm. 4.13) | `NDQF.sixValEntailsOn`, `NDQF.sixValEntails`, `NDQF.bivalEntailsOn`, `NDQF.bivalEntails` |
| `Papers/arxiv_2604_18526/ConservativeExtension.lean` | Sec. 4.4 constant-expansion invariance | `liftConstsHom`, `ndqf_of_mapLang_lhomWithConstants` |
| `Papers/arxiv_2604_18526/HenkinSets.lean` | Sec. 4.4 (Def. 4.14, Lem. 4.15 `(1)–(18)`) | `IsHenkinSet`, `IsRegularSet`, `IsRegularHenkinSet`, `IsRegularHenkinSet.mem_*` |
| `Papers/arxiv_2604_18526/WitnessTower.lean` | Sec. 4.4 (Lem. 4.16 witness hierarchy) | `PrefixW`, `StepW`, `HenkinWitness`, `toInfHom`, `ndqf_of_mapLang_toInfHom`, `foldOr` |
| `Papers/arxiv_2604_18526/Lindenbaum.lean` | Sec. 4.4 (Lem. 4.16) | `exists_regularHenkinSet_extension` |
| `Papers/arxiv_2604_18526/Completeness.lean` | Sec. 4.4 (Lem. 4.17, Thm. 4.18, Cor. 4.19) | `canonicalStruct`, `canonicalBival`, `canonicalStruct_models_iff`, `ndqf_of_sixValEntails`, `ndqf_iff_sixValEntails`, `ndqf_sixValEntails_bivalEntails_tfae` |
| `Papers/arxiv_2604_18526/FirstOrderReplacement.lean` | Sec. 5 (Prop. 5.2, Prop. 5.3, Thm. 5.4, Prop. 5.5) | `ndqf_con_all_mutuallyDerivable`–`ndqf_ex_and_mutuallyDerivable`, `QFormula.IsReplacement`, `ndqf_replacement`, `QFormula.IsAlphaEquiv`, `QFormula.IsAlphaEquiv.mutuallyDerivable` |
| `Papers/arxiv_2604_18526/FirstOrderProps.lean` | Sec. 3/5 (particles, Thm. 5.6) | `QFormula.IsGenLiteral`, `QFormula.IsTopParticle`, `QFormula.IsBottomParticle`, `QFormula.IsStrictPrenex`, `QFormula.IsPrenex`, `exists_strictPrenex`, `exists_prenex` |
| `Papers/arxiv_2604_18526/Errata.lean` | Counterexamples to Prop. 3.1, Def. 4.1, & Prop. 4.2 | `NDFPrimePaperProp31`, `exists_ndf_not_ndfPrimePaperProp31`, `NDQFPaperDef41`, `not_sound_ndqfPaperDef41`, `NDQFPrimeNoCD`, `exists_ndqf_not_ndqfPrimeNoCD` |
