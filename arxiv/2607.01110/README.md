# Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered Frames

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alfredo Burrieza, *"Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"* (`arXiv:2607.01110v1`).

## Source & Attribution

- **Title**: *Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered Frames*
- **Author(s)**: Alfredo Burrieza
- **Copyright**: Copyright © 2026 Alfredo Burrieza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01110 (`arXiv:2607.01110v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Namespace**: `Papers.arxiv_2607_01110` (exported via `Papers/arxiv_2607_01110.lean`).
- **Axioms**: Every theorem and counterexample in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Coverage**: All definitions, algebraic characterisations, positive defining schemas, surjective frame p-morphism and valuation-transfer counterexamples (covering all eight appendix figures), minimal-frame classifications under both standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal interpretations, Uniform-Domain (`U-Dom`) arrow-style characterisations and coincidence theorems, and indexed modal-temporal equivalence results in `arXiv:2607.01110v1` are formalized on canonical `Mathlib` types (`PFun`, `Set`, `ULift`, `Fin`).
- **Source Discrepancies**: Three statement-level discrepancies identified in `arXiv:2607.01110v1` (the universal quantifier wording in Theorem 3.8, transposed strict-semantics schema labels in Section 4.3.2, and missing modal-depth / inert-flow hypotheses in Appendix Lemma A.2.2) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents & Source Sections |
| :--- | :--- |
| `Papers/arxiv_2607_01110.lean` | Root export module importing all ten submodules. |
| `Papers/arxiv_2607_01110/SyntaxSemantics.lean` | Sections 2.1–2.3 & 2.5: relational/order preliminaries, the five order types ($\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}, \mathsf{LO}, \mathsf{sLO}$), the nine functional properties of partial functions, syntax of $L_{T\times W}$ and defining schemas, general functional frames (`FunctionalFrame`), coordinates, functional models (`FunctionalModel`), standard vs. strict temporal semantics (`TemporalSem`), and Convention (RC). |
| `Papers/arxiv_2607_01110/AlgebraicCharacterizations.lean` | Section 2.4 & Section 3 foundations: per-function and class-aggregate arrow-style characterisations (Theorems 2.3–2.5, Remarks 2.2–2.3, Example 2.1), frame-class definability (`DefinesClass`, `IsDefinableIn`, `SingleFormulaDefinesPropIn`), functional bisimulations and modal invariance (Definition 3.2, Lemma 3.3), surjective frame p-morphisms (`SurjectiveFramePMorphism`), and image-modal correspondence (Observation 1, Lemma 3.4). |
| `Papers/arxiv_2607_01110/Defs.lean` | Sections 3.1, 4.1, 4.3.2 & Appendix A.2 definitions: universe lifting (`FunctionalFrame.ulift`), purely temporal frames (`IsPurelyTemporal`), minimal frames ($\mathsf{O}^2$, Definition 4.1, Corollary 4.2), uniform-domain frames (`IsUDom`, `udomOrderFrameClass`), functional modal depth (`Formula.modalDepth`), inert-flow satisfaction (`Formula.HoldsOnInertFlow`), and the indexed language $L^{\mathfrak{I}}$ with minimal projections (Definition A.2.1). |
| `Papers/arxiv_2607_01110/MultiflowDefinability.lean` | Section 3 & Appendix A.3 (Figures 1–5): positive definability of totality and surjectivity in $\mathsf{LO}$ and $\mathsf{sLO}$ (Theorem 3.5), p-morphism undefinability counterexamples for Figures 1–5 (Theorem 3.6), complete multiflow classification (Theorem 3.7, Table 1), expressive divergence of $(G, H)$ vs. $(G^\ast, H^\ast)$ over purely temporal frames (Theorem 3.8), and strict-semantics multiflow invariance (Section 3.2). |
| `Papers/arxiv_2607_01110/MinimalSchemas.lean` | Sections 4.1–4.2 & Appendix A.1 positive schemas: dual past-segment order characterisations, frame-validity equivalences over $\mathsf{O}^2$ under standard and strict semantics for non-totality, constancy, injectivity, monotonicity, strict monotonicity, antitonicity, and strict antitonicity, past-oriented mirror schemas (Remark A.1.1), and modal-depth-$1$ bounds. |
| `Papers/arxiv_2607_01110/MinimalUndefinability.lean` | Sections 4.1–4.2 & Appendix A.3 (Figures 6–8): p-morphism constancy preservation (Claim 1), direct valuation-transfer undefinability of constancy in non-linear minimal frames, and surjective p-morphism counterexamples for Figures 6–8. |
| `Papers/arxiv_2607_01110/MinimalFrames.lean` | Sections 4.1–4.2 & Appendix A.1 classifications: assembly of complete definability classifications over minimal frames ($\mathsf{O}^2$) under standard semantics (Theorem 4.3, Lemmas 4.4–4.7, Tables 2 & A.1) and strict semantics (Lemmas 4.8–4.9, Theorem 4.10, Tables 3 & A.2), plus canonical depth-$\le 1$ defining formulas. |
| `Papers/arxiv_2607_01110/UniformDomain.lean` | Section 4.3.2 (Part 1): arrow-style aggregate characterisations over U-Dom frames (Theorem 4.11) and U-Dom defining schemas for totality, surjectivity, non-totality, constancy, and injectivity. |
| `Papers/arxiv_2607_01110/UniformDomainClassification.lean` | Section 4.3.2 (Part 2): U-Dom defining schemas for monotonicity, strict monotonicity, antitonicity, and strict antitonicity, strict-semantics label-transposition counterexample (`udomStrictLabelFrame`), and full coincidence of U-Dom and minimal-frame definability (Theorem 4.12). |
| `Papers/arxiv_2607_01110/IndexedFrames.lean` | Section 4.3.1 & Appendix A.2: inert-flow satisfaction criteria, depth-$1$ and depth-$2$ counterexamples to unrestricted minimal-projection validity transfer, sharp repaired validity transfer (Lemma A.2.2), and full definability equivalence between minimal frames ($\mathsf{O}^2$) and indexed frames of type $\mathsf{O}$ (Theorem A.2.3, Corollary A.2.4). |

## Paper-to-Lean Correspondence

- **Definitions 2.1–2.2 & Remark 2.1 (Functional frames, coordinates, aggregate images)**: `FunctionalFrame`, `FunctionalFrame.fwDom`, `FunctionalFrame.Coord`, `FunctionalFrame.fwImage`, `FunctionalFrame.disjoint_singleFuncImage`.
- **Theorems 2.3–2.5, Remarks 2.2–2.3, Example 2.1 (Arrow-style characterisations)**: `isTotalPFun_iff_subset`, `isInjectivePFun_iff_subset`, `isSurjectivePFun_iff_subset`, `isIncreasingPFun_iff_subset`, `isDecreasingPFun_iff_subset`, `isStrictlyIncreasingPFun_iff_subset`, `isStrictlyDecreasingPFun_iff_subset`, `isConstantPFun_iff_subset`, `FunctionalFrame.satisfiesFuncProp_totality_iff`, `FunctionalFrame.satisfiesFuncProp_surjectivity_iff`, `exampleFalloFrame_not_injectivity_aggregate_subset`.
- **Definitions 2.6–2.7 (Functional models and truth)**: `FunctionalModel`, `TemporalSem`, `Formula.truthSet`, `Formula.ValidInFrame`, `Formula.truthSet_standard_eq_strict_of_irrefl`.
- **Definitions 3.1–3.2, Lemma 3.3, Observation 1, Lemma 3.4**: `IsDefinableIn`, `IsFunctionalBisimulation`, `IsFunctionalBisimulation.satisfies_iff`, `SurjectiveFramePMorphism`, `FunctionalFrame.fwImage_eq_biUnion_singleton`, `FunctionalFrame.toCoord_image_subset_truthSet_box_iff`.
- **Theorems 3.5–3.7 & Figures 1–5 (Multiflow classification)**: `validInFrame_formTot_iff_satisfiesFuncProp_totality`, `validInFrame_formSurj_iff_satisfiesFuncProp_surjectivity`, `isDefinableIn_orderFrameClass_iff`, `isDefinableIn_strict_orderFrameClass_iff_standard`.
- **Theorem 3.8 (Expressive divergence in purely temporal frames)**: `exists_formula_invariant_standard_strict`, `not_exists_strict_equiv_standard_G`, `not_exists_standard_equiv_strict_G`.
- **Definition 4.1, Corollary 4.2, Theorem 4.3, Lemmas 4.4–4.7, Claim 1, Figures 6–8 (Minimal frames under standard semantics)**: `FunctionalFrame.IsMinimal`, `minimalOrderFrameClass`, `isDefinableIn_standard_minimalOrderFrameClass_iff`.
- **Lemmas 4.8–4.9 & Theorem 4.10 (Minimal frames under strict semantics)**: `isDefinableIn_strict_prop_persistence`, `isDefinableIn_strict_minimalOrderFrameClass_iff`, `isDefinableIn_minimalOrderFrameClass_iff`.
- **Theorems 4.11–4.12 (Uniform-domain frames)**: `FunctionalFrame.udom_linear_arrow_characterizations`, `udom_order_arrow_characterizations`, `isDefinableIn_udomOrderFrameClass_iff_minimalOrderFrameClass`, `isDefinableIn_udomOrderFrameClass_iff`.
- **Definition A.2.1, Lemma A.2.2, Theorem A.2.3, Corollary A.2.4 (Indexed frames)**: `BundledIndexedFrame.minimalProj`, `indexed_schema_valid_iff_minimalProj_valid`, `isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass`, `isIndexedDefinableIn_iff_isMinimalDefinable`.

## Formalization Notes

This document records statement-level discrepancies encountered when formalizing Alfredo Burrieza, *"Definability of Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"* (`arXiv:2607.01110v1`, `Functional_definibilidad_ordered_frames.tex`), together with compiling counterexamples on genuine carriers and the sharp formulations proved in Lean 4.

### 1. Universal Quantification over Formulas in Expressive Divergence (Theorem 3.8)

- **Compiled source location**: Section 3.1, Theorem 3.8 (`Functional_definibilidad_ordered_frames.tex`, lines 800–802).
- **Source statement**: *"In the purely temporal setting, the standard and strict interpretations of $L_{T\times W}$ are not expressively equivalent. Specifically, there is no formula that remains invariant when switching between the standard ($G, H$) and the strict ($G^\ast, H^\ast$) interpretations across all models."*
- **Discrepancy**: Read literally as quantifying over all formulas $A \in L_{T\times W}$, the second sentence does not hold: any formula containing no temporal operators $G$ or $H$ (such as $\bot$ or an atomic proposition $p$) has identical truth sets under the standard and strict interpretations in every functional model.
- **Counterexample & Lean formalization**:
  - `exists_formula_invariant_standard_strict` (`Papers/arxiv_2607_01110/MultiflowDefinability.lean`) exhibits `Formula.var p` (for any nonempty variable supply `V`) and proves `A.truthSet .standard M = A.truthSet .strict M` for every functional frame `F` and model `M`.
  - Parts (i) and (ii) of the preprint's proof establish the intended mutual non-reducibility of the temporal operators over purely temporal frames: no formula evaluated under `.strict` agrees with the `.standard` truth set of $Gp$ across all purely temporal frames (`not_exists_strict_equiv_standard_G`), and no formula evaluated under `.standard` agrees with the `.strict` truth set of $G^\ast p$ across all purely temporal linearly ordered frames (`not_exists_standard_equiv_strict_G`).

### 2. Transposed Strict-Semantics U-Dom Formula Labels (Section 4.3.2)

- **Compiled source location**: Section 4.3.2, comparison with Uniform-Domain constraints (`Functional_definibilidad_ordered_frames.tex`, lines 1338–1341).
- **Source statement**: Under the standard interpretation (lines 1326–1329), $(UD\text{-}Inc) : \square Gp \to (\square\bot \lor G\square p)$ and $(UD\text{-}Dec) : \square Gp \to (\square\bot \lor H\square p)$ designate the monotonicity and antitonicity schemas for non-strict orders, while $(UD\text{-}StrInc) : \square(p \land Gp) \to (\square\bot \lor G\square p)$ and $(UD\text{-}StrDec) : \square(p \land Gp) \to (\square\bot \lor H\square p)$ designate the monotonicity and antitonicity schemas for strict orders. In lines 1338–1341, carrying those same labels over to the strict temporal interpretation ($G^\ast, H^\ast$) writes:
  - $(UD\text{-}Inc)_\ast : \square G^\ast p \to (\square\bot \lor G^\ast\square p)$
  - $(UD\text{-}StrInc)_\ast : \square(p \land G^\ast p) \to (\square\bot \lor G^\ast\square p)$
  - $(UD\text{-}Dec)_\ast : \square G^\ast p \to (\square\bot \lor H^\ast\square p)$
  - $(UD\text{-}StrDec)_\ast : \square(p \land G^\ast p) \to (\square\bot \lor H^\ast\square p)$
- **Discrepancy**: Under $(G^\ast, H^\ast)$, the distinction between non-strict and strict orders disappears (as already reflected in Table A.2, lines 1574–1580). Consequently, the roles of $(UD\text{-}Inc)_\ast / (UD\text{-}StrInc)_\ast$ and $(UD\text{-}Dec)_\ast / (UD\text{-}StrDec)_\ast$ are transposed relative to ordinary vs. strict monotonicity and antitonicity: across all five order types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE}, \mathsf{PO}, \mathsf{LO}, \mathsf{sLO}\}$, $(UD\text{-}StrInc)_\ast$ and $(UD\text{-}StrDec)_\ast$ define monotonicity and antitonicity, whereas $(UD\text{-}Inc)_\ast$ and $(UD\text{-}Dec)_\ast$ define strict monotonicity and strict antitonicity.
- **Counterexample & Lean formalization**:
  - Across every order type `O`, the 1-flow U-Dom frame `udomStrictLabelFrame O` over `Unit` with $T_{()} = \mathrm{Fin}\ 2$ and constant total function $f(0) = f(1) = 0$ satisfies monotonicity and antitonicity, fails strict monotonicity and strict antitonicity, validates `Formula.formUDStrInc p` and `Formula.formUDStrDec p` under `.strict`, and falsifies `Formula.formUDInc p` and `Formula.formUDDec p` under `.strict` (`udomStrictLabelFrame_counterexample` and `not_singleFormulaDefinesPropIn_strict_*` in `Papers/arxiv_2607_01110/UniformDomainClassification.lean`).
  - The sharp equivalences are proved in `validInFrame_formUDStrInc_strict_iff_monotonicity_of_isUDom`, `validInFrame_formUDInc_strict_iff_strictMonotonicity_of_isUDom`, `validInFrame_formUDStrDec_strict_iff_antitonicity_of_isUDom`, and `validInFrame_formUDDec_strict_iff_strictAntitonicity_of_isUDom`.

### 3. Modal-Depth and Inert-Flow Hypotheses in Minimal-Projection Validity Transfer (Lemma A.2.2)

- **Compiled source location**: Appendix A.2, Lemma A.2.2 (`Functional_definibilidad_ordered_frames.tex`, lines 1618–1633).
- **Source statement**: For an indexed frame $\Sigma^{\mathfrak{I}} = (W, \mathcal{T}, \mathcal{F})$ of order type $\mathsf{O}$ and an arbitrary formula $A \in L_{T\times W}$, Lemma A.2.2 asserts without restriction on $A$ that $\Sigma^{\mathfrak{I}} \models \{A(i) \mid i \in \mathfrak{I}\}$ if and only if $\Sigma_{wi} \models A$ for every minimal projection $\Sigma_{wi}$.
- **Discrepancy**: By Definition A.2.1 in Appendix A.2 (lines 1606–1616), whenever $i \in W$ and $f_{wi}$ exists, $\Sigma_{wi} = (\{w, i\}, \{(T_w, R_w), (T_i, R_i)\}, \{f_{wi}\})$ retains the target flow $i$ while discarding all functions outgoing from $i$ (when $i \neq w$). As a result, unrestricted validity transfer fails for two independent reasons across all five order types $\mathsf{O}$ and both temporal interpretations:
  1. *Target-flow inertness at functional modal depth $1$*: For $A = \lozenge \top$ (`A.modalDepth = 1`), on `validityTransferCounterexampleDepthOne O` over `Fin 2` with singleton flows and all four functions $f_{00}, f_{01}, f_{10}, f_{11}$ total, $\Sigma^{\mathfrak{I}} \models \{\langle i \rangle \top \mid i \in \mathrm{Fin}\,2\}$ holds, yet $\Sigma_{01} \not\models \lozenge \top$ at target flow $1$ because $\mathcal{F}_1 = \varnothing$ in $\Sigma_{01}$ (`exists_counterexample_validity_transfer_modalDepth_one`).
  2. *Nested modalities at functional modal depth $2$ even with inert-flow satisfaction*: For $A = \square \lozenge \top$ (`A.modalDepth = 2`, which holds on all inert flows via `holdsOnInertFlow_box_dia_top`), on `validityTransferCounterexampleDepthTwo O` over `Fin 2` with active total functions $\{f_{01}, f_{11}\}$ and $f_{00} = f_{10} = \varnothing$, $\Sigma^{\mathfrak{I}} \models \{[i]\langle i \rangle \top \mid i \in \mathrm{Fin}\,2\}$ holds, yet $\Sigma_{01} \not\models \square \lozenge \top$ at source flow $0$ because $\Sigma_{01}$ drops $f_{11}$ (`exists_counterexample_validity_transfer_modalDepth_two`).
- **Repair & Lean formalization**:
  - In `Papers/arxiv_2607_01110/IndexedFrames.lean`, source-flow validity transfer holds unconditionally whenever `A.modalDepth ≤ 1` (`indexed_schema_valid_iff_minimalProj_source_truth`), and full minimal-projection validity transfer holds whenever `A.modalDepth ≤ 1` and `Formula.HoldsOnInertFlow sem A O` (`indexed_schema_valid_iff_minimalProj_valid`).
  - Because every formula in any set defining a functional property over $\mathsf{O}^2$ automatically satisfies `Formula.HoldsOnInertFlow` (`Formula.holdsOnInertFlow_of_definesClass_minimalOrderFrameClass`, `Formula.holdsOnInertFlow_of_singleFormulaDefinesPropIn_minimalOrderFrameClass`), Theorem A.2.3 (`isIndexedDefinableIn_iff_isDefinableIn_minimalOrderFrameClass`) and Corollary A.2.4 hold in full generality without additional assumptions.
