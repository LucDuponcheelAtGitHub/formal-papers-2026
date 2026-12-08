# On Modal Logics of Full Products of Neighborhood Frames (`arXiv:2606.31852`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All definitions, intermediate claims, counterexamples, and main theorems in the compiled LaTeX source (`main.tex` and included sections) formalize without mathematical discrepancy under standard conventions (non-empty frame domains, natural-number indexing via `Fin 3` / `Option ℕ`, and `m ≥ max(st(α), st(β))` in place of strict `>` where `m = max(st(α), st(β))` suffices in Section 4.3).

## Source & Attribution

- **Title**: On Modal Logics of Full Products of Neighborhood Frames
- **Authors**: Rajab Aghamov, Andrey Kudinov, Maik Thanh Nguyen, Jakob Piribauer
- **Copyright**: Copyright © 2026 Aghamov, Kudinov, Nguyen & Piribauer
- **Source**: <https://arxiv.org/abs/2606.31852> (`arXiv:2606.31852v1`; AiML 2026 / EPTCS 447, 2026, pp. 1–15, DOI: `10.4204/EPTCS.447.1`, <https://doi.org/10.4204/EPTCS.447.1>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties of any kind, as set out in Section 5 of the CC BY 4.0 Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2606_31852.lean`, `Papers/arxiv_2606_31852/*.lean`), along with this `README.md`, is an AI-generated adaptation translating the definitions, theorems, and proofs of the source paper into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is **unconditional** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering every compiled section and formalizable mathematical result of `arXiv:2606.31852` (with no omitted sections, external postulates, or open-conjecture hypotheses).

In particular, the two main axiomatization theorems are formalized for arbitrary propositional variable types `P : Type v` (including `IsEmpty P` edge cases) and arbitrary world universes `w`:
- `MultiModal.nhdFullProdLogic_T_eq_logicT3m`: $\mathbf{T} \times_n^+ \mathbf{T} = (\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{mix})$.
- `MultiModal.nhdFullProdLogic_D_eq_logicD3m`: $\mathbf{D} \times_n^+ \mathbf{D} = (\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) \oplus (\mathrm{mix})$.
- `MultiModal.main_result`: conjunction of both characterizations.

Foundational neighborhood-modal infrastructure (multimodal syntax, Kripke and filter-neighborhood semantics, neighborhood bounded morphisms, normal logics and fusions, full products of Kripke and neighborhood frames, canonical models, Sahlqvist-style Kripke completeness, minimal filtrations, and finite model property for $\mathbf{T}$, $\mathbf{D}$, $\mathsf{T}_3\mathsf{m}$, and $\mathsf{D}_3\mathsf{m}$) resides in `PaperLib.Logic.NeighborhoodModal.{Syntax,Semantics,CanonicalModel,Products}`.

## Section-to-Module Mapping

| Source Section (the source archive) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| `sections/intro.tex` (van Benthem's counterexample to $(\mathrm{com})$, Example `\label{ex:sub-failure}`, Proposition `\label{prop:submix}`, Main Result `\label{mainresult}`) | `Papers/arxiv_2606_31852/Defs.lean`, `Papers/arxiv_2606_31852/MainResult.lean` | `MultiModal.realTopFrame`, `MultiModal.vanBenthemVal`, `MultiModal.axiomCom_notMem_nhdFullProdLogic_S4`, `MultiModal.twoCycleFrame`, `MultiModal.axiomSub_notMem_nhdFullProdLogic_D_of_twoCycle`, `MultiModal.axiomSub_mem_logicT3m`, `MultiModal.logicFusion_S4_addSet_axiomSub_eq_axiomMix`, `MultiModal.main_result` |
| `sections/prelim.tex` (syntax, normal logics, fusion, Kripke and neighborhood semantics, bounded morphisms) | `PaperLib/Logic/NeighborhoodModal/{Syntax,Semantics,Products}.lean` | `MultiModal.Formula`, `MultiModal.IsNormalLogic`, `MultiModal.logicFusion`, `MultiModal.KripkeFrame`, `MultiModal.NeighborhoodFrame`, `MultiModal.IsKripkeBoundedMorphism`, `MultiModal.IsNhdBoundedMorphism` |
| `sections/products.tex` (full neighborhood products, $\mathsf{T}_3\mathsf{m}$, $\mathsf{D}_3\mathsf{m}$, Proposition `Kripkemix`, Corollary `\label{prop:first-order}`, Proposition `\label{prop:lowerbound}`) | `Papers/arxiv_2606_31852/Prerequisites/Logic/NeighborhoodModal/Products.lean`, `Papers/arxiv_2606_31852/Defs.lean` | `MultiModal.NeighborhoodFrame.fullProd`, `MultiModal.nhdFullProdLogic`, `MultiModal.logicT3m`, `MultiModal.logicD3m`, `MultiModal.KripkeFrame.axiomMix_mem_logic_iff`, `MultiModal.KripkeFrame.logicT3m_subset_logic_iff`, `MultiModal.KripkeFrame.logicD3m_subset_logic_iff`, `MultiModal.logicT3m_subset_nhdFullProdLogic`, `MultiModal.logicD3m_subset_nhdFullProdLogic` |
| `sections/Kripkecompleteness.tex` (Proposition `\label{prop:fmp}`, Proposition `\label{prop:Tsoundcomplete}`, Theorem `\label{thm:Kripkecompleteness}`) | `PaperLib/Logic/NeighborhoodModal/CanonicalModel.lean`, `Papers/arxiv_2606_31852/Trees.lean` | `MultiModal.logicT3m_fmp`, `MultiModal.mem_logicT3m_iff_validOnFiniteFrames`, `MultiModal.logicD3m_fmp`, `MultiModal.mem_logicD3m_iff_validOnFiniteFrames`, `MultiModal.treeTr`, `MultiModal.treeTi`, `MultiModal.logicUniT_eq_treeTr_logic`, `MultiModal.logicUniD_eq_treeTi_logic`, `MultiModal.treeTsc`, `MultiModal.treeTim`, `MultiModal.logicT3m_eq_treeTsc_logic`, `MultiModal.logicD3m_eq_treeTim_logic` |
| `sections/pseudoinfinite.tex` (Remark, $N_\omega^r$, $N_\omega^i$, `forget` bounded morphism Lemma) | `Papers/arxiv_2606_31852/PseudoInfinite.lean` | `MultiModal.PseudoInfSeq`, `MultiModal.stabilizeIndex`, `MultiModal.forget`, `MultiModal.basicNhdR`, `MultiModal.basicNhdI`, `MultiModal.frameNr`, `MultiModal.frameNi`, `MultiModal.frameNr_not_kripke`, `MultiModal.frameNi_not_kripke`, `MultiModal.isNhdBoundedMorphism_forget_nr`, `MultiModal.isNhdBoundedMorphism_forget_ni`, `MultiModal.frameNr_logic_eq_logicUniT`, `MultiModal.frameNi_logic_eq_logicUniD` |
| `sections/boundedmorphism.tex` (Lemma `\label{lem:boundedmorphism}`, Theorems for $\mathbf{T} \times_n^+ \mathbf{T}$ and $\mathbf{D} \times_n^+ \mathbf{D}$) | `Papers/arxiv_2606_31852/MainResult.lean` | `MultiModal.pairStep`, `MultiModal.prodToTree`, `MultiModal.prodToTree_surjective`, `MultiModal.prodToTree_image_basicNhdR_prod`, `MultiModal.prodToTree_image_basicNhdI_prod`, `MultiModal.isNhdBoundedMorphism_prodToTree_nr`, `MultiModal.isNhdBoundedMorphism_prodToTree_ni`, `MultiModal.nhdFullProdLogic_T_eq_logicT3m`, `MultiModal.nhdFullProdLogic_D_eq_logicD3m` |
| `sections/conclusion.tex` (decidability via FMP) | `Papers/arxiv_2606_31852/Trees.lean`, `Papers/arxiv_2606_31852/MainResult.lean` | `MultiModal.mem_logicT3m_iff_validOnFiniteFrames`, `MultiModal.mem_logicD3m_iff_validOnFiniteFrames`, `MultiModal.main_result` |
