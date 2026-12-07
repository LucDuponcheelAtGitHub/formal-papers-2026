# Essence and Accident Modalities Meet Belnapian Truth Values

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaroslav Petrukhin, *Essence and accident modalities meet Belnapian truth values* (`arXiv:2610.08323v1`), compiled from `Essense.tex`.

## Source & Attribution

- **Title**: *Essence and accident modalities meet Belnapian truth values*
- **Author(s)**: Yaroslav Petrukhin
- **Copyright**: Copyright © 2026 Yaroslav Petrukhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08323 (`arXiv:2610.08323v1`); DOI: https://doi.org/10.1007/s11225-026-10250-z; Studia Logica, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of compiled definitions, propositions, lemmas, theorems, remarks, and the non-definability hypothesis from `Essense.tex` (`arXiv:2610.08323v1`, through `\end{document}` at line 1560) are formalized without `sorry`s, including full semantic and syntactic embeddings between $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$, $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$, and classical $\mathbf{S5}$, direct cut-free completeness, cut admissibility, universe invariance, and computable decidability.
- **Unconditional proof of Hypothesis 1**: The non-definability claim stated as Hypothesis 1 in Section 2 (that none of $\circ_j, \bullet_j, \widetilde{\circ}_j, \widetilde{\bullet}_j$ for $j \in \{t, f, T, F\}$ is definable from $\{\circ_b, \bullet_b, \widetilde{\circ}_b, \widetilde{\bullet}_b, \circ_n, \bullet_n, \widetilde{\circ}_n, \widetilde{\bullet}_n\}$ and the propositional connectives) is proved unconditionally in `ModalProperties.lean` (`EssenceFormula.hypo_one_not_truth_definable`) via 1-world vs. 2-world two-valued Kripke invariance.

## Module Overview

### Shared Library Modules (`PaperLib/`)

- `PaperLib/Order/Lattice/BelnapExpansions.lean`: Expands `BelnapFour` (from `PaperLib/Order/Lattice/BelnapBilattice.lean`) with `IsFalsified`, De–Omori Boolean negation `boolNeg` (${\sim}$), Arieli–Avron / $\mathbf{HBE}$ implication `hbeImp` ($\to$), Fitting conflation `confl` ($*$), and the support-pair characterization `eq_iff_designated_falsified`.
- `PaperLib/Logic/ProofTheory/RestallS5.lean`: Universe-polymorphic formalization of Restall's hypersequent calculus `RestallS5.Deriv` / `RestallS5.Proves` for classical propositional modal logic $\mathbf{S5}$, including Kripke semantics, derived structural rules (`iwL`, `iwR`, `ec`, `axGen`, `weakenCut`), non-invertibility of `(Merge)`, soundness, finite subset-maximal cut-free completeness, semantic cut admissibility, finite-world collapse, universe invariance, and computable decision procedures (`decideHyper`, `decideFormula`).

### Paper Modules (`Papers/arxiv_2610_08323/`)

- `Papers/arxiv_2610_08323.lean`: Root export module re-exporting all seven paper modules.
- `Papers/arxiv_2610_08323/Semantics.lean`: Classical $\mathbf{S5}$ essence/accident connectives (`classicalCirc`, `classicalBullet`, `classicalFalsEss`, `classicalFalsAcc`), syntax and four-valued Kripke semantics for $\mathscr{L}_{\Box\Diamond}^\neg$ (`FdeModalFormula`) and $\mathscr{L}_{\circ\bullet}^\neg$ (`EssenceFormula`) with all 24 modalities $\star_I$ and $\star_i$ (Definitions 2.1–2.7).
- `Papers/arxiv_2610_08323/ModalProperties.lean`: Modal dualities (Proposition 1), negation swap laws (Proposition 2), support/value indicator abbreviations `atSupport`/`atValue` and characterizations (Definition 2.8, Lemma 1), reductions to $\star_T$ (Proposition 3), and unconditional proofs of Hypothesis 1 (`not_definable_modalFour_tf_by_bn`, `not_definable_modalI_by_bn`, `hypo_one_not_truth_definable`).
- `Papers/arxiv_2610_08323/BoxDiaCalculus.lean`: The 33-rule hypersequent calculus $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (`FdeBoxDiaDeriv`, `FdeBoxDiaProves`), derived structural rules, direct soundness, and non-invertibility of `(Merge)` (Definitions 3.1–3.3, Remarks 1–2).
- `Papers/arxiv_2610_08323/EmbeddingBoxDia.lean`: Translation `f` (Definition 4.1), weak and strong syntactic embeddings (`wsynt4to2_left`, `wsynt4to2_right`, `synt4to2`, Lemma 2, Theorem 1), cut admissibility (`FdeBoxDiaProves.cut_admissible`, Theorem 2), semantic embeddings (`sem4to2L1_eq`, `sem4to2_l1`, `sem4to2L2_eq`, `sem4to2_l2`, `sem4to2_hyper`, `sem4to2`, Lemmas 3–4, Theorem 3), soundness and completeness (`fdeBoxDia_proves_iff_valid`, `fdeBoxDia_sound_and_complete`, Theorem 4), universe invariance, and computable decidability (`decideFdeBoxDiaHyper`, `decideFdeBoxDiaFormula`, Theorem 9).
- `Papers/arxiv_2610_08323/EssenceCalculus.lean`: Sequent-placement helpers (`EssenceSequent.addSigned`, `EssenceSequent.addVal`) and the hypersequent calculus $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ (`FdeEssenceDeriv`, `FdeEssenceProves`) covering all 25 propositional/structural rules, 32 Group-1 rules ($\star_I$), and 64 Group-2 rules ($\star_i$), together with derived structural and additive rules (Definition 3.4).
- `Papers/arxiv_2610_08323/EssenceCompleteness.lean`: Direct soundness (`FdeEssenceDeriv.sound`, `FdeEssenceProves.sound`), subformula closure (`EssenceFormula.subformulas`, `EssenceFormula.Hyper.subformulas`), finite subset-maximal cut-free completeness (`EssenceFormula.Hyper.Valid.cutFreeProves`), semantic cut admissibility (`FdeEssenceProves.cut_admissible`, Theorem 6), and direct soundness/completeness (`fdeEssence_proves_iff_valid`, `fdeEssence_sound_and_complete`, Theorem 8).
- `Papers/arxiv_2610_08323/EmbeddingEssence.lean`: Translation `g` (Definition 4.2), exact value-preservation and semantic embedding (`eval_g_eq`, `sem4to4_l1`, `sem4to4_l2`, `sem4to4_hyper`, `sem4to4`, Lemmas 6–7, Theorem 7), weak and strong syntactic embeddings (`wsynt4to4_left`, `wsynt4to4_right`, `synt4to4`, Lemma 5, Theorem 5), cut admissibility via embedding (`cutAdm2_via_embedding`, Theorem 6), completeness via embedding (`fdeEssence_sound_and_complete_via_embedding`, Theorem 8), universe invariance, and computable decidability (`decideFdeEssenceHyper`, `decideFdeEssenceFormula`, Theorem 9).

## Verification

```bash
lake build PaperLib.Order.Lattice.BelnapExpansions PaperLib.Logic.ProofTheory.RestallS5
lake exe runLinter --no-build PaperLib.Order.Lattice.BelnapExpansions PaperLib.Logic.ProofTheory.RestallS5
lake exe axioms --module 'Papers.arxiv_2610_08323'
```
