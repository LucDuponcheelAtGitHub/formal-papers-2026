# Formalization of *A new kind of anti-foundation axioms* (`arXiv:2608.21682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Daheng Ju, *A new kind of
anti-foundation axioms* (`arXiv:2608.21682v1`, `main.tex`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *A new kind of anti-foundation axioms*
- **Author(s)**: Daheng Ju
- **Copyright**: Copyright © 2026 Daheng Ju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21682 (`arXiv:2608.21682v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: All compiled definitions, facts, lemmas, theorems, corollaries, and
  questions in `main.tex` (up to `\end{document}`, excluding the
  author's disabled `\iffalse...\fi` block at lines 303–344) are formalized faithfully inside
  `namespace Papers.arxiv_2608_21682`.
- **Formalization choices**: Model-theoretic claims over $\mathrm{ZFC}^-$ are stated universally
  over models $V \models \mathrm{ZFC}^-$ (`V ⊨ zfcMinusTheory`), and $\mathrm{ZFC}^-$-provable
  statements / relative consistency claims are formalized via both syntactic Hilbert provability
  over `zfcMinusTheory` and syntactic class-model interpretability (via the Scott quotient class
  $(\mathbf{V}_c^\sim, \leftarrow)$). In Corollary 7, "definable regular graph relation" is
  expressed using `FODefOn V` (and first-order formulas `semGraphRel hV φ`) so internal separation
  applies inside arbitrary models of $\mathrm{ZFC}^-$.

## Formalization Notes

None.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_21682.lean` | Root re-export module for the paper |
| `Papers/arxiv_2608_21682/Defs.lean` | Question 1, Fact 1 (1)–(3), Lemma 1, Lemma 2 |
| `Papers/arxiv_2608_21682/GraphsFamily.lean` | APGs $Q_n$, $G_\varnothing$, $J_1$, $J_2$ and uniform first-order definitions |
| `Papers/arxiv_2608_21682/SetProperty.lean` | Definition 4 (`HasSetProperty`), Theorem 2, Theorem 3, Corollary 2 |
| `Papers/arxiv_2608_21682/ScottQuotient.lean` | Definition 3 (`IsAbsGraphRel`), Scott quotient $(\mathbf{V}_c^\sim, \leftarrow)$, Theorem 1, Corollary 1, Theorem 4, Corollary 3 |
| `Papers/arxiv_2608_21682/ChainFamily.lean` | Relation family $\cong_{Q_n}^*$, Theorem 5, $\neg \text{Question 1}$, Corollary 4 |
| `Papers/arxiv_2608_21682/StarGraphs.lean` | \*-graphs (`IsStarGraph`) and non-\*-graph reformulation of condition `(i)` |
| `Papers/arxiv_2608_21682/MaximalConditions.lean` | Conditions `(i)`, `(i^+)`, `(i_Q^+)`, `(ii)`, and Corollary 5 |
| `Papers/arxiv_2608_21682/ExemptSimRel.lean` | Parameterized maximal regular graph relation `simExRel` |
| `Papers/arxiv_2608_21682/MaximalRelations.lean` | Question 2, $\sim_{\mathrm{M}}$ (Def 5, Thm 6), $\sim_{\mathrm{m}}$ (Def 6, Thm 7), $\sim_{\mathrm{m}_Q}$ (Def 7, Thm 8), Theorem 10 |
| `Papers/arxiv_2608_21682/MaximalFamilies.lean` | Absoluteness and Corollary 6(1)–(2); separation from bisimulations via $J_2$ (Theorem 9(1)–(2)) |
| `Papers/arxiv_2608_21682/MinimalExtensionality.lean` | Infinite paths, well-founded / quasi-WF APGs, Mostowski Collapse Lemma, Classes 1–3, $\sim_{\mathrm{M}}'$, set property, Theorem 11 `(III)→(II)` & `(I)→(III)` |
| `Papers/arxiv_2608_21682/Theorem11.lean` | Theorem 11 `(II)→(I)` and TFAE (`thm11_tfae`), Corollary 7 |

Foundational set-theoretic and anti-foundation infrastructure (`zfcMinusTheory`, `FODefOn`,
`UniformFODef`, `omegaSet`, APGs, `IsRegularGraphRel`, `IsBisimGraphRel`, `starIso`, class
interpretations, and externalization) resides in `PaperLib.SetTheory.AntiFoundation.*`.

## Result Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2608_21682`) |
| :--- | :--- |
| Question 1 (`101–103`, `404`) | `Question1`, `not_question1` |
| Def 1–2 (`126–149`) | `FirstOrder.Language.IsRegularGraphRel`, `FirstOrder.Language.IsBisimGraphRel` |
| Fact 1 (1)–(3) (`155–162`) | `isGraphSimExt_starIso_iff`, `fafa_iff_isAFASim_starIso`, `starIso_iff_transGen`, `isRegularGraphRel_starIso`, `starIso_le_of_isRegularGraphRel`, `isBisimGraphRel_starIso`, `starIso_le_of_isRegularBisim` |
| Lemma 1–2 (`171–189`) | `isGraphIso_of_isBisimGraphRel`, `approxRel_descSubgraph_of_isBisimGraphRel` |
| Def 3 (`191–194`) | `IsAbsGraphRel`, `isAbsClassSentence` |
| Theorem 1 (`198–221`) | `scottQuot_model_zfcMinusTheory_of_bisim`, `scottQuot_model_afaSim_of_bisim` |
| Corollary 1 (`223–225`) | `cor1_consistent_of_consistent`, `cor1_rel_consistent` |
| Def 4 (`231–233`) | `HasSetProperty`, `hasSetPropertySentence` |
| Theorem 2 (`235–240`) | `hasSetProperty_of_isAFASim` |
| Theorem 3 (`242–276`) | `hasSetProperty_iff_condII`, `hasSetProperty_iff_condIII`, `hasSetProperty_tfae` |
| Corollary 2 (`278–283`) | `hasSetProperty_of_isBisimGraphRel` |
| Theorem 4 (`285–293`) | `scottQuot_isRiegerClass`, `scottQuot_model_zfcMinusTheory`, `scottQuot_model_afaSim_of_hasSetProperty` |
| Corollary 3 (1)–(2) (`295–301`) | `cor3_inconsistent_of_not_hasSetProperty`, `cor3_consistent_of_consistent`, `cor3_rel_consistent` |
| Theorem 5 (`350–396`) | `starIsoQ`, `hasSetProperty_starIsoQ`, `not_isBisimGraphRel_starIsoQ`, `thm5_starIsoQ_of_le`, `thm5_starIsoQ`, `not_question1` |
| Corollary 4 (`398–400`) | `cor4_not_converse_cor2`, `cor4_not_converse_cor2_syntactic` |
| Question 2 (`410–412`) | `Question2`, `Question2Sem`, `hasSetProperty_starIso`, `isMin_starIso_hasSetProperty` |
| Def 5 (`427–429`) & Theorem 6 (`433–454`) | `simMaxRel`, `not_trans_simMaxRel` |
| Def 6 (`458–460`) & Theorem 7 (`464–491`) | `simSmallRel`, `isRegularGraphRel_simSmallRel`, `hasSetProperty_simSmallRel`, `simSmallRel_maximal` |
| Corollary 5 (`495–497`) | `relSetPropCond2On_of_relCondIPlusOn`, `condII_of_condIPlus` |
| Def 7 (`501–503`) & Theorem 8 (`507–512`) | `simSmallQRel`, `isRegularGraphRel_simSmallQRel`, `hasSetProperty_simSmallQRel`, `simSmallQRel_maximal` |
| Corollary 6 (1)–(2) (`514–520`) | `isAbsGraphRel_simSmallRel`, `cor6_1_rel_consistent`, `cor6_2_rel_consistent` |
| Theorem 9 (1)–(2) (`522–557`) | `thm9_1_simSmallRel`, `thm9_2_simSmallQRel` |
| Theorem 10 (`563–572`) | `not_question2`, `not_question2Sem` |
| Theorem 11 (`576–606`) | `isGraphIso_of_isGraphExt_of_isQuasiWFGraph`, `simMaxPrimeRel`, `hasSetProperty_simMaxPrimeRel`, `isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel`, `isGraphSimExt_simMaxPrimeRel_of_simMaxRel`, `isGraphSimExt_simMaxRel_of_isGraphExt_of_isQuasiWFGraph`, `thm11_tfae` |
| Corollary 7 (`608–610`) | `cor7_min_extensionality_simMaxRel`, `cor7_min_extensionality_simMaxPrimeRel`, `cor7_min_extensionality_simMaxPrimeRel_formula` |
