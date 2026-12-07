# Proof Theory for Non-Contingency Logic (`arXiv:2609.38975`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Proof Theory for Non-Contingency Logic*, developing a uniform family of labelled sequent calculi $\mathrm{NCL}_{\mathbf{G}}$ parameterized by finite sets $\mathbf{G}$ of generalized path conditions (GPCs) and establishing soundness and completeness with respect to the corresponding classes of $\mathbf{G}$-frames under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Proof Theory for Non-Contingency Logic*
- **Author(s)**: Borja Sierra Miranda, Yunsong Wang, Lukas Zenger (listed in `SOURCE_LICENSE.txt` as `Yunsong Wang, Lukas Zenger`)
- **Copyright**: Copyright © 2026 Borja Sierra Miranda, Yunsong Wang, and Lukas Zenger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38975 (`arXiv:2609.38975v1`, submitted 2026-09-30); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers the complete compiled mathematical content of Sections 1–4 of `Conference_Final_Version.tex` (up to `\end{document}`, excluding `%`-commented draft blocks):
  - **Section 2**: Non-contingency logic syntax $\mathcal{L}_{\mathsf{NCL}}$, relational Kripke semantics, syntactic translations with classical modal logic and contingency logic, generalized path conditions and $\Sigma$-systems (in [`PaperLib/Logic/Modal/PathConditions.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/Modal/PathConditions.lean)), finite basis theorem, frame correspondences (reflexivity, transitivity, symmetry, right Euclideanness), non-expressibility of seriality, and non-normality of $\mathbf{NCL}_{\mathbf{G}}$ for every finite set $\mathbf{G}$ of GPCs.
  - **Section 3**: Relational atoms, controls, labelled formulas, labelled sequents and their semantics, the calculus $\mathrm{NCL}_{\mathbf{G}}$, induced frames $\mathcal{F}_\sigma$, grammar-theoretic closures $C_{\mathcal{S}(\mathbf{G})}(\mathcal{F}_\sigma)$ and their idempotence, saturated controls $\mathcal{S}(\mathbf{G})(\Omega)$, local soundness of $\mathsf{r}_{\mathbf{G}}$ and all logical rules, and global soundness of $\mathrm{NCL}_{\mathbf{G}}$.
  - **Section 4**: $\mathbf{G}$-saturated controls, formula saturation, saturated sequents, preserving rule instances, proof-search trees and fairness, existence of proof-search trees over countable variable and label sets, countermodel extraction from non-axiom fair branches, and completeness of $\mathrm{NCL}_{\mathbf{G}}$ for sequents and formulas (including specializations to all frames, reflexive, transitive, symmetric, $\mathbf{S4}$, and $\mathbf{S5}$ frames).
  - **Section 5**: Consists solely of informal prose announcing future work on cut elimination, Craig interpolation, and provability logic $\mathsf{GL}$, with no formal theorems or proofs in the compiled paper.

## Section-to-Module Mapping

| Source Section / Content | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2: $\mathcal{L}_{\mathsf{NCL}}$ syntax, Kripke models, modal/contingency bridges, validities, non-normality | [`NonContingency.lean`](Papers/arxiv_2609_38975/NonContingency.lean) | `NclFormula`, `KripkeFrame`, `KripkeModel`, `NclFormula.Forces`, `NclFormula.ValidOver`, `NclFormula.FalsifiableOver`, `NclFormula.falsifiableOver_s5_nonCont_imp_dist` |
| Sec. 2: $\Sigma$-systems, word relations $Q_\beta$, GPC finite basis, grammar closure $C_{\mathcal{S}}(R)$, correspondences, seriality | [`PathConditions.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/Modal/PathConditions.lean) | `SetRel.PathLetter`, `SetRel.PathWord`, `SetRel.PathGrammar`, `SetRel.wordRel`, `SetRel.GpcSatisfied`, `SetRel.IsGpcFrame`, `SetRel.gpcSatisfied_iff_wordRel_subset`, `SetRel.gpcClosure`, `SetRel.not_isSerial_iff_isGpcFrame` |
| Sec. 2–3: $\mathbf{G}$-frame classes, $\mathbf{NCL}_{\mathbf{G}}$, labelled sequents, calculus $\mathrm{NCL}_{\mathbf{G}}$, induced frame, closure, soundness | [`SequentCalculus.lean`](Papers/arxiv_2609_38975/SequentCalculus.lean) | `gpcFrameClass`, `nclLogic`, `nonNormality_nclLogic`, `Sequent`, `ProofTree`, `Provable`, `Sequent.inducedFrame`, `Sequent.closeFrame`, `Sequent.closeControl`, `localSoundness_gpcRule`, `localSoundness_nonContL`, `localSoundness_nonContR`, `soundness` |
| Sec. 4: Saturation notions, sequent preservation, preserving rule instances | [`RuleStep.lean`](Papers/arxiv_2609_38975/RuleStep.lean) | `ControlSaturated`, `LeftFormulaSaturated`, `RightFormulaSaturated`, `FormulaSaturated`, `IsInitial`, `IsSaturated`, `Sequent.Preserves`, `RuleStep` |
| Sec. 4: Proof-search trees, finite proof predicate, branch fairness, existence of proof-search trees | [`ProofSearch.lean`](Papers/arxiv_2609_38975/ProofSearch.lean) | `ProofSearchTree`, `ProofSearchTree.IsProof`, `ProofSearchTree.IsProof.provable`, `ProofSearchTree.isProof_iff_forall_isAxiomBranch`, `SearchBranch`, `SearchBranch.IsFair`, `ProofSearchTree.branch_isFair`, `exists_proofSearchTree` |
| Sec. 4: Countermodel construction, proof-search tree dichotomy, sequent & formula completeness, frame-class specializations, non-vacuity | [`Completeness.lean`](Papers/arxiv_2609_38975/Completeness.lean) | `proofSearchTree_isProof_or_nonAxiomBranch`, `proofSearchTree_isProof_or_falsifiable`, `proofSearchTree_provable_or_falsifiable`, `sequent_completeness`, `sequent_provable_iff_validOver`, `formula_completeness`, `formula_completeness_on`, `formula_provable_iff_validOver`, `completeness_univ`, `completeness_reflexive`, `completeness_transitive`, `completeness_symmetric`, `completeness_s4`, `completeness_s5` |

## Formalization Notes

- **Proof-search tree dichotomy (`Completeness.lean`, `ProofSearch.lean`)**: `ProofSearchTree.IsProof` directly formalizes when a proof-search tree `T : ProofSearchTree G σ` is itself a finite $\mathrm{NCL}_{\mathbf{G}}$-proof of `σ` (`T.inTree.Finite` and every leaf of `T` is initial). Proposition 1 (`proofSearchTree_isProof_or_falsifiable`) proves directly that every proof-search tree `T` for `σ` is either itself a finite proof (`T.IsProof`, via `T.nonAxiomBranch_of_not_isProof` and König's lemma) or yields a countermodel witnessing `σ.FalsifiableOver (gpcFrameClass G)`. The corollary `proofSearchTree_provable_or_falsifiable` is retained via `ProofSearchTree.IsProof.provable`.
- **Authorship metadata**: `Conference_Final_Version.tex` lists three authors (`Borja Sierra Miranda`, `Yunsong Wang`, `Lukas Zenger`), whereas `.source/SOURCE_LICENSE.txt` lists only `Yunsong Wang, Lukas Zenger`; both `formalization.yaml` and `## Source & Attribution` record all three manuscript authors.
