# Formalization of *A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner in ZFC* (`arXiv:2608.30246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner in ZFC*
- **Authors**: Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira Rodrigues
- **Source**: https://arxiv.org/abs/2608.30246v1 (`arXiv:2608.30246v1`, August 2026)
- **Copyright**: Copyright © 2026 Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira Rodrigues, retained under the source license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind as described in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_30246.lean` and `Papers/arxiv_2608_30246/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2608.30246v1`.
- **Non-Endorsement**: No endorsement of this formalization or its authors/maintainers by the original authors of the source paper is implied.

## Scope

This directory provides a complete, unconditional formalization of `arXiv:2608.30246v1` under standard Lean axioms. Every definition, lemma, claim, and theorem in the compiled preprint—including both directions of the Blumer–Ehrenfeucht–Haussler–Warmuth fundamental theorem of statistical learning cited in Section 2, the universal-separability criterion for well-behavedness, the cardinal inequalities and transfinite Borel null-tower construction in Section 3, Tonelli's theorem and outer-measure preservation under finite products, and the main counterexample on $[0, 1]$ (proved under standard Lean axioms without extra set-theoretic assumptions)—is formalized directly across all sections.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 2: Preliminaries** (VC dimension, Borel concept classes, proper consistent learners, true risk, PAC learnability) | `Papers/arxiv_2608_30246/Preliminaries.lean` | `Papers.arxiv_2608_30246.conceptTrace`, `Papers.arxiv_2608_30246.vcDim`, `Papers.arxiv_2608_30246.IsBorelConceptClass`, `Papers.arxiv_2608_30246.charFun`, `Papers.arxiv_2608_30246.labeledSample`, `Papers.arxiv_2608_30246.LearningRule`, `Papers.arxiv_2608_30246.IsConsistentLearner`, `Papers.arxiv_2608_30246.trueRisk`, `Papers.arxiv_2608_30246.badSampleEvent`, `Papers.arxiv_2608_30246.IsPACLearner`, `Papers.arxiv_2608_30246.IsPACLearnable`, `Papers.arxiv_2608_30246.IsConsistentlyPACLearnable`, `Papers.arxiv_2608_30246.IsNontrivialConceptClass`, `Papers.arxiv_2608_30246.IsWellBehavedConceptClass`, `Papers.arxiv_2608_30246.IsUniversallySeparable` |
| **Section 2: Fundamental Theorem of Statistical Learning** (Theorem 2.4 & BEHW Lemma A1.1) | `Papers/arxiv_2608_30246/FundamentalTheorem.lean` | `Papers.arxiv_2608_30246.isWellBehavedConceptClass_of_isUniversallySeparable`, `Papers.arxiv_2608_30246.not_isPACLearnable_of_vcDim_eq_top`, `Papers.arxiv_2608_30246.isConsistentlyPACLearnable_of_vcDim_lt_top`, `Papers.arxiv_2608_30246.fundamental_theorem_behw`, `Papers.arxiv_2608_30246.isConsistentlyPACLearnable_closedLeftHalfRays` |
| **Section 3: Null Ideal Tower & Product Outer Measure** ($\mathrm{add}(\mathcal{N})$, Lemma 3.1, Theorem 3.2, Lemma 3.3) | `Papers/arxiv_2608_30246/NullIdealTower.lean` | `Papers.arxiv_2608_30246.unitIntervalNullIdeal`, `Papers.arxiv_2608_30246.addNullIdeal`, `Papers.arxiv_2608_30246.aleph_one_le_addNullIdeal`, `Papers.arxiv_2608_30246.addNullIdeal_le_continuum`, `Papers.arxiv_2608_30246.adaptedNullTower`, `Papers.arxiv_2608_30246.adaptedNullMeasure`, `Papers.arxiv_2608_30246.exists_adapted_null_tower`, `Papers.arxiv_2608_30246.tonelli_unitInterval_pi`, `Papers.arxiv_2608_30246.outerMeasure_pi_const_eq_one` |
| **Sections 1, 3 & 4: ZFC Counterexample & Main Theorem** (Theorem 1.1, consistency claim, outer-probability-$1$ risk-$1$ bound, conclusion) | `Papers/arxiv_2608_30246/Counterexample.lean` | `Papers.arxiv_2608_30246.zfcUnionSet`, `Papers.arxiv_2608_30246.zfcConceptClass`, `Papers.arxiv_2608_30246.vcDim_zfcConceptClass`, `Papers.arxiv_2608_30246.zfcLearner`, `Papers.arxiv_2608_30246.isConsistentLearner_zfcLearner`, `Papers.arxiv_2608_30246.trueRisk_zfcLearner_univ`, `Papers.arxiv_2608_30246.outerMeasure_badSampleEvent_zfcLearner_univ`, `Papers.arxiv_2608_30246.not_isPACLearner_zfcLearner`, `Papers.arxiv_2608_30246.exists_borel_vcDim_one_consistent_not_pac`, `Papers.arxiv_2608_30246.exists_borel_vcDim_one_consistent_trueRisk_one_outerMeasure_one`, `Papers.arxiv_2608_30246.not_forall_borel_finite_vcDim_isConsistentlyPACLearnable` |
| **Umbrella Export** | `Papers/arxiv_2608_30246.lean` | Re-exports all four modules above |
