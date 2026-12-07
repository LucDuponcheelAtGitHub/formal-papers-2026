# No Cardinality Bound for Squashed Entanglement (`arXiv:2609.14031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rabsan Galib Ahmed and Graeme Smith, *"No cardinality bound for squashed entanglement"*, `arXiv:2609.14031v1` (2026), <https://arxiv.org/abs/2609.14031>.

## Source & Attribution

This directory contains an AI-generated Lean 4 formalization (adapted work) of the following source paper:

- **Title**: *No cardinality bound for squashed entanglement*
- **Author(s)**: Rabsan Galib Ahmed, Graeme Smith
- **Copyright**: Copyright © 2026 Rabsan Galib Ahmed, Graeme Smith (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2609.14031> (`arXiv:2609.14031v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided "as-is" without representations or warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: Mathematical definitions, lemmas, theorems, and proofs from the LaTeX source (`main.tex`) were translated, structured, and machine-checked in Lean 4 inside `Papers/arxiv_2609_14031/` and `Papers/arxiv_2609_14031.lean`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Foundations

Every definition, intermediate lemma, case analysis, theorem, and corollary in `arXiv:2609.14031v1` is formalized inside `namespace Papers.arxiv_2609_14031` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero conditional hypotheses.

- **Canonical carriers**: Quantum states, partial traces, von Neumann entropy (natural and base-2), binary Shannon entropy, and strong subadditivity reuse shared upstream carriers (`Matrix.IsDensityMatrix`, `Matrix.partialTraceRight`, `Matrix.partialTraceLeft`, `Matrix.vonNeumannEntropy`, `Matrix.vonNeumannEntropyTwo`, `Real.binEntropy`, `Matrix.IsDensityMatrix.strongSubadditivity` from `PaperLib/InformationTheory/QuantumEntropy/{Bipartite,StrongSubadditivity}.lean`).
- **Finite-dimensional optimization convention**: Following `main.tex` eq. (2) and line 53 ($E_{\mathrm{sq}}(\rho_{AB}) = \inf_{D \ge 1} E_D(\rho_{AB})$), `Papers.arxiv_2609_14031.squashedEntanglement` is defined as the infimum of $\frac{1}{2} I(A : B \mid E)_\omega$ over all finite-dimensional conditioning systems `Fin d` ($d \ge 1$), proven equal (`squashedEntanglement_eq_sInf_fintype`, alongside `dimBoundedSquashedEntanglement_eq_sInf_fintype`) to the infimum over all finite conditioning types `E : Type u`, and non-attainability is established both for `Fin D` ($D \ge 1$) and for any finite conditioning type `(E : Type*) [Fintype E] [DecidableEq E]`.
- **General quantum-entropy prerequisites**: Paper-independent continuity and kernel-perturbation bounds cited in the proof are proved from scratch under standard Lean axioms in `PaperLib/InformationTheory/QuantumEntropy/`:
  - `PaperLib/InformationTheory/QuantumEntropy/Continuity.lean`: Lidskii–Wielandt $\ell^1$ eigenvalue perturbation inequality and the Audenaert–Fannes continuity bound (`Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_audenaertFannes`, `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_of_traceDist_le`).
  - `PaperLib/InformationTheory/QuantumEntropy/EntropicSingularity.lean`: kernel orthogonal projector (`Matrix.kernelProjector`), differentiable full-rank convex-mixture entropy bounds, and two-sided $t \log(1/t)$ entropic singularity bounds (`Matrix.IsDensityMatrix.entropic_singularity_lower_bound`, `Matrix.IsDensityMatrix.entropic_singularity_upper_bound`).

## Section-to-Module Mapping

| Paper reference (`arXiv:2609.14031v1`) | Lean module | Main declarations (`namespace Papers.arxiv_2609_14031`) |
| :--- | :--- | :--- |
| Section 1, eq. (1), line 83; Section 2, eqs. (14)–(17), (26)–(27) | `Papers/arxiv_2609_14031/EntropyAndCMI.lean` | `binEntropy2`, `one_sub_binEntropy2_add_div_two_pos`, `reducedE`, `reducedAE`, `reducedBE`, `condMutualInfo`, `continuousOn_condMutualInfo`, `directSumExtension`, `condMutualInfo_directSumExtension` |
| Section 1, eq. (2), lines 51–54; Section 2, line 226 | `Papers/arxiv_2609_14031/SquashedEntanglement.lean` | `padFin`, `isCompact_setOf_isDensityMatrix`, `dimBoundedSquashedEntanglement`, `squashedEntanglement`, `exists_extension_eq_dimBoundedSquashedEntanglement`, `squashedEntanglement_eq_iInf_dimBoundedSquashedEntanglement`, `squashedEntanglement_eq_sInf_fintype`, `dimBoundedSquashedEntanglement_eq_sInf_fintype` |
| Section 1, Lemma 1 (`\label{lem: tr-ineq}`, lines 56–79) | `Papers/arxiv_2609_14031/TraceInequality.lean` | `re_trace_mul_nonneg_of_posSemidef`, `re_trace_mul_le_sqrt_mul_of_posSemidef`, `two_mul_norm_trace_mul_conjTranspose_le_re_trace_add`, `two_mul_norm_trace_mul_conjTranspose_le` |
| Section 2, eq. (8), lines 85–89, 119, 162–175, 202, 216 | `Papers/arxiv_2609_14031/DephasedBell.lean` | `dephasedBell`, `isDensityMatrix_dephasedBell`, `bellSubIsometry`, `dephasedBellSub`, `posDef_dephasedBellSub`, `vonNeumannEntropyTwo_dephasedBell`, `dephasedBell_eq_smul_add_smul_zero`, `classicalBellExt`, `condMutualInfo_classicalBellExt` |
| Section 2, Proof of Theorem 1: purification, SSA positivity & symmetrization (lines 94–157) | `Papers/arxiv_2609_14031/PurificationSymmetrization.lean` | `condMutualInfo_nonneg`, `exists_purification_operators`, `two_mul_one_sub_binEntropy2_le_condMutualInfo`, `condMutualInfo_pos_of_partialTraceRight_dephasedBell`, `purifiedState`, `condMutualInfo_purifiedState`, `symmOp`, `condMutualInfo_purifiedState_symmOp`, `exists_symmetrized_operators` |
| Section 2, Proof of Theorem 1: Case 1 ($c' > c$) & Case 2 ($c' = c, \ker P_0 \ne \ker P_1$) (lines 162–198) | `Papers/arxiv_2609_14031/CoherencePerturbation.lean` | `case_one_extension_eq`, `case_one_extension_lt`, `case_two_extension_lt` |
| Section 2, Theorem 1 & Case 3 ($c' = c, \ker P_0 = \ker P_1$) & Corollaries (lines 37, 53, 90–92, 202–229, 233) | `Papers/arxiv_2609_14031/MainTheorem.lean` | `case_three_extension_lt`, `dimBoundedSquashedEntanglement_three_mul_add_two_lt`, `exists_gt_dimBoundedSquashedEntanglement_lt`, `squashedEntanglement_lt_dimBoundedSquashedEntanglement`, `not_exists_extension_eq_squashedEntanglement`, `not_exists_fintype_extension_eq_squashedEntanglement`, `exists_dephasedBell_half_witness` |
