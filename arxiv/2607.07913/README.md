# A Majorization Relation for a Sum of Two Tensor Products of Positive Semidefinite Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohammad A. Alhejji** and **Cole Kelson-Packer**, *A majorization relation for a sum of two tensor products of positive semidefinite operators* (`arXiv:2607.07913`, math.RA, 2026).

All compiled definitions, lemmas, propositions, theorems, and the Section 4 counterexample are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`.

## Formalization Notes

Source: Mohammad A. Alhejji and Cole Kelson-Packer, *A majorization relation for a sum of two tensor products of positive semidefinite operators* (`arXiv:2607.07913`, math.RA, 2026).

## Source & Attribution

- **Title**: *A majorization relation for a sum of two tensor products of positive semidefinite operators*
- **Author(s)**: Mohammad A. Alhejji, Cole Kelson-Packer
- **Copyright**: Copyright © 2026 Mohammad A. Alhejji, Cole Kelson-Packer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07913 (`arXiv:2607.07913v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2607_07913.TensorHilbert` | §§1–2 | `TensorSpace`, `finrank_tensorSpace`, `prodOrthonormalBasis`, `stdProdBasis`, `isPositive_piTensorProductMap`, `topEigSum`, `sortedOp`, `tensorEigVec`, `majorizedBy_eigenvalues_iff_topEigSum_le` |
| `Papers.arxiv_2607_07913.LinearProgramReduction` | §2 | `lpObjective`, `IsLPFeasible`, `lpOptVal`, `topEigSum_add_le_lpOptVal`, `lpOptVal_eq_topEigSum_add_of_common_basis`, `downwardEigenOrder`, `topDownwardSet`, `reduction_main_of_proj_majorization` |
| `Papers.arxiv_2607_07913.FlagPosetIntersection` | §3 | `steinberg_completeFlags`, `steinberg_completeFlags_fin`, `steinberg_of_bases`, `card_lower_inter_perm_upper_ge`, `finrank_span_lower_inf_span_upper_ge`, `finrank_span_lower_inf_span_upper_ge_fin` |
| `Papers.arxiv_2607_07913.ProjectorMajorization` | §§1, 3 | `twoOneZeroProfile`, `two_proj_majorizedBy_of_orth_subspaces`, `theorem_majorization_for_proj_sum`, `theorem_main_tensor_psd_majorization`, `theorem_main_tensor_psd_majorization_complex`, `theorem_main_tensor_psd_majorization_sortedOp`, `nonvacuity_main_theorem_qubit_pair` |
| `Papers.arxiv_2607_07913.Counterexample` | §4 | `psi12`–`psi32`, `counterOp`, `counterRHSVec`, `prefixSum_three_counterRHSVec`, `counterexample_topEigSum_gap`, `not_majorizedBy_counterexample` |
| `Papers.arxiv_2607_07913` | Umbrella | Re-exports all five modules |

## Statement Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2607_07913.*`) |
| --- | --- | --- |
| Theorem 1.1 (Separable Ky Fan majorization) | `main.tex:74-81` | `theorem_main_tensor_psd_majorization`, `theorem_main_tensor_psd_majorization_complex` |
| Theorem 1.2 (Majorization for projector sums) | `main.tex:99-105`, `335-339` | `theorem_majorization_for_proj_sum` |
| Section 2 LP reduction & eq. (2.1) | `main.tex:116-190` | `topEigSum_add_le_lpOptVal`, `lpOptVal_eq_topEigSum_add_of_common_basis`, `reduction_main_of_proj_majorization` |
| Lemma 3.1 (Steinberg simultaneous flag basis) | `main.tex:202-205` | `steinberg_completeFlags`, `steinberg_completeFlags_fin` |
| Proposition 3.2 (Ideal–permuted-filter intersection) | `main.tex:214-249` | `card_lower_inter_perm_upper_ge` |
| Proposition 3.3 (Subspace intersection dimension bound) | `main.tex:254-304` | `finrank_span_lower_inf_span_upper_ge`, `finrank_span_lower_inf_span_upper_ge_fin` |
| Lemma 3.4 (Two-projector majorization with orthogonal subspaces) | `main.tex:311-330` | `two_proj_majorizedBy_of_orth_subspaces` |
| Example 4.1 (Three-summand, three-qubit counterexample) | `main.tex:355-372` | `counterexample_topEigSum_gap`, `not_majorizedBy_counterexample` |

## Scope

- Every theorem, proposition, lemma, and example in `main.tex` (including the cited LP upper bound and simultaneous-diagonalization equality from Alhejji (2025), and Steinberg's flag lemma) is proved completely under standard Lean axioms.
- Theorem 1.1, Theorem 1.2, and the Section 2 LP reduction are proved over an arbitrary `[RCLike 𝕜]` (covering both $\mathbb{R}$ and $\mathbb{C}$), with explicit $\mathbb{C}$ specializations matching the paper's statements; Lemma 3.1 and Proposition 3.3 are proved over an arbitrary field $\mathbb{F}$.
- See `## Formalization Notes` for source-discrepancy status (none found).
