# Formalization of `arXiv:2606.24603`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Toeplitz Determinants and Admissible Correlation Intervals
**Author:** Thomas Erben
**Source:** `arXiv:2606.24603` (`2026-06-23`, compiled LaTeX source `SH_research_note.tex`)
**Lean Namespace:** `Papers.arxiv_2606_24603`
**Umbrella Module:** `Papers.arxiv_2606_24603`

## Formalization Notes

No mathematical errata or substantive deviations from the source text were required. Minor implicit indexing conventions (such as `1 ≤ n` in `corrDet_mul_corrDet_pred_eq`, `offDiagDet_update_eq`, `admissibleCorrSet_eq_Icc_of_posDef`, `corrIntervalWidth_eq_of_posDef`, and `1 ≤ m` in `corrIntervalWidth_two_mul`) are stated explicitly to match the mathematical indexing where `D_{n-1}` is defined.

## Source & Attribution

- **Title**: *Toeplitz Determinants and Admissible Correlation Intervals*
- **Author(s)**: Thomas Erben
- **Copyright**: Copyright © 2026 Thomas Erben (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24603 (`arXiv:2606.24603v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical arguments and identities in Sections 1–6 of `SH_research_note.tex` with no omitted sections, no conditional open conjectures, and no extra axioms beyond Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

Following Section 6 of the note, the determinant and minor calculus in `ToeplitzDeterminants.lean` is developed over an arbitrary commutative ring without assuming `r_0 = 1`, while the Schur complement interval characterization, degenerate-boundary collapse, piecewise width formula (Schneider–Hartlap Eq. (38)), and determinant product identities (`AdmissibleInterval.lean`, `DegenerateCollapse.lean`, `ProductFormulas.lean`) hold for any sequence generating positive semidefinite real symmetric Toeplitz matrices; the normalized base condition `r_0 = 1` is required only where SH Equations (24) and (25) normalize `D_1 = 1` and `F_1 = 1 - r_1^2 = D_2`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2 | Toeplitz correlation matrix `A_N`, determinants `D_N`, off-diagonal minor `E_n`, Desnanot–Jacobi `D_{n+1} D_{n-1} = D_n^2 - E_n^2`, `E_n = a + b r_n`, `b = ± D_{n-1}` | [`ToeplitzDeterminants.lean`](Papers/arxiv_2606_24603/ToeplitzDeterminants.lean) | `corrMatrix`, `corrDet`, `offDiagCornerMinor`, `offDiagDet`, `corrDet_mul_corrDet_pred_eq`, `offDiagDet_update_eq`, `offDiagDet_eq_add_mul`, `abs_coeff_offDiagDet` |
| Section 3 | Schur complement admissibility criterion, endpoint equation `E_n^2 = D_n^2`, interval `[r_{n,l}, r_{n,u}]`, non-degenerate SH Eq. (38) `Δ_n = 2 D_n / D_{n-1}`, and `F_n = D_{n+1} / D_{n-1}` | [`AdmissibleInterval.lean`](Papers/arxiv_2606_24603/AdmissibleInterval.lean) | `admissibleCorrSet`, `lowerCorrBound`, `upperCorrBound`, `corrIntervalWidth`, `corrMarginProd`, `mem_admissibleCorrSet_iff_det_nonneg_of_posDef`, `admissibleCorrSet_eq_Icc_of_posDef`, `offDiagDet_sq_eq_iff_mem_endpoints_of_posDef`, `corrIntervalWidth_eq_of_posDef`, `corrMarginProd_eq_of_posDef` |
| Sections 4 & 6 | Null vector `A_m v = 0` with `v_0 ≠ 0` at first singular index, recurrence `∑ v_j r_{m+s-j} = 0`, singleton collapse `Δ_n = 0`, and full piecewise SH Eq. (38) for general PSD Toeplitz matrices | [`DegenerateCollapse.lean`](Papers/arxiv_2606_24603/DegenerateCollapse.lean) | `head_ne_zero_of_mulVec_eq_zero`, `exists_kernel_vec_head_ne_zero`, `kernel_recurrence_of_posSemidef`, `admissibleCorrSet_eq_singleton_of_not_posDef`, `corrIntervalWidth_eq_zero_of_det_pred_eq_zero`, `corrIntervalWidth_eq_piecewise`, `corrDet_succ_eq_mul_corrMarginProd` |
| Sections 5–6 | Base values `D_1 = 1`, `r_{1,l} = -1`, `r_{1,u} = 1`, `D_2 = F_1`; alternating product identities for `D_{2m+1}` and `D_{2m}`; SH Eqs. (24)–(25) (non-degenerate and piecewise); AR(1) and harmonic Toeplitz witnesses | [`ProductFormulas.lean`](Papers/arxiv_2606_24603/ProductFormulas.lean) | `corrDet_one_eq_one`, `lowerCorrBound_one`, `upperCorrBound_one`, `corrDet_two_eq_corrMarginProd_one`, `corrDet_two_mul_add_one_eq_mul_prod`, `corrDet_two_mul_add_one_eq_prod`, `corrDet_two_mul_eq_prod`, `corrIntervalWidth_two_mul_add_one`, `corrIntervalWidth_two_mul_add_one_eq_piecewise`, `corrIntervalWidth_two_mul`, `corrIntervalWidth_two_mul_eq_piecewise`, `corrMatrix_ar1_posDef`, `ar1_half_order_three_witness`, `corrMatrix_cos_posSemidef`, `harmonic_collapse_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2606_24603'
```
