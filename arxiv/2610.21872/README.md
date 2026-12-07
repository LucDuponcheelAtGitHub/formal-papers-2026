# On Minimum Divergence for Distribution Reconstruction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Minimum Divergence for Distribution Reconstruction* (`arXiv:2610.21872`) by Justin Bec, Thomas Le Corre, and Aurélien Garivier.

## Overview & Scope

All theoretical definitions, lemmas, propositions, steps, remarks, and theorems in Sections 2, 4, 5, and Appendix A of `preprint.tex` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_21872`.

The numerical plots and quadrature experiments in Section 5 (Figures 4–6) are computational illustrations outside the formal theorem scope; the analytical specialization to $\alpha$-divergences (`alphaDivGen`, `isEntropyAdapted_alphaDivGen_iff`) and standard $f$-divergences (`revKLGen`, `hellingerGen`, `chiSqGen`, `quarticGen`) is formalized in full.

## Module Map

| Module | Paper correspondence | Main declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2610_21872/FDivergenceGenerator.lean`](Papers/arxiv_2610_21872/FDivergenceGenerator.lean) | Definitions 5–6, Remark 7, Lemma 11, Remark 16, Section 4 (1D Sard), Section 5 | `IsFDivergenceGenerator`, `IsC2FDivergenceGenerator`, `FDivEquivalent`, `IsKLEquivalent`, `fDerivRange`, `invFDeriv`, `fCriticalSet`, `volume_image_fCriticalSet_eq_zero`, `fLegendreDualAux`, `isKLEquivalent_iff_deriv_fLegendreDualAux_const`, `revKLGen`, `hellingerGen`, `chiSqGen`, `quarticGen`, `alphaDivGen` |
| [`Papers/arxiv_2610_21872/PointSelection.lean`](Papers/arxiv_2610_21872/PointSelection.lean) | Section 2, Remarks 12–13, Lemma 17 | `IsFreeMomentFamily`, `nonconstMoments`, `translateMomentFamily`, `momentSpan`, `finiteMomentSpan`, `finSupportUnion`, `restrictedMomentSpan`, `restrictedMomentDim`, `exists_eval_equiv_compl_union`, `two_le_restrictedMomentDim_of_atMostTwo`, `isFreeMomentFamily_monomials`, `isFreeMomentFamily_affine` |
| [`Papers/arxiv_2610_21872/Defs.lean`](Papers/arxiv_2610_21872/Defs.lean) | Section 2, Definition 8 | `IsFullSupportFintype`, `expFamilyDensity`, `IsInExpFamily`, `IsMomentEquivalent`, `fExpFamilyDensity`, `IsInFExpFamily`, `IsEntropyAdapted` |
| [`Papers/arxiv_2610_21872/ExponentialFamily.lean`](Papers/arxiv_2610_21872/ExponentialFamily.lean) | Lemma 3, Equations (2)–(3), Remarks 7 and 12–13, Appendix A | `klDiv_pythagorean`, `klDiv_le_of_isInExpFamily`, `eq_of_isInFExpFamily_of_momentEq`, `isEntropyAdapted_klGen`, `isEntropyAdapted_of_isKLEquivalent`, `isEntropyAdapted_translateMomentFamily`, `finiteBregmanDiv_pythagorean`, `finiteBregmanDiv_le_of_dualAffine`, `klDiv_sq_le_of_isInExpFamily`, `not_hessian_independent_klDiv_sq` |
| [`Papers/arxiv_2610_21872/AnchorExistence.lean`](Papers/arxiv_2610_21872/AnchorExistence.lean) | Section 4, Lemma 14, Remark 15, Steps 1–2 (Equation (4)), Remark 16 | `AnchoredConfig`, `AnchoredConfig.center`, `AnchoredConfig.trivial`, `exists_nondegenerate_anchor`, `anchored_lagrange_identity`, `anchored_affine_relation`, `klGen_zeta_mem_finiteMomentSpan` |
| [`Papers/arxiv_2610_21872/FiberReduction.lean`](Papers/arxiv_2610_21872/FiberReduction.lean) | Section 4 (Proof of Theorem 10, 3-fiber reduction) | `deriv_fLegendreDualAux_eq_of_fiber_three`, `exists_pos_solution_perturbed_linear_system` |
| [`Papers/arxiv_2610_21872/AtMostTwoConfig.lean`](Papers/arxiv_2610_21872/AtMostTwoConfig.lean) | Section 4 (Proof of Theorem 10, at-most-2-fiber configuration) | `deriv_fLegendreDualAux_eq_of_atMostTwo` |
| [`Papers/arxiv_2610_21872/MainTheorem.lean`](Papers/arxiv_2610_21872/MainTheorem.lean) | Theorem 10, Figure 3, Section 4, Section 5 | `isEntropyAdapted_iff_isKLEquivalent`, `not_isEntropyAdapted_revKLGen`, `not_isEntropyAdapted_hellingerGen`, `not_isEntropyAdapted_chiSqGen`, `not_isEntropyAdapted_quarticGen`, `isEntropyAdapted_alphaDivGen_iff`, `not_isEntropyAdapted_revKLGen_affine`, `not_isEntropyAdapted_hellingerGen_affine`, `not_isEntropyAdapted_chiSqGen_affine` |
| [`Papers/arxiv_2610_21872.lean`](Papers/arxiv_2610_21872/) | Umbrella export | Imports all modules above |

## Source & Attribution

- **Title**: *On Minimum Divergence for Distribution Reconstruction*
- **Author(s)**: Justin Bec, Thomas Le Corre, Aurélien Garivier
- **Copyright**: Copyright © 2026 Justin Bec, Thomas Le Corre, Aurélien Garivier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21872 (`arXiv:2610.21872v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
