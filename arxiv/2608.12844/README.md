# Formalization of "The Hayman--Wu constant is $\pi^2$" (`arXiv:2608.12844`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paata Ivanisvili's paper *"The Hayman--Wu constant is $\pi^2$"* (`S-V3.tex`, August 2026).

## Source & Attribution

- **Title**: *The Hayman--Wu constant is $\pi^2$*
- **Author(s)**: Paata Ivanisvili
- **Copyright**: Copyright © 2026 Paata Ivanisvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12844v2 (`arXiv:2608.12844v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All claims in `S-V3.tex`—the contact-selector lemma (Lemma 2.1), its sharpness remark (Remark 2.2), the analytic Jordan reduction (Section 3), Øyma's lower-bound construction (Øyma 1993), the general upper bound (Theorem 1.1, eq. (1.1)), and the exact value $C_{\mathrm{HW}} = \pi^2$ (Theorem 1.1)—are completely formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Module Architecture

### Reusable Background Modules (`PaperLib/`)

- `PaperLib/Analysis/Complex/NevanlinnaBoundary.lean`: Herglotz/Nevanlinna boundary continuation and Stieltjes derivative representations on the upper half-plane.
- `PaperLib/Analysis/Complex/SymmetricJordanMap.lean`: symmetric Carathéodory conformal maps from $\mathbb{H}$ onto conjugation-symmetric Jordan domains.
- `PaperLib/Analysis/Complex/HerglotzConcentration.lean`: harmonic-measure / Herglotz concentration estimates on boundary arcs.
- `PaperLib/MeasureTheory/Geometric/CurveArcLength.lean`: 1-dimensional Hausdorff measure arc-length formulas for injective regular curves and circular arcs.

### Paper Modules (`Papers/arxiv_2608_12844/`, `namespace Papers.arxiv_2608_12844`)

1. `Selector.lean` — Contact selectors (`IsContactSelector`, `IsOpenInterval`), Lemma 2.1 (`contact_selector_estimate`), and Remark 2.2 (`selector_sharpness`).
2. `JordanSeparation.lean` — Local analytic flattening charts (`exists_halfPlane_chart_of_isJordanDomain`), finiteness of $\partial\Omega \cap \partial\Omega^*$ (`finite_frontier_inter_conj_of_ne`), finiteness of real-slice components (`finite_connectedComponents_inter_real`), and Jordan curve cutting.
3. `ComponentApproach.lean` & `ComponentSeparation.lean` — Conjugation-symmetric Jordan components $V_k$ (`component_isJordanDomain_and_real_slice`) and classical boundary separation (`frontier_inter_subset_real_and_subsingleton`).
4. `AnalyticBoundaryExtension.lean` — Schwarz reflection across open boundary intervals and $\partial\Omega$, plus `hausdorffMeasure_one_sphere_unit` ($\mathcal{H}^1(\mathbb{T}) = 2\pi$).
5. `AnalyticJordan.lean` — Symmetric maps $G_k$, contact-selector partition, the component selector estimate (`component_contact_selector_estimate`), boundary sum `≤ 2π` (`boundary_sum_hausdorffMeasure_le_two_pi`), and the analytic Jordan bound (`analyticJordan_haymanWu_upper_bound`).
6. `OymaStep.lean`, `OymaWave.lean`, `OymaCircleLift.lean`, `OymaRotStep.lean`, `OymaSubdivision.lean`, `OymaWaveLift.lean`, `OymaWaveInterval.lean`, `OymaWaveScale.lean`, `OymaWaveCut.lean`, `OymaWaveZipper.lean`, `OymaWaveSweep.lean`, `OymaWaveStep.lean`, `OymaLowerBound.lean` — Affine lines (`IsAffineLine`) and iterated conformal mushroom sweeps proving Øyma's sharp lower bound `oyma_lower_bound` and witness `oyma_lower_bound_witness_nine`.
7. `Main.lean` — `haymanWuLength`, `haymanWuConstant`, Euclidean-motion reduction and inner-disk exhaustion proving `haymanWu_upper_bound` (eq. (1.1)), `haymanWuConstant_eq_pi_sq` (Theorem 1.1), and `haymanWuConstant_toReal_eq_pi_sq`.

## Formalization Notes

None.
