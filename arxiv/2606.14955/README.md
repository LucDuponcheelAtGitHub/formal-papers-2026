# Dynamics of Coral–Macroalgae Interactions under Crowding (`arXiv:2606.14955`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dynamics of Coral–Macroalgae Interactions under Crowding*
- **Author(s)**: Julie C. Blackwood, Katerina Nik, Simon Nik
- **Copyright**: Copyright © 2026 Julie C. Blackwood, Katerina Nik, Simon Nik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14955 (`arXiv:2606.14955v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, remarks,
analytic special cases (Section 6.1), and Appendix A normal-form proofs of Blackwood, Nik, and Nik
(`arXiv:2606.14955v1`) in Lean 4 inside `namespace Papers.arxiv_2606_14955`.

All declarations depend only on the **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). Section 6.2 (*Numerical illustrations*) consists of numerical phase-plane and
bifurcation plots (Figures 2–6) illustrating the analytical results formalized across Sections
2–6.1; the explicit three-interior-equilibria and tristability parameter regime reported in
Section 6.1 (`(a, b, γ, g, n, m₀, d, δ) = (0.035, 1, 0.82, 0.0212, 0.03, 0.03, 0.075, 1.8)`) is
verified analytically in `Examples.lean`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_14955/Defs.lean` | Model parameters, `(GA)` (`GeneralAssumptions`), 3-species and reduced planar ODEs, open simplex `Ω`, nullclines `M(x)` and `K(y)`, boundary equilibria `O, B, C`, thresholds `g₀, g₁, g⋆`, `L(y)`, `g̃(y)`, Jacobian `J(x, y)`, and concrete witness `exampleParamsThreeInterior` |
| `Papers/arxiv_2606_14955/Invariance.lean` | Positive invariance of `Ω` and Bendixson–Dulac exclusion of periodic orbits (`lem_dulac`) |
| `Papers/arxiv_2606_14955/Boundary.lean` | Nullcline properties, exact classification of boundary equilibria, local stability of `O, B, C`, threshold ordering `0 < g₀ < g₁ < γ - n`, and boundary bistability |
| `Papers/arxiv_2606_14955/Interior.lean` | Interior equilibrium reduction to `L(y) = 0`, concavity criteria `lem_concavity`, Jacobian trace/determinant chain rule, and strict-concavity regime classification `thm_classification` |
| `Papers/arxiv_2606_14955/NonConcave.lean` | Non-concave crowding `1 < δ < 2`: third-derivative sign geometry `lem_shape_nonconcave`, interior-equilibrium count and high-grazing classification, sharp parity theorem `prop_nonconcave_simple_parity`, cubic-inflection counterexample `prop_nonconcave_parity_counterexample_inflection`, and bundled `prop_nonconcave` |
| `Papers/arxiv_2606_14955/Sotomayor.lean` | Planar simple zero-eigenpair, Sotomayor transcritical and saddle-node predicates, and order-`n` `Cⁿ` regularity of `planarField` |
| `Papers/arxiv_2606_14955/Bifurcation.lean` | Transcritical bifurcations at `B` (`thm_transcritB`) and `C` (`thm_transcritC`), smoothness/crowding-independence remark at `B`, and endpoint coincidence remark at `C` |
| `Papers/arxiv_2606_14955/SaddleNode.lean` | Interior saddle-node bifurcation at `g = g⋆` (`thm_saddlenode`, `isSotomayorSaddleNode_eqE3`, `thm_saddlenode_quadratic`) and quartic-tangency counterexample `saddlenode_quartic_tangency_counterexample` |
| `Papers/arxiv_2606_14955/NormalFormsBoundary.lean` | Implicit center-manifold graph construction and Appendix A(i)–A(ii) center-manifold reductions (`appendixA_eqB`, `appendixA_eqC`) |
| `Papers/arxiv_2606_14955/NormalFormsInterior.lean` | Perko saddle-node predicate (`IsPerkoSaddleNodeAtZero`), Appendix A(iii) normal form and center-curve factorization (`appendixA_eqE3`, `appendixA_eqE3_general`), quartic-tangency counterexample `appendixA_eqE3_quartic_tangency_counterexample`, and Proposition 5.6 (`prop_sn`) |
| `Papers/arxiv_2606_14955/Examples.lean` | Section 6.1 linear (`δ = 1`), quadratic (`δ = 2`), and intermediate (`1 < δ < 2`) crowding specializations, exact three-equilibria classification, and tristability witness |

## Paper-to-Lean Correspondence

| Paper item | Lean declaration(s) in `Papers.arxiv_2606_14955` |
|:--- |:--- |
| Section 2, Eqs. (2.2), (2.3), (GA), (2.5), (2.6) | `ModelParams`, `GeneralAssumptions`, `coralMortality`, `cmtField`, `planarField`, `cmtField_eq_planarField_of_cover`, `bioRegion`, `closedBioRegion` |
| Lemma 2.1 | `lem_dulac`, `isPositivelyInvariant_bioRegion`, `no_periodic_orbit_in_bioRegion` |
| Section 3.1, Eqs. (3.1)–(3.7) | `macroNullcline`, `coralNullcline`, `yA`, `xB`, `yC`, `xD`, `strictAnti_macroNullcline`, `strictAntiOn_coralNullcline` |
| Lemma 3.1 | `boundary_equilibria_iff`, `boundary_equilibria_frontier_iff`, `eqO_ne_eqB`, `eqO_ne_eqC`, `eqB_ne_eqC` |
| Lemma 3.2 | `isUnstableNode_eqO`, `not_isLyapunovStable_eqO` |
| Theorem 3.3 & Remark 3.4 | `thm_stabB`, `thm_stabB_self`, `g1_mem_Ioo` |
| Theorem 3.5 & Remark 3.6 | `thm_stabC`, `thm_stabC_self`, `g0_pos` |
| Lemma 3.7 | `thresholds_ordering`, `g0_lt_g1` |
| Remark 3.8 | `deriv_eigenvalue_eqB_pos`, `deriv_eigenvalue_eqC_neg`, `bistable_boundary_of_between_thresholds`, `gt_g0_iff_yC_gt_yA`, `lt_g1_iff_xD_lt_xB` |
| Lemma 4.1 | `mem_bioRegion_coralNullcline`, `isInteriorEquilibrium_iff_reducedL` |
| Lemma 4.2 | `lem_concavity`, `reducedLSecondDeriv_neg_of_le_one`, `reducedLSecondDeriv_neg_of_ge_two`, `strictConcaveOn_reducedL_of_secondDeriv_neg` |
| Section 4.2 (Stability of an interior equilibrium) | `planarJacobian_trace_interior_neg`, `planarJacobian_det_interior`, `planarJacobian_disc_interior_pos`, `interior_stableNode_of_reducedLDeriv_pos`, `interior_saddle_of_reducedLDeriv_neg`, `interior_nonhyperbolic_of_reducedLDeriv_eq_zero` |
| Theorem 4.3 | `thm_classification`, `thm_classification_of_secondDeriv_neg` |
| Lemma 4.4 | `lem_shape_nonconcave`, `thirdDerivs_neg_of_Ioo_one_two` |
| Proposition 4.5 & Remark 4.6 | `prop_nonconcave`, `prop_nonconcave_atMostThree`, `prop_nonconcave_highGrazing`, `prop_nonconcave_simple_parity`, `prop_nonconcave_parity`, `prop_nonconcave_parity_counterexample_inflection`, `rem_nonconcave_monotone_tildeG` |
| Theorem 5.1 & Remark 5.2 | `thm_transcritB`, `isSotomayorTranscritical_eqB`, `rem_transcritB_smooth_and_d_indep` |
| Theorem 5.3 & Remark 5.4 | `thm_transcritC`, `isSotomayorTranscritical_eqC`, `rem_transcritC_coincidence` |
| Theorem 5.5 | `thm_saddlenode`, `existsUnique_y3_at_gStar`, `isSotomayorSaddleNode_eqE3`, `thm_saddlenode_quadratic`, `saddlenode_quartic_tangency_counterexample` |
| Proposition 5.6 & Appendix A | `prop_sn`, `appendixA_eqB`, `appendixA_eqC`, `appendixA_eqE3`, `appendixA_eqE3_general`, `appendixA_eqE3_quartic_tangency_counterexample` |
| Section 6.1 (Special cases of the crowding exponent) | `coralNullcline_delta_one`, `yC_delta_one`, `g0_delta_one`, `strictConcaveOn_reducedL_delta_one`, `gStar_delta_one_of_gt_g1`, `coralNullcline_delta_two`, `yC_delta_two`, `strictConcaveOn_reducedL_delta_two`, `gStar_delta_two_of_gt_g1`, `exists_three_interior_equilibria_witness`, `tristable_witness` |

## Formalization Notes

- **Cubic-inflection degeneracy in Proposition 4.5(c) (`june.tex:710-732`)**:
  - In Proposition 4.5(c) (`june.tex:710-732`), when `1 < δ < 2` and `g₀ < g < g₁`, the condition `L''' < 0` on `(0, y_C)` permits a codimension-1 degenerate cubic inflection root (`L(y₀) = L'(y₀) = L''(y₀) = 0`) at which `L` changes sign across a non-simple root, leaving `0` (an even number of) simple interior equilibria rather than an odd number. A concrete `(GA)` counterexample at `δ = 3/2`, `y₀ = 1/9` is proved in `prop_nonconcave_parity_counterexample_inflection`. To exclude only this codimension-1 degeneracy, `prop_nonconcave_simple_parity` and `prop_nonconcave` establish even/odd/even parity for simple roots `{y ∈ (0, y_C) | L(y) = 0 ∧ L'(y) ≠ 0}` assuming no cubic inflection root (`¬ ∃ y ∈ (0, y_C), L(y) = L'(y) = L''(y) = 0`), while `prop_nonconcave_parity` records the corollary when all interior roots of `L` are simple (`hsimple`).
  - In Proposition 4.5(b) (`prop_nonconcave_highGrazing`, `june.tex:711`), no extra simplicity hypotheses are needed: for `1 < δ < 2` and `g > g₁`, `L(0) < 0` and strict concavity of `L'` on `(0, y_C)` automatically imply `L'(y₁) > 0 > L'(y₂)` for any two roots `0 < y₁ < y₂ < y_C`.
- **Quartic-tangency dichotomy in Theorem 5.5 (`june.tex:858-881`), Proposition 5.6(iii) (`june.tex:886-897`), and Appendix A(iii) (`june.tex:1215-1321`)**:
  - The proofs of Theorem 5.5 (`june.tex:880`), Proposition 5.6(iii) (`june.tex:896`), and Appendix A(iii) (`june.tex:1321`) deduce `L''(y₃⋆) < 0` at the interior maximum `y₃⋆` from the strict concavity of `L` on `(0, y_C]`. Because strict concavity of a smooth function allows `L''(y₃⋆) = 0` at an isolated quartic tangency (`y₃⋆ = (δ - 2)/(δ + 1)` for `δ > 2`), `L''(y₃⋆) < 0`, Sotomayor's quadratic fold condition, and `m = 2` do not follow from `StrictConcaveOn` and `g⋆ > g₁` alone, as proved by the concrete rational `(GA)` counterexample at `δ = 3`, `y₃⋆ = 1/4` in `saddlenode_quartic_tangency_counterexample` and `appendixA_eqE3_quartic_tangency_counterexample`. The formalization preserves the exact statements of Theorem 5.5 and Proposition 5.6(iii) under `StrictConcaveOn` alone by establishing a fourth-derivative dichotomy (`L''(y₃⋆) = 0 ⇒ L⁽⁴⁾(y₃⋆) < 0`), yielding the fold bifurcation in `thm_saddlenode` and the Perko saddle-node normal form of order `m ∈ {2, 4}` (`IsPerkoSaddleNodeAtZero`) in `prop_sn` and `appendixA_eqE3_general`. The quadratic (`m = 2`) Sotomayor and Perko normal-form results under `L''(y₃⋆) < 0` are also provided in `isSotomayorSaddleNode_eqE3`, `thm_saddlenode_quadratic`, and `appendixA_eqE3`.
