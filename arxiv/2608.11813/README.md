# Confinement Transitions in Half-Space Constrained Riesz Gases (`arXiv:2608.11813v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Confinement transitions in half-space constrained Riesz gases* by
Sung-Soo Byun, Yong-Woo Lee, and Eui Yoo (`arXiv:2608.11813v1`).

## Source & Attribution

- **Title**: *Confinement transitions in half-space constrained Riesz gases*
- **Author(s)**: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo
- **Copyright**: Copyright © 2026 Sung-Soo Byun, Yong-Woo Lee, Eui Yoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11813 (`arXiv:2608.11813v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, propositions, lemmas, theorems, and
  analytic remarks in `main.tex` (`arXiv:2608.11813v1`) are
  formalized in `namespace Papers.arxiv_2608_11813` on canonical `EuclideanSpace ℝ (Fin d)`
  measure carriers, `ordinaryHypergeometric` / `Real.ordinaryHypergeometricPfaff`, and incomplete
  beta integrals, together with intended-domain non-vacuity witnesses across dimensions `d = 1, 2`
  and all interaction regimes.
- **Illustrative figures and numerical tables**: Figures (`fig:interaction-regimes`, `Fig_weakly`,
  `Fig_strongly`, `fig: a-cri`), numerical table values (`tab:s-cri`), and numerical comparisons
  in Remark 2 (`w*(s) ≈ 0.441` at `s = -1.5`) in `main.tex` are numerical/schematic illustrations
  of the main theorems; the exact analytic identity `w^*(-3/2) = 1/2` and the strict inequality
  `w^*(s) < w_c(s)` for `s ∈ (-2, -1)` are proved formally in `AuxFunction.lean`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

| Module | Summary | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2608.11813.lean`](Papers/arxiv_2608_11813/) | Root re-export module | Re-exports all 10 submodules |
| [`Defs.lean`](Papers/arxiv_2608_11813/Defs.lean) | Constants, Riesz kernel, potentials, energy, equilibrium predicate, candidate measures, `f`, and `F` | `quadConst`, `rieszAlpha`, `unconstrainedRadius`, `wallRadius`, `incompleteBeta`, `auxFunc`, `rieszKernel`, `rieszEnergy`, `rieszPotential`, `IsRieszEquilibriumMeasure`, `unconstrainedMeasure`, `wallMeasure`, `confinedMeasure`, `wallMass`, `wallPotentialF` |
| [`RadialConvolution.lean`](Papers/arxiv_2608_11813/RadialConvolution.lean) | Radial convolution monotonicity (`Lemma 4.2`) | `IsRadiallySymmetric`, `IsRadiallyAntitone`, `lem_convolution`, `integral_radialConvolution_le_zero` |
| [`RieszEnergyBasic.lean`](Papers/arxiv_2608_11813/RieszEnergyBasic.lean) | Lower semicontinuity, coercivity, and Prokhorov existence of equilibrium measures | `rieszKernel_add_potential_coercive`, `lintegral_le_liminf_of_tendsto_probabilityMeasure`, `exists_isRieszEquilibriumMeasure_quad`, `exists_isRieszEquilibriumMeasure_halfSpace` |
| [`AuxFunction.lean`](Papers/arxiv_2608_11813/AuxFunction.lean) | Analysis of `f`, critical value `a_cri(d, s)`, hypergeometric representation (`Lemmas 3.1–3.2`), special cases & Remarks 1–3 | `existsUnique_auxFuncDeriv_eq_zero`, `critPoint`, `critValue`, `tendsto_critValue_coulomb`, `auxFunc_eq_ordinaryHypergeometricPfaff`, `critValue_coulomb`, `critValue_dim_one`, `wStar_lt_wC`, `strictMono_critValue_coulomb`, `one_le_critValue_coulomb`, `tendsto_critValue_coulomb_atTop` |
| [`RieszEnergy.lean`](Papers/arxiv_2608_11813/RieszEnergy.lean) | Gaussian spectral representation, strict positive definiteness, uniqueness, Frostman criteria, hypersingular non-confinement | `rieszKernelReal_eq_gaussian_integral_pos`, `rieszBilin_sub_nonneg`, `isRieszEquilibriumMeasure_unique`, `isRieszEquilibriumMeasure_of_eulerLagrange_support`, `wallMass_lt_one_of_isRieszEquilibriumMeasure_hypersingular` |
| [`UnconstrainedBasic.lean`](Papers/arxiv_2608_11813/UnconstrainedBasic.lean) | Normalization, scaling, and hypergeometric/beta integration identities for `unconstrainedMeasure` | `isProbabilityMeasure_unconstrainedMeasure`, `rieszPotential_unconstrainedMeasure_scaling_ne_zero`, `ordinaryHypergeometric_quad_transform`, `chord_mobius_beta_integral` |
| [`UnconstrainedPotential.lean`](Papers/arxiv_2608_11813/UnconstrainedPotential.lean) | Explicit Riesz potential of `unconstrainedMeasure` inside, on, and outside the unit ball | `rieszPotential_unconstrained_eq_of_norm_lt_one`, `rieszPotential_unconstrained_eq_of_norm_eq_one`, `rieszPotential_unconstrained_gt_of_norm_gt_one` |
| [`Unconstrained.lean`](Papers/arxiv_2608_11813/Unconstrained.lean) | `Proposition 2.1` for unconstrained quadratic potentials (`d ≥ 1`, `s ∈ (d - 3, d)`, `C > 0`) and wall measure specialization | `isRieszEquilibriumMeasure_unconstrainedMeasure`, `eq_unconstrainedMeasure_of_isRieszEquilibriumMeasure`, `isRieszEquilibriumMeasure_wallMeasure`, `wallPotentialF_eq_on_ball`, `wallPotentialF_ge_at_zero` |
| [`ConfinementBasic.lean`](Papers/arxiv_2608_11813/ConfinementBasic.lean) | Euler–Lagrange reduction to `wallPotentialF`, `Lemma 4.1`, continuity as `s ↑ d - 2`, and `(d, s) = (2, 0)` log formula | `rieszPotential_confinedMeasure_appendCoord`, `eq_confinedMeasure_of_isRieszEquilibriumMeasure_wallMass_eq_one`, `wallPotentialF_zero_eq`, `wallPotentialF_zero_sub_zero_eq_auxFunc`, `wallPotentialF_dim_two_log_sub` |
| [`Confinement.lean`](Papers/arxiv_2608_11813/Confinement.lean) | `Theorem 2.2` dichotomy (`weakly` vs `strongly` long-ranged regimes), radial monotonicity along `F`, and non-vacuity witnesses | `weakly_long_ranged_not_fully_confined`, `wallPotentialF_ge_zero_xhat`, `strongly_long_ranged_fully_confined_iff`, `thm_fully_confined`, `witness_unconstrained_nonvacuous`, `witness_weakly_long_ranged_not_confined`, `witness_strongly_long_ranged_confined_coulomb`, `witness_strongly_long_ranged_confined_dim_one`, `witness_strongly_long_ranged_not_confined` |

## Correspondence with `main.tex`

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_11813.*`) |
| --- | --- |
| Proposition 2.1 (`Prop_eq msr unconstrained`) | `isRieszEquilibriumMeasure_unconstrainedMeasure`, `eq_unconstrainedMeasure_of_isRieszEquilibriumMeasure` |
| Definition of critical point and `a_cri(d, s)` | `critPoint`, `critValue`, `tendsto_critValue_coulomb` |
| Theorem 2.2 (`thm: fully confined`, `(i)` & `(ii)`) | `thm_fully_confined`, `weakly_long_ranged_not_fully_confined`, `strongly_long_ranged_fully_confined_iff`, `eq_confinedMeasure_of_critValue_le` |
| Remark 1 (Coulomb specialization `s = d - 2`) | `critValue_coulomb`, `wallDensity_eq_unconstrainedDensity` |
| Remark 2 (1D Riesz case & `w^*(s) < w_c(s)`) | `critValue_dim_one`, `wStar`, `wC`, `wStar_eq_rescaled_critValue`, `wStar_lt_wC`, `wStar_neg_three_halves` |
| Remark 3 (`d`-monotonicity and `a_cri(d, d-2) ≥ 1`, divergence as `d → ∞`) | `strictMono_critValue_coulomb`, `one_le_critValue_coulomb`, `tendsto_critValue_coulomb_atTop` |
| Lemma 3.1 (`lem: property f(x)`) | `tendsto_auxFunc_atTop`, `tendsto_auxFunc_zero_right_*`, `strictAntiOn_auxFunc_coulomb`, `existsUnique_auxFuncDeriv_eq_zero`, `auxFunc_strictMaxOn_Ici`, `auxFunc_critPoint_eq` |
| Remark (`Rem_critical special` / `rem:compute critical values`) | `critValue_coulomb`, `critValue_dim_one` |
| Lemma 3.2 (`lem:f(x) hypergeometric`) | `auxFunc_eq_ordinaryHypergeometricPfaff` |
| Lemma 4.1 (`lem:F(0,t)`, `eq:F(0,t)`, `eq:F(0,0)`) | `wallPotentialF_zero_eq`, `wallPotentialF_zero_sub_zero_eq_auxFunc`, `wallPotentialF_dim_two_log_sub` |
| Lemma 4.2 (`lem:convolution`) | `lem_convolution`, `integral_radialConvolution_le_zero` |
