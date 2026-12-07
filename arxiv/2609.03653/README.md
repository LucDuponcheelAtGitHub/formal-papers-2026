# The Derived Set of Multiple Star Polylogarithms (`arXiv:2609.03653`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangtao Li, *The derived set of multiple star polylogarithms*
(`arXiv:2609.03653`).

## Source & Attribution

- **Title**: *The derived set of multiple star polylogarithms*
- **Author(s)**: Jiangtao Li
- **Copyright**: Copyright © 2026 Jiangtao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03653 (`arXiv:2609.03653v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2609.03653`
are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms and no `sorry`. The open subordination conjecture from Section 1 is
recorded solely as a `Prop` definition (`Papers.arxiv_2609_03653.SubordinationConjecture`) and is
not assumed anywhere.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2609_03653` (re-exported by
`Papers/arxiv_2609_03653.lean`):

- **Section 1 (Main Theorems & Open Conjecture)**:
  - Theorem `cm` (complete monotonicity, Hausdorff–Stieltjes representation on $\Lambda$, and
    univalence of finite and infinite shifted and unshifted multiple star polylogarithms on
    $\mathcal{D}$): `thm_cm`, `thm_cm_i`, `thm_cm_ii`, `thm_cm_iii`, `thm_cm_iv` (`Univalence.lean`).
  - Theorem `one` (polylogarithm-star bijection and homeomorphism
    $\eta_{\mathcal{S}} : \widetilde{\mathcal{ST}} \simeq_t \mathcal{H} \setminus \{1\}$ via the
    binary coordinate $\beta$ and polar identification $\tau_{\mathcal{S}}$): `etaS_bijOn`,
    `tauS_bijOn`, `tauS_homeomorph`, `PhiS_bijOn`, `PhiS_homeomorph`, `etaS_homeomorph`
    (`Correspondence.lean`).
  - Real slice $z = 1$ (zeta-star correspondence): `etaOne_bijOn` (`CyclotomicDerivedSet.lean`).
  - Corollary `minusone` (alternating real slice $\eta_{-1} : \widehat{\mathcal{T}} \to [1/2, 1)$):
    `etaNegOne_bijOn`, `etaNegOne_iteratedLim_bijOn` (`Correspondence.lean`).
  - Theorem `cyc` (countability and density of $\mathcal{C}^\star$ in $\mathcal{H}^o$, and
    $(\mathcal{C}^\star)^{(n)} = \mathcal{H}$ for all $n \ge 1$): `thm_cyc`,
    `countable_cyclotomicStarSet`, `cyclotomicStarSet_subset_openRightHalfPlaneHo`,
    `openRightHalfPlaneHo_subset_closure_cyclotomicStarSet`, `derivedSet_cyclotomicStarSet`,
    `iterate_derivedSet_cyclotomicStarSet` (`CyclotomicDerivedSet.lean`).
  - Open Conjecture (subordination and positivity of Taylor coefficients for $p_{\mathbf{k},\boldsymbol{\ell}}$):
    `SubordinationConjecture` (`CyclotomicDerivedSet.lean`).
- **Section 2 (Finite and Infinite Multiple Star Polylogarithms)**:
  - Lemma `lim`: `nestedHarmonicS_gt_one_of_two_le`, `nestedHarmonicS_lt_self_of_two_le`,
    `nestedHarmonicS_strictMono`, `tendsto_nestedHarmonicS` (`HarmonicLimits.lean`).
  - Proposition `equ` (iterated cube integral representation): `finH_cons`, `hasSum_finH_ball`,
    `finH_eq_tsum_ball`, `differentiableOn_finH_slitOne` (`CubeIntegral.lean`).
  - Proposition `exi` (locally uniform convergence on $\mathcal{D}$ and convergence/divergence at
    $z = 1$): `tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD`, `hasSum_infH_ball`,
    `tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet`,
    `tendsto_partialStarSum_one_atTop_of_head_eq_one`,
    `tendsto_multipleZetaStar_twoOnesInf_atTop` (`Limits.lean`).
  - Proposition `speciallimits`: `tendstoLocallyUniformlyOn_finH_replicate_one_halfPlaneD`,
    `tendstoLocallyUniformlyOn_finH_tail_ones_halfPlaneD`,
    `tendstoLocallyUniformlyOn_finH_append_singleton_halfPlaneD` (`Limits.lean`).
  - Lemma `tailosc`: `coeffA_append_sub_le`, `infCoeffA_sub_coeffA_prefix_le`,
    `tendsto_sup_tail_osc_zero` (`Limits.lean`).
- **Section 3 (Completely Monotone Sequences and Univalent Functions)**:
  - Hausdorff theorem (`hausdorff`): reused from
    `PaperLib.Analysis.CompletelyMonotone.HausdorffMoment`.
  - Proposition `momentdensity` and Corollary `boundaryvalues`: `coeffA_eq_integral_sigmaDensity`,
    `finH_eq_integral_sigmaDensity`, `isCompletelyMonotoneSeq_coeffA`, `strictAnti_coeffA`,
    `tendsto_coeffA_zero`, `tendsto_partialStarSum_unitCircle` (`MomentDensities.lean`).
  - Theorem `wirth` (Wirths univalence), Lemma `closeconvex`, and Lemma `shiftedunivalent`:
    reused/generalized in `PaperLib/Analysis/UnivalentFunctions/WirthsUnivalence.lean` and
    applied in `Univalence.lean`.
- **Section 4 (Strict Separation of the Unit Circle Curves)**:
  - Lemmas `Stieltjescriterion`, `quotientlemma`, and `involution`: `stieltjesCriterion`,
    `quotientLemma`, `involution` (`StieltjesClass.lean`).
  - Proposition `strictMLR` and Corollary `firstmomentstrict`: `sigmaDensity_strictMonoOn_div`,
    `coeffA_one_lt_of_revLexFinite` (`StrictMLR.lean`).
  - Propositions `logderivative` and `finitecross`, and Theorem `finiteseparation`:
    `inStieltjesT_finP`, `deriv_arg_finF_pos`, `deriv_norm_finF_div_neg`, `strictMonoOn_arg_finF`,
    `strictAntiOn_norm_finF`, `norm_lt_and_arg_lt_finF_of_revLexFinite`, `finF_ne_of_revLexFinite`,
    `finH_ne_of_revLexFinite` (`FiniteSeparation.lean`).
  - Lemma `betamoment`: `coeffA_one_eq_sum_two_pow`, `infCoeffA_one_eq_binaryCoord`
    (`BinaryCoords.lean`).
  - Lemmas `weakconvergence` and `noatomzero`, Propositions `infiniteP` and `infinitecross`, and
    Theorem `infiniteseparation`: `tendsto_probabilityMeasure_sigmaMeasure_infPrefix`,
    `tendsto_infH_neg_atTop`, `infMeasure_singleton_zero`, `inStieltjesT_infP`,
    `deriv_arg_infF_pos`, `deriv_norm_infF_neg`, `prop_infiniteP`, `strictMonoOn_arg_infF`,
    `strictAntiOn_norm_infF`, `norm_lt_and_arg_lt_infF_of_revLexInf`, `infH_ne_of_ne`,
    `injOn_infH_unitCircle` (`InfiniteSeparation.lean`).
- **Section 5 (The Polylogarithm-Star Correspondence)**:
  - Proposition `binarycoordinate`: `binaryCoord_bijOn`, `revLexInf_iff_binaryCoord_lt`,
    `BinaryIndex.homeomorphIoc` (`BinaryCoords.lean`).
  - Proposition `indexcontinuity`: `continuousOn_infH_binary_halfPlaneD`,
    `continuousOn_infH_binary_omegaParamSet` (`IndexContinuity.lean`).
  - Lemma `halfplaneimage`, Proposition `Phiinjective`, and Proposition `Phiproper`:
    `PhiS_mapsTo_rightHalfPlaneH_sdiff_one`, `injOn_etaS`, `injOn_PhiS`, `isProperMap_PhiS`
    (`Correspondence.lean`, with $z = 1$ injectivity in `ZetaStarInjective.lean`).
- **Section 6 (Cyclotomic Density and Derived Sets)**:
  - Theorem `cyc`: `CyclotomicDerivedSet.lean`.

## Module Structure

- `Papers/arxiv_2609_03653.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2609_03653/Defs.lean` — Shared domains, indices, series, integrals, operators, and sets.
- `Papers/arxiv_2609_03653/HarmonicLimits.lean` — Nested harmonic sums and coefficient monotonicity.
- `Papers/arxiv_2609_03653/CubeIntegral.lean` — Cube integral representation and bridges to `MultipleZeta`.
- `Papers/arxiv_2609_03653/Limits.lean` — Locally uniform limits, special limits, and tail oscillation.
- `Papers/arxiv_2609_03653/StieltjesClass.lean` — Stieltjes class $\mathfrak{T}$ closure, criterion, quotient, and involution.
- `Papers/arxiv_2609_03653/MomentDensities.lean` — Representing densities $\sigma_{\mathbf{k}}$ and boundary convergence.
- `Papers/arxiv_2609_03653/Univalence.lean` — Univalence on $\mathcal{D}$ and Theorem `cm`.
- `Papers/arxiv_2609_03653/StrictMLR.lean` — Strict monotone likelihood-ratio order on densities.
- `Papers/arxiv_2609_03653/FiniteSeparation.lean` — Finite-index logarithmic derivative, curve monotonicity, and separation.
- `Papers/arxiv_2609_03653/BinaryCoords.lean` — First moment $\beta(\mathbf{k})$ and binary index topology.
- `Papers/arxiv_2609_03653/InfiniteSeparation.lean` — Weak convergence, absence of zero atom, and infinite-index separation.
- `Papers/arxiv_2609_03653/IndexContinuity.lean` — Joint continuity in the binary index and complex variable.
- `Papers/arxiv_2609_03653/ZetaStarInjective.lean` — Strict monotonicity and injectivity at $z = 1$.
- `Papers/arxiv_2609_03653/Correspondence.lean` — Properness, invariance of domain, Theorem `one`, and Corollary `minusone`.
- `Papers/arxiv_2609_03653/CyclotomicDerivedSet.lean` — Cyclotomic density, Theorem `cyc`, $z = 1$ slice, and open conjecture definition.
- `PaperLib/Analysis/UnivalentFunctions/WirthsUnivalence.lean` — Reusable close-to-convex univalence criterion and Wirths theorem on $\mathrm{Re}\, z < 1$.

## Formalization Notes

Source: Jiangtao Li, *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`,
`The_derived_set_of_multiple_star_polylogarithms.tex`).
