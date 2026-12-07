# Sharp Sign Uncertainty for Trigonometric Polynomials (`arXiv:2606.02299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials*, `arXiv:2606.02299v1` (source TeX (`main.tex`)).

All definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries in the compiled manuscript are formalized in `namespace Papers.arxiv_2606_02299`, verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. A sign discrepancy in the unnumbered Remark on OPUC for trivial measures (`main.tex:853-855`) is documented with explicit counterexamples and exact sign formulas under `## Formalization Notes` below; no downstream results depend on that sign claim. Figure 1 (`extremal_functions.eps`, `main.tex:439-445`) illustrates the normalized Lebesgue extremizers proved analytically in `circleBestSignRadius_haarAddCircle`, `circleBestSignRadius_volume`, and `circleExtremizer_haarAddCircle_numer`.

## Source & Attribution

- **Title**: *Sharp sign uncertainty for trigonometric polynomials*
- **Author(s)**: Tolibjon Ismoilov
- **Copyright**: Copyright © 2026 Tolibjon Ismoilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02299 (`arXiv:2606.02299`, formalized version `arXiv:2606.02299v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` / `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Reversal sign at finite-support termination (unnumbered Remark on OPUC for trivial measures, `main.tex:853-855`, `arXiv:2606.02299v1`)**:
  - *Manuscript statement*: For a finite Borel measure $\mu$ on $\partial\mathbb{D}$ with $\#\operatorname{supp}(\mu) = m < \infty$ satisfying conjugation symmetry $\mathrm{d}\mu(z) = \mathrm{d}\mu(\overline{z})$, the remark states $\Phi_m^*(z) = (-1)^m \Phi_m(z)$.
  - *Mathematical note*: At $n = m = \#\operatorname{supp}(\mu)$, the monic orthogonal polynomial factors over the support as $\Phi_m(z) = \prod_{w \in \operatorname{supp}(\mu)} (z - w)$, so its reversed polynomial satisfies $\Phi_m^*(z) = \overline{\Phi_m(0)}\,\Phi_m(z)$ with $\Phi_m(0) = \prod_{w \in \operatorname{supp}(\mu)} (-w)$. Under conjugation symmetry $\mu(A) = \mu(\overline{A})$, non-real conjugate pairs $\{w, \overline{w}\}$ contribute $(-w)(-\overline{w}) = |w|^2 = 1$, $w = 1 \in \operatorname{supp}(\mu)$ contributes $-1$, and $w = -1 \in \operatorname{supp}(\mu)$ contributes $+1$. Hence the exact identity is
    $$\Phi_m^*(z) = (-1)^{|\{1\} \cap \operatorname{supp}(\mu)|}\,\Phi_m(z) = (-1)^{m - |\{-1\} \cap \operatorname{supp}(\mu)|}\,\Phi_m(z),$$
    which differs from $(-1)^m \Phi_m(z)$ whenever $-1 \in \operatorname{supp}(\mu)$.
  - *Formalized counterexamples (standard Lean axioms only)*:
    - `Papers.arxiv_2606_02299.opucPhiStar_dirac_neg_one` ([OPUCProperties.lean](Papers/arxiv_2606_02299/OPUCProperties.lean)): for the conjugation-invariant Dirac probability measure $\mu = \delta_{-1}$ on `Circle` ($m = 1$), $\Phi_1(z) = z + 1$ satisfies $\Phi_1^*(z) = z + 1 \neq (-1)^1 \Phi_1(z)$.
    - `Papers.arxiv_2606_02299.opucPhiStar_dirac_half_addCircle` ([OPUCBridge.lean](Papers/arxiv_2606_02299/OPUCBridge.lean)): on `AddCircle (1 : ℝ)`, $\mu_0 = \delta_{1/2}$ is a symmetric (`IsSymmetricCircleMeasure`) Borel probability measure whose `Circle` pushforward is $\delta_{-1}$, witnessing $\Phi_1^* = \Phi_1 \neq (-1)^1 \Phi_1$.
  - *Sharp repaired statements proved in Lean*:
    - `Papers.arxiv_2606_02299.opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard` ([OPUCProperties.lean](Papers/arxiv_2606_02299/OPUCProperties.lean))
    - `Papers.arxiv_2606_02299.opucPhiStar_eq_neg_one_pow_sub_ncard_of_map_inv_of_encard` ([OPUCProperties.lean](Papers/arxiv_2606_02299/OPUCProperties.lean))
  - *Downstream impact*: None of the manuscript's subsequent propositions or main theorems (Proposition 13, Lemma 14, Theorem 1, etc.) depend on the sign $(-1)^m$ in $\Phi_m^* = (-1)^m \Phi_m$; all downstream results hold unconditionally and are proved in full.
- **Figure 1 (`extremal_functions.eps`, `main.tex:439-445`)**: Plots the normalized even Lebesgue extremizers for $N \in \{1, 2, 3, 5\}$ on $[-1/2, 1/2]$ with first sign changes at $\pm \frac{1}{2(N+1)}$ and tangent double zeros at $\pm \frac{2k+1}{2(N+1)}$ ($1 \le k \le \lfloor N/2 \rfloor$), corresponding to the analytical results `circleBestSignRadius_haarAddCircle`, `circleBestSignRadius_volume`, and `circleExtremizer_haarAddCircle_numer` in [CircleMain.lean](Papers/arxiv_2606_02299/CircleMain.lean).

## Main Results & Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2606_02299`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Eq. (1.1), `IsEventuallyNonneg`, trig polynomials, `2N` zero bound | `IsEventuallyNonnegWith`, `lastSignChangeRadius`, `IsRealTrigPoly`, `IsRealTrigPoly.encard_zeroSet_le` | [Basic.lean](Papers/arxiv_2606_02299/Basic.lean) |
| Problem `(P1)`, Remark `rem: general remarks`, Lebesgue `(4(2N+1))^{-1}` bound, `\muarc` | `IsSymmetricCircleMeasure`, `circleUpperHalfMeasure`, `circleSignUncertaintyClass`, `circleBestSignRadius`, `circleBestSignRadius_smul`, `evenPart_mem_circleSignUncertaintyClass`, `subIntegral_mem_circleSignUncertaintyClass`, `le_circleBestSignRadius_volume` | [CircleProblem.lean](Papers/arxiv_2606_02299/CircleProblem.lean) |
| Lemma `lem:properties of orthogonal polynomials` (i)–(iii), Remark `rem:properties-of-opuc-for-trivial-measures` (repaired) | `opucPhi_map_starRingEnd_eq`, `norm_opucPhi_eval_lt_norm_opucPhiStar_eval`, `opuc_christoffel_darboux`, `opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard`, `opucPhiStar_dirac_neg_one`, `opucPhiStar_dirac_half_addCircle` | [OPUCFiniteSupport.lean](Papers/arxiv_2606_02299/OPUCFiniteSupport.lean), [OPUCProperties.lean](Papers/arxiv_2606_02299/OPUCProperties.lean), [OPUCBridge.lean](Papers/arxiv_2606_02299/OPUCBridge.lean) |
| Prop. `prop:polynomial-properties-for-trivial-measures` (i)–(iii) | `opucTrivialRKHSPoly`, `circleStar_opucTrivialRKHSPoly`, `degree_opucTrivialRKHSPoly_of_lt_encard`, `norm_circleStar_opucTrivialRKHSPoly_lt`, `opucTrivialRKHSPoly_eval_ne_zero_of_norm_eq_one` | [OPUCBridge.lean](Papers/arxiv_2606_02299/OPUCBridge.lean) |
| RKHS `H_n(P)`, Remark `rem:hermite-biehler-condition-for-zeros`, `K(w, z)`, Lemma `lem:derivative-of-the-phase`, Lemma `lem:interlacing-property-of-zeros`, Lemma `lem:quadrature-formula-for-laurent-polynomials` | `IsRKHSPoly`, `rkhsInner`, `rkhsKernel`, `rkhsKernel_eq_div`, `rkhsPhase`, `hasDerivAt_rkhsPhase`, `rkhsParaOrthog_zeros_interlace`, `laurent_monomial_quadrature`, `trigPoly_quadrature_formula` | [HermiteBiehler.lean](Papers/arxiv_2606_02299/HermiteBiehler.lean), [RKHSKernel.lean](Papers/arxiv_2606_02299/RKHSKernel.lean), [RKHSPhase.lean](Papers/arxiv_2606_02299/RKHSPhase.lean), [RKHSQuadrature.lean](Papers/arxiv_2606_02299/RKHSQuadrature.lean) |
| **Theorem 1** (`thm:best-radius-of-negativity`, parts (i)–(ii)) | `circleFirstZeroRadius`, `circleBestSignRadius_eq_zero_of_encard_le`, `circleBestSignRadius_eq_circleFirstZeroRadius`, `circleExtremizer_mem_and_attains`, `circleExtremizer_unique` | [CircleMain.lean](Papers/arxiv_2606_02299/CircleMain.lean) |
| Eq. (1.5) (extremizer formula), §1.6.1 Lebesgue measure | `circleExtremizer`, `circleExtremizer_mul_cos_sub_eq`, `circleExtremizer_eq_div`, `circleBestSignRadius_haarAddCircle`, `circleBestSignRadius_volume`, `circleExtremizer_haarAddCircle_numer` | [CircleMain.lean](Papers/arxiv_2606_02299/CircleMain.lean) |
| Problem `(P4)`, **Theorem 6** (`thm:equivalence-with-quadrature-problem`) | `IsCircleQuadNodes`, `circleBestQuadRadius`, `circleQuadNodesOPUC`, `isCircleQuadNodes_circleQuadNodesOPUC`, `circleBestSignRadius_eq_circleBestQuadRadius`, `circleBestQuadRadius_haarAddCircle` | [CircleQuadrature.lean](Papers/arxiv_2606_02299/CircleQuadrature.lean) |
| Lemma `lem:basic-facts-about-orthogonal-polynomials-on-real-line` (i)–(iv), Prop. `prop:comparison-of-zeros` | `oprlPsi`, `X_mul_oprlPsi_eq`, `oprl_christoffelDarboux`, `oprlZero`, `oprlZero_interlace`, `integral_eq_sum_oprlQuadratureWeight`, `oprlZero_comparison` | [OPRLRecurrence.lean](Papers/arxiv_2606_02299/OPRLRecurrence.lean), [OPRL.lean](Papers/arxiv_2606_02299/OPRL.lean), [OPRLZeros.lean](Papers/arxiv_2606_02299/OPRLZeros.lean) |
| Problem `(P3)`, Prop. `prop:equivalence-with-polynomial-problem`, Lemma `lem:polynomial-reduction`, Prop. `prop:reduction-to-single-sign-change`, Prop. `prop:reduction-to-multiplication-problem`, Lemma `lem:lukacs-theorem` | `unitIntervalRadius`, `polySignUncertaintyClass`, `polyBestSignRadius`, `polyBestSignRadius_eq_halfArcToUnitInterval_circleBestSignRadius`, `exists_nonneg_div_X_sub_C_of_prod_X_sub_C`, `exists_single_sign_change_of_mem_polySignUncertaintyClass`, `polyBestSignRadius_eq_sInf_mul_div`, `lukacs_odd`, `lukacs_even` | [PolynomialReduction.lean](Papers/arxiv_2606_02299/PolynomialReduction.lean), [Lukacs.lean](Papers/arxiv_2606_02299/Lukacs.lean) |
| **Theorem 3** (`thm:sign uncertainty for polynomials`, parts (i)–(ii)) | `polyExtremizerOdd`, `polyExtremizerEven`, `polyBestSignRadius_two_mul_sub_one`, `polyBestSignRadius_two_mul` | [PolynomialProblem.lean](Papers/arxiv_2606_02299/PolynomialProblem.lean) |
| Polar measures, Prop. `prop:decomposition-for-polar-measures`, Lemma `lem:facts-about-zonal-spherical-harmonics`, Lemma `lem:symmetrization-of-enn-functions`, Remark `rem:symmetrization not identically zero` | `poleStabilizerSubgroup`, `IsPolarSphereMeasure`, `spherePolarMeasure`, `integral_eq_half_integral_spherePolarMeasure`, `sphereSymmetrize`, `SphereHarmonicPoly`, `sphereSymmetrize_harmonic_eq_zonal`, `zonalHarmonic_eq_poly_inner`, `sphereSymmetrize_mem_and_radius_le`, `eq_zero_of_sphereSymmetrize_eq_zero` | [SpherePolar.lean](Papers/arxiv_2606_02299/SpherePolar.lean), [SphereSymmetrization.lean](Papers/arxiv_2606_02299/SphereSymmetrization.lean) |
| Problem `(P2)`, **Theorem 2** (`thm:reduction-to-dimension-one`), **Corollary 4** (`cor:uniform-measures-on-spheres`), **Corollary 5** (`cor:yudins-problem`) | `sphereSignUncertaintyClass`, `sphereBestSignRadius`, `sphereExtremizer`, `circleExtremizer_even`, `sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius`, `sphereExtremizer_mem_and_attains`, `sphereBestSignRadius_uniformSphereMeasure_two_mul_sub_one`, `sphereBestSignRadius_uniformSphereMeasure_two_mul`, `yudinPositivityClass`, `yudinPositivityInfimum`, `integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero`, `yudinPositivityInfimum_two_mul_sub_one_le`, `yudinPositivityInfimum_two_mul_le` | [SphereMain.lean](Papers/arxiv_2606_02299/SphereMain.lean) |

## Module Structure

- [Papers/arxiv-2606.02299.lean](Papers/arxiv_2606_02299/) — root export re-exporting all 20 modules below.
- Circle sign uncertainty & OPUC/RKHS machinery: `Basic.lean`, `CircleProblem.lean`, `OPUCFiniteSupport.lean`, `OPUCProperties.lean`, `OPUCBridge.lean`, `HermiteBiehler.lean`, `RKHSKernel.lean`, `RKHSPhase.lean`, `RKHSQuadrature.lean`, `CircleMain.lean`, `CircleQuadrature.lean`.
- Unit-interval polynomial & OPRL machinery: `OPRLRecurrence.lean`, `OPRL.lean`, `OPRLZeros.lean`, `PolynomialReduction.lean`, `Lukacs.lean`, `PolynomialProblem.lean`.
- Higher-dimensional sphere, Jacobi specialization & Yudin's problem: `SpherePolar.lean`, `SphereSymmetrization.lean`, `SphereMain.lean`.

## Upstream Libraries

This formalization builds directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (note: the two-square Lukács representation on `[0, 1]` in `Lukacs.lean` is proved directly without external SOS modules):
- `PaperLib` orthogonal polynomials and zeros: `PaperLib.Analysis.OrthogonalPolynomials.{UnitCircle,SturmLiouvilleDarboux,DiscreteOrthogonality,JacobiZeros}` (transitively using `PaperLib.Analysis.OrthogonalPolynomials.Jacobi`)
- `PaperLib` orthogonal group averaging, spherical caps, and zonal spherical harmonics: `PaperLib.Geometry.Convex.OrthogonalGroup`, `PaperLib.Geometry.Sphere.Cap`, `PaperLib.Analysis.MvPolynomial.SphericalZonal` (transitively using `PaperLib.Analysis.MvPolynomial.SphericalHarmonic`)
- `TauCeti` measures, Beta distributions, and sphere coordinates: `TauCeti.MeasureTheory.Measure.{Dirac,Support}`, `TauCeti.Analysis.SpecialFunctions.Beta`, `TauCeti.Probability.Distributions.Beta.{Basic,Reflection}`, `TauCeti.Probability.Distributions.Uniform.Sphere.{Basic,Coordinate}`

## Verification

Verified on frozen `HEAD` with zero `sorry`s using scoped:
- `lake build`
- `lake exe runLinter --no-build` (reports axioms strictly `[propext, Classical.choice, Quot.sound]`)
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2606_02299'`
