# Formalization of `arXiv:2608.07552`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soumic Sarkar, *Exact Contraction Rates via the Berkson--Porta
Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction* (`arXiv:2608.07552`).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source
`sn-article.tex` of Soumic Sarkar, *Exact Contraction Rates via the
Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction*
(`arXiv:2608.07552`, 2026-08-01). Each item below is accompanied by a compiling counterexample and
adjusted formulation in the formalization under standard Lean axioms.

### 1. Factor-of-2 normalization mismatch between $F_K$ and the printed formula for $d_K$

- **Location**: `sn-article.tex`, Section 2.1, lines 234--236.
- **Compiled statement**: Line 234 defines the Kobayashi distance as the length metric
  $d_K(x, y) = \inf_\gamma \int_0^1 F_K(\gamma(s), \dot\gamma(s))\,ds$, and line 236 states that on
  the unit disc $D$, $F_K(z, v) = |v| / (1 - |z|^2)$ has associated distance
  $d_K(z, w) = 2 \tanh^{-1} \lvert (z - w) / (1 - \bar z w) \rvert$.
- **Note**: Integrating $F_K(t, 1) = (1 - t^2)^{-1}$ along $[0, r]$ gives $\tanh^{-1}(r)$
  rather than $2\tanh^{-1}(r)$. The true length metric induced by $F_K(z, v) = |v| / (1 - |z|^2)$
  is `TauCeti.hyperbolicDist z w = Real.artanh ‖(z - w) / (1 - conj w * z)‖` (whose minimality is
  established in `TauCeti.isLeast_hyperbolicLength`), whereas the `2 * artanh` formula corresponds to
  the curvature-$-1$ Poincaré metric $2 |v| / (1 - |z|^2)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2608_07552.hyperbolicDist_ne_printedKobayashiDist` and
  `Papers.arxiv_2608_07552.printedKobayashiDist_not_isLeast_hyperbolicLength` in
  `Papers/arxiv_2608_07552/Preliminaries.lean` show at $(0, 1/2)$ that the printed `2 * artanh`
  formula does not equal the least path length of $F_K$.
- **Repair & downstream impact**: Because every contraction inequality in the paper is homogeneous of
  degree $1$ in the distance, all results hold identically for both `TauCeti.hyperbolicDist` (the
  exact length metric of $F_K$) and `printedKobayashiDist = 2 * TauCeti.hyperbolicDist`. Both
  normalizations are proved throughout Sections 2--4.

### 2. Missing hyperbolic convexity hypothesis on $K \subset D$ in Theorem 4

- **Location**: `sn-article.tex`, Section 3.2, Theorem 4, lines 350--357.
- **Compiled statement**: Theorem 4 assumes that $K \subset D$ is forward invariant under
  $\dot z = f(z)$ and that $\lambda_{\mathrm{local}}(z) \ge 2a$ for all $z \in K$, and concludes both
  that $\dot z = f(z)$ is intrinsically contracting on $K$ with rate $a$ and that
  $d_K(\phi_t(x), \phi_t(y)) \le e^{-at} d_K(x, y)$ for all $x, y \in K$ and $t \ge 0$.
- **Note**: The differential intrinsic-contraction conclusion holds on any forward-invariant
  $K \subset D$, but the finite-distance bound requires integrating along a minimizing Poincaré
  geodesic joining $x$ and $y$ inside $K$. When $K$ is not hyperbolically convex, the geodesic
  between $x, y \in K$ can enter $D \setminus K$, where $\lambda_{\mathrm{local}}$ may fall below
  $2a$, causing $d_K(\phi_t(x), \phi_t(y))$ to decay strictly slower than $e^{-at} d_K(x, y)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2608_07552.not_unqualified_thm_reduction` and
  `Papers.arxiv_2608_07552.not_isHyperbolicallyConvex_counterSet` in
  `Papers/arxiv_2608_07552/ReductionCounterexample.lean` construct the cubic generator
  $f(z) = -z(1 - \frac{9}{10} z^2)$ ($a = 1$, satisfying all standing Berkson--Porta hypotheses) and
  the forward-invariant cone $K = \{z \in D : (\mathrm{Re}\,z)^2 \le 5(\mathrm{Im}\,z)^2\}$
  (containing $0$), prove $\lambda_{\mathrm{local}}(z) \ge 2$ everywhere on $K$, and prove that
  between $z_0 = (-2 - i)/5 \in K$ and $w_0 = (-2 + i)/5 \in K$ there exists $t > 0$ with
  $d_K(\phi_t(z_0), \phi_t(w_0)) > e^{-t} d_K(z_0, w_0)$ (for both `TauCeti.hyperbolicDist` and
  `printedKobayashiDist`).
- **Repair & downstream impact**: Adding the hypothesis `IsHyperbolicallyConvex K` restores the
  finite-distance bound (`hyperbolicDist_le_exp_mul_of_localContractionRate` and
  `printedKobayashiDist_le_exp_mul_of_localContractionRate` in
  `Papers/arxiv_2608_07552/Reduction.lean`), while the differential conclusion holds without
  convexity (`isIntrinsicallyContractingOn_of_localContractionRate`). Since the full unit disc $D$ is
  hyperbolically convex (`isHyperbolicallyConvex_ball`), Corollary 1 is unaffected.

### 3. Locus of failure for the extremal Carathéodory function $p(z) = a(1 + z)/(1 - z)$

- **Location**: `sn-article.tex`, Abstract (line 148), Section 1 (line 180), Section 5 introduction
  (line 456), Section 5.3 (line 503), and Section 8 (line 576).
- **Compiled statement**: These prose passages assert that the extremal function
  $p(z) = a(1 + z)/(1 - z)$ of Proposition 7 violates the pointwise
  inequality (2) "everywhere on $D$ except at the origin" / "almost everywhere
  on the disc".
- **Note**: For every $z \in D$, exact algebra gives
  $$\lambda_{\mathrm{local}}(z) - 2a = 8a\,\frac{(\mathrm{Re}\,z - |z|^2)(1 - \mathrm{Re}\,z)}{|1 - z|^4}.$$
  Since $1 - \mathrm{Re}\,z > 0$ on $D$, inequality (2) holds strictly on the
  entire open horodisc $B(1/2, 1/2) = \{z \in D : |z - 1/2| < 1/2\}$ (which has planar Lebesgue
  measure $\pi/4 > 0$, one quarter of the area of $D$) and holds with equality on its boundary
  $\partial B(1/2, 1/2) \cap D$. It fails on the complementary three quarters of the disc
  $D \setminus \overline{B(1/2, 1/2)}$, which includes the negative real radius $(-1, 0)$ treated in
  Proposition 7.
- **Formal disproof & sharp characterization**: In `Papers/arxiv_2608_07552/Obstruction.lean`,
  `bpLambda_extremalCaratheodory_sub_eq` proves the exact identity above,
  `two_mul_le_bpLambda_extremalCaratheodory_iff` and `two_mul_lt_bpLambda_extremalCaratheodory_iff`
  characterize the exact closed and open horodisc loci, and `not_extremal_fails_ae` proves
  $B(1/2, 1/2) \subseteq \{z \in D : \lambda_{\mathrm{local}}(z) > 2a\}$ and that the non-failure set
  has strictly positive 2D Lebesgue measure. Proposition 7, Remark 8, and Corollary 2 are completely
  valid as stated.

## Source & Attribution

- **Title**: *Exact Contraction Rates via the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction*
- **Author(s)**: Soumic Sarkar
- **Copyright**: Copyright © 2026 Soumic Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07552 (`arXiv:2608.07552v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, and mathematical remark in
Sections 2--5 and Appendix A of `sn-article.tex` is formalized
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero external axioms. All declarations live inside
`namespace Papers.arxiv_2608_07552` and are stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`TauCeti.hyperbolicDist`, `TauCeti.hyperbolicLength`,
`Real.upperRightDini`, `Complex.IsInfinitesimalGeneratorOf`, `Complex.HasBerksonPortaRepr`,
`Complex.IsCaratheodoryOnDisc`, `Complex.cayleyCaratheodoryKernel`,
`MeasureTheory.Measure.herglotzTransform`, and `TauCeti.circleDensityMeasure`).

Section 6 contains purely illustrative numerical evaluations and two plot
references (`fig1_threshold_sharpness.jpg`, `fig2_explicit_obstruction.jpg`, not included in the
source archive) that the paper explicitly notes play no role in any proof; all underlying closed-form
formulas and sharp bounds are proved in Sections 4 and 5.

Three mathematical discrepancies found in the compiled TeX are documented with compiling
counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_07552.lean` | Umbrella | Re-exports all five modules below |
| `Papers/arxiv_2608_07552/Preliminaries.lean` | Section 2 | Kobayashi/Poincaré metrics, Schwarz--Pick, variational ODE, Dini comparison, intrinsic contraction, global contraction, Berkson--Porta representation, Note #1 disproof |
| `Papers/arxiv_2608_07552/Reduction.lean` | Section 3 | Poincaré weight, local contraction rate ODE, reduction theorem with hyperbolic convexity, origin exactness, Berkson--Porta substitution, strict necessity |
| `Papers/arxiv_2608_07552/ReductionCounterexample.lean` | Section 3.2 (Note #2) | Explicit counterexample on a forward-invariant non-convex cone showing hyperbolic convexity is necessary for the finite-distance bound of Theorem 4 |
| `Papers/arxiv_2608_07552/Threshold.lean` | Section 4 | Cubic family $p_c(z) = a(1 - c z^2)$, polar profile, sharp threshold $\lvert c \rvert \le 2/3$, global contraction on $D$, near-origin sharpness and $O(r^4)$ asymptotics |
| `Papers/arxiv_2608_07552/Obstruction.lean` | Section 5, Appendix A | Extremal Carathéodory counterexample, monotone degradation, exact horodisc locus (Note #3), rotational covariance, unique Herglotz representation, integral representation of $\Lambda[p](z) - 2a$, kernel negativity, point-mass vs. smooth density analysis |

## Main Results Correspondence

| Paper item (`sn-article.tex`) | Lean declaration(s) in `Papers.arxiv_2608_07552` |
|:--- |:--- |
| Kobayashi/Poincaré metrics (Section 2.1, L234--236) | `poincareMetric`, `kobayashiMetricOnDisc`, `kobayashiMetricOnDisc_eq_poincareMetric`, `printedKobayashiDist`, `hyperbolicDist_ne_printedKobayashiDist`, `printedKobayashiDist_not_isLeast_hyperbolicLength` |
| Proposition 1 (Schwarz--Pick) | `poincareMetric_map_le`, `schwarzPick`, `schwarzPick_printedKobayashiDist` |
| Assumption 1 & variational ODE (Section 2.2, L247--252) | `Complex.IsInfinitesimalGeneratorOf`, `hasDerivWithinAt_deriv_of_generator`, `continuousOn_deriv_of_generator` |
| Lemma 1 (Dini comparison) | `dini_comparison`, `dini_comparison_of_limsup` |
| Definition 1 | `IsIntrinsicallyContractingOn`, `IsIntrinsicallyContracting` |
| Theorem 2 | `hyperbolicDist_le_exp_mul_of_isIntrinsicallyContracting`, `printedKobayashiDist_le_exp_mul_of_isIntrinsicallyContracting` |
| Theorem 3 (Berkson--Porta) & Remark 2 | `berksonPorta_exists_of_map_zero`, `exists_semigroup_of_berksonPorta`, `berksonPorta_iff`, `berksonPorta_unique_eqOn`, `deriv_zero_eq_neg_of_berksonPorta`, `isNormalizedCaratheodory_inv_mul_of_berksonPorta` |
| Lemma 2 | `poincareWeight`, `localContractionRate`, `hasDerivWithinAt_poincareMetric_sq_of_generator` |
| Theorem 4 | `IsHyperbolicallyConvex`, `isIntrinsicallyContractingOn_of_localContractionRate`, `hyperbolicDist_le_exp_mul_of_localContractionRate`, `printedKobayashiDist_le_exp_mul_of_localContractionRate`, `not_unqualified_thm_reduction` |
| Remark 3 | `localContractionRate_zero_of_deriv_zero`, `rate_le_of_isIntrinsicallyContractingOn_origin` |
| Proposition 5 & Problem 2 | `bpLambda`, `localContractionRate_eq_bpLambda`, `hyperbolicDist_le_exp_mul_of_bpLambda`, `printedKobayashiDist_le_exp_mul_of_bpLambda` |
| Remark 4 | `hasDerivWithinAt_poincareMetric_sq_zero_gt_of_lt`, `not_isIntrinsicallyContractingOn_of_localContractionRate_lt`, `exists_poincareMetric_sq_gt_exp_of_localContractionRate_lt` |
| Definition 2 & Remark 5 | `familyCaratheodory`, `familyGenerator`, `isCaratheodoryOnDisc_familyCaratheodory`, `exists_semigroup_familyGenerator` |
| Theorem 6 & Remark 7 | `bpLambda_familyCaratheodory_polar_eq`, `familyWorstRate`, `forall_bpLambda_familyCaratheodory_ge_iff_of_nonneg`, `forall_bpLambda_familyCaratheodory_ge_iff`, `forall_localContractionRate_familyGenerator_ge_iff` |
| Corollary 1 | `isIntrinsicallyContracting_familyGenerator`, `hyperbolicDist_le_exp_mul_familyGenerator`, `printedKobayashiDist_le_exp_mul_familyGenerator`, `exists_semigroup_familyGenerator_contracting`, `not_isIntrinsicallyContracting_familyGenerator_of_gt` |
| Remark 6 | `exists_mem_ball_bpLambda_familyCaratheodory_lt`, `familyWorstRate_sub_eq`, `isBigO_familyWorstRate_sub` |
| Proposition 7 & Remark 8 | `extremalCaratheodory`, `isCaratheodoryOnDisc_extremalCaratheodory`, `bpLambda_extremalCaratheodory_neg_real`, `not_isIntrinsicallyContracting_extremal`, `strictAntiOn_extremalRatio`, `tendsto_extremalRatio_zero`, `tendsto_extremalRatio_one` |
| Exact horodisc locus (Note #3) | `bpLambda_extremalCaratheodory_sub_eq`, `two_mul_le_bpLambda_extremalCaratheodory_iff`, `two_mul_lt_bpLambda_extremalCaratheodory_iff`, `not_extremal_fails_ae` |
| Lemma 3 (Herglotz representation) & integral identity (Section 5.2, L485) | `herglotz_representation_existsUnique`, `hasDerivAt_herglotzTransform`, `bpLambda_herglotzTransform_sub_eq_integral`, `bpLambda_sub_eq_integral_herglotzKernelPhi` |
| Lemma 4 & Corollary 3 | `herglotzAtom`, `herglotzKernelPhi`, `herglotzAtom_eq_one_comp`, `bpLambda_herglotzAtom_eq_one`, `herglotzKernelPhi_neg_mul` |
| Corollary 2 & Remark 9 | `herglotzKernelPhi_neg_mul_lt_zero`, `herglotzTransform_smul_dirac`, `bpLambda_smul_herglotzAtom_neg_mul_lt`, `cubicHerglotzMeasure`, `cubicHerglotzMeasure_density_circleMap`, `herglotzTransform_cubicHerglotzMeasure_eq_familyCaratheodory` |
