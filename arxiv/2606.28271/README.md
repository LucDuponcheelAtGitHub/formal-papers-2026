# Which Saddles Contribute? The South-East Rule for Multidimensional Integrals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Which Saddles Contribute? The South-East Rule for Multidimensional
Integrals* by Inês Aniceto, Job Feldbrugge, and Christopher J. Howls (`arXiv:2606.28271v2`,
`math-ph`). All declarations live inside `Papers.arxiv_2606_28271` and are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms.

## Source & Attribution

- **Title**: *Which Saddles Contribute? The South-East Rule for Multidimensional Integrals*
- **Author(s)**: Inês Aniceto, Job Feldbrugge, Christopher J. Howls
- **Copyright**: Copyright © 2026 Inês Aniceto, Job Feldbrugge, Christopher J. Howls (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28271 (`arXiv:2606.28271v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Five minor typographical, sign, caption, interval-endpoint, and derivative-order discrepancies
identified in `main.tex` (`arXiv:2606.28271v2`) are accompanied
by explicit counterexample theorems and verified repairs inside `Papers.arxiv_2606_28271` (all
proved under standard Lean axioms; zero downstream results were omitted):

1. **Borel Coordinate Jacobian Sign (Eq. (26), `main.tex:472,476`)**:
   Under $t = -i f(x)$, `main.tex:476` writes $\phi(t) = [\mathrm{d}t / \mathrm{d}x]^{-1} = -i [\mathrm{d}f(x) / \mathrm{d}x]^{-1}$
   (and `main.tex:472` prints $\mathrm{d}x$ under the $t$-integral). Because $(-i)^{-1} = +i$, the
   exact inverse derivative is $+i [f'(x)]^{-1}$, whereas multiplying $-i f'(x)$ by $-i [f'(x)]^{-1}$
   gives $-1$. Proved repaired in `Papers.arxiv_2606_28271.borelJacobian1D_eq_I_mul_inv_deriv`
   and `Papers.arxiv_2606_28271.deriv_borelCoord_mul_borelJacobian1D`, and refuted as printed in
   `Papers.arxiv_2606_28271.jacobian_printed_sign_mul_deriv_eq_neg_one` (`ResurgenceBorel.lean`).
2. **Pearcey $(y=0, z=1)$ Saddle Relevance Caption (Fig. 1, `main.tex:211`)**:
   The caption states that *"points $1$ and $2$ are relevant (the green points) and $3$ is irrelevant
   (the red point)"*, whereas `main.tex:194,211,334,482` and the Stokes geometry show that the real
   saddle (`0`) and right-half-plane complex saddle (`2`, $\mathrm{Re}(t_2) > 0$) are relevant at
   $\theta = 0$ while the left-half-plane complex saddle (`1`, $\mathrm{Re}(t_1) < 0$) is
   irrelevant. Proved in `Papers.arxiv_2606_28271.southEastRule_pearceyZeroOne` and
   `Papers.arxiv_2606_28271.figPearcey_caption_irrelevance_counterexample`
   (`PearceyAndAiryExamples.lean`).
3. **Rotated Pearcey Stokes Transition Angle (Fig. 2, `main.tex:334`)**:
   Near the end of the caption, `main.tex:334` prints *"Stokes transitions at $\theta = 0, \pi/2, 2\pi/3$
   show that all saddles are adjacent"*. For $\Psi_\theta(0, 1; k)$, the Stokes transition between
   the real saddle (`0`) and right-half-plane saddle (`2`) lies at $\theta = \pi / 3$ (matching
   earlier sentences in `main.tex:334,482`), not at $\theta = \pi / 2$. Proved in
   `Papers.arxiv_2606_28271.figPearcey_rotate_stokes_angle_counterexample` and
   `Papers.arxiv_2606_28271.exp_pi_div_three_mem_stokesLine_pearceyZeroOne`
   (`PearceyAndAiryExamples.lean`).
4. **Open vs. Closed Slope Interval in Algorithm 1 (Algorithm 1, `main.tex:737-739`)**:
   Step 1 of Algorithm 1 prints $\theta_{jk} = \arg(t_k - t_j) \in [-\pi / 2, 0]$. Including the
   vertical endpoint $\theta_{jk} = -\pi / 2$ triggers spurious jumps between distinct real saddles
   and corrupts their $\theta = 0$ weights; the homotopy sweep across $\theta \in (0, \pi / 2)$
   selects the strict open quadrant $\theta_{jk} \in (-\pi / 2, 0)$ (`IsStrictSouthEast`). Proved
   in `Papers.arxiv_2606_28271.stokesEdgeJump_closedSouthEast_corrupts_real_saddle`,
   `Papers.arxiv_2606_28271.homotopy_evolution_eq_southEastRule`, and
   `Papers.arxiv_2606_28271.southEastRule_eq_n₀_of_re_nonpos` (`SouthEastRule.lean`).
5. **Euler--Lagrange Potential Derivative Order (Section VII, `main.tex:1532`)**:
   For $S[x] = \int_0^T [\frac{1}{2} m \dot{x}(t)^2 - V(x(t))]\,\mathrm{d}t$, `main.tex:1532`
   prints $m \ddot{x}(t) = -V''(x(t))$ instead of $-V'(x(t))$. Proved repaired on
   `TauCeti.IsActionStationary` in `Papers.arxiv_2606_28271.isActionStationary_particleLagrangian_iff`
   and refuted for the printed second-derivative formula on $V(q) = \frac{1}{2} q^2$, $x(t) = \cos t$
   in `Papers.arxiv_2606_28271.eulerLagrange_printed_second_deriv_counterexample`
   (`CatastropheSeriesAndWick.lean`).

## Scope & Source Notes

- **Verified scope**: Every analytical definition, gradient-flow argument, Borel--Laplace
  resummation derivation, South-East homotopy rule, catastrophe expansion, Wick-rotation relation,
  regulator analysis, and example region classification in `main.tex`
  is formalized and proved in Lean 4 under standard Lean axioms. Numerical quadrature plots and
  numerical Padé-approximant curves in the figures are outside deductive proof scope, while the
  underlying exact algebraic identities, root localization bounds, critical-point Borel orderings,
  and Stokes-graph configurations are proved formally. Specifically, in `ResurgenceBorel`,
  `conformalPade_stokesConstant_eq` and `conformalPade_exact_rational_stokesConstant_eq` (with
  joint non-vacuity witness `conformalPade_exact_rational_stokesConstant_witness`) extract
  the Stokes constant $K$ under explicit simple-pole asymptotic matching $o((s - 1)^{-1})$ or an
  exact rational Darboux model matching the `[M/M]` diagonal Padé approximant (`IsDiagonalPade`).
  Complementing this, `PadeAndResurgenceAsymptotics` proves Montessus de Ballore `[M/1]` row Padé
  convergence (`montessus_simple_pole_one_pade_convergence`,
  `conformalPade_transcendental_stokesConstant_tendsto`, `conformalPade_transcendental_witness`
  for $G(s) = \exp(s/2)$) for arbitrary transcendental analytic Borel remainders on $B(0, R)$
  ($R > 1$), yielding pole convergence $s_M \to 1$, residue convergence to $K$, and punctured-disk
  convergence on $B(0, R) \setminus \{1\}$, while convergence of general diagonal `[M/M]` Padé
  sequences for arbitrary transcendental functions remains outside scope.
- **Topological intersection & Stokes inputs**: In `PadeAndResurgenceAsymptotics`,
  `foldTransseriesIntegralCoeff_airy_stokesConstant` computes the fold ($A_2$) Stokes constant
  $K_{+-} = 1$ from first principles via Stirling asymptotics of the catastrophe integral
  coefficients, and in `PearceyThimbleDecomposition`,
  `pearceyZeroOne_steepestDescent_pi_div_two_eq_realLocus`,
  `pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus`, and
  `southEastRule_pearceyZeroOne_unconditional` prove directly from the Cauchy--Riemann ODE
  `IsIntegralCurveOn` that $\mathcal{J}_0(\pi / 2) = \mathbb{R}$,
  $\mathcal{K}_0(\pi / 2) \cap \mathbb{R} = \{u_0\}$, and $n_0 = ![w_0, 0, 0]$ for Pearcey
  $(0, 1)$. More generally, `ThimbleFlow.steepestAscent_pi_div_two_inter_realLocus_of_strictLocalMin`
  and `SouthEastRule.southEastRule_of_schwarzSymmetric_ascent_support` show that any seed weight
  supported on saddles whose $\theta = \pi / 2$ dual thimble intersects $\mathbb{R}^d$ vanishes on
  non-real saddles and preserves real saddles while zeroing left-half-plane saddles; for higher-
  dimensional ($d \ge 2$) and general worked-example systems, the exact integer Stokes constants
  $K_{jk} \in \mathbb{Z}$ and initial Euclidean-limit intersection weights $n_0(j) \in \mathbb{Z}$
  remain abstract algebraic/graph inputs (with orientation-reversal equivariance) rather than being
  computed topologically from thimble intersection homology $\langle \mathcal{K}_j, \mathbb{R}^d \rangle$
  in $\mathbb{C}^d$.
- **Shared mathematical carriers**: Formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib`
  types and theorems, including `EuclideanSpace ℝ (Fin d)`, `EuclideanSpace ℂ (Fin d)`,
  `IsIntegralCurveOn` and `gradient` (`TauCeti.Analysis.Calculus.Morse.GradientFlow`),
  `Asymptotics.stokesLine` and `Asymptotics.higherOrderStokesLine`
  (`PaperLib.Analysis.Asymptotics.GevreyBorel.StokesSmoothing`), `Asymptotics.borelTransform` and
  `Asymptotics.borelLaplaceSum` (`PaperLib.Analysis.Asymptotics.GevreyBorel.Resummation`),
  `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDeriv`
  (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`),
  `Asymptotics.det2D` and `Asymptotics.integral_cexp_neg_half_quad2D`
  (`PaperLib.Analysis.Asymptotics.SteepestDescent2D`), `Real.airyAi` and
  `Real.tendsto_intervalIntegral_exp_I_airyPhase` (`PaperLib.Analysis.SpecialFunctions.Airy` via
  `PaperLib.Analysis.SpecialFunctions.AiryFourier`),
  `Int.doubleFactorial` (`PaperLib.Data.Nat.DoubleFactorial`), `TauCeti.doubleWell`
  (`TauCeti.Geometry.Manifold.Morse.Cell.Examples.DoubleWell`), and `TauCeti.lagrangianAction` /
  `TauCeti.IsActionStationary` (`TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction`).

## Module Map

- **`Papers.arxiv_2606_28271.Defs`** (`Defs.lean`): Complexified coordinates (`realToComplex`,
  `conjSpace`, `realLocus`), `IsRealOnRealLocus`, `IsSchwarzSymmetric`, oscillatory integrals
  (`oscillatoryPrefactor`, `rotatedOscillatoryIntegral`, Gaussian-regularized
  `oscillatoryIntegral` with `oscillatoryIntegral_eq`, `oscillatoryIntegral_eq_mul_of_tendsto`,
  `integrable_gaussianRegulatedOscillatoryIntegrand`, and `oscillatoryIntegral_dim_one_half_sq`),
  holomorphic critical points (`IsHolomorphicCriticalPoint`, `complexHessian`,
  `IsNondegenerateHolomorphicSaddle`), `saddleGaussianTerm`, `leadingSaddleApprox`,
  `steepestDescentManifold` ($\mathcal{J}_j(\theta)$), `steepestAscentManifold`
  ($\mathcal{K}_j(\theta)$), Borel transform map (`borelValue`, `borelRealDomain`), `singulant`,
  `borelEdgeSlope`, `IsClosedSouthEast`, and `IsStrictSouthEast`.
- **`Papers.arxiv_2606_28271.ThimbleFlow`** (`ThimbleFlow.lean`): Cauchy--Riemann gradient
  relations (`gradient_rotatedActionIm_eq`, `inner_gradient_rotatedActionIm_rotatedActionRe`),
  conservation of $H_\theta$ and strict Lyapunov descent of $h_\theta$ on thimbles, horizontal
  Borel rays (`rotatedBorelValue_mem_rightRay_of_mem_steepestDescent`), green-region bounds
  (`borelGreenRegion_of_bounded_below`, `ascent_inter_realLocus_eq_empty_of_borelValue_re_neg`,
  `ascent_inter_realLocus_eq_empty_of_borelValue_im_gt`), Schwarz-symmetric $\mathbb{R}^d$-invariance
  and strict real-minimum dual-thimble intersections at $\theta = \pi / 2$
  (`steepestAscent_pi_div_two_inter_realLocus_eq_empty`,
  `steepestAscent_pi_div_two_inter_realLocus_of_strictLocalMin`,
  `steepestAscent_pi_div_two_inter_realLocus_of_strictMin`,
  `schwarzSymmetric_steepestAscent_pi_div_two_witness`,
  `mem_realLocus_along_flow_pi_div_two_Ici_witness`), and exact 1D/2D complex Gaussian saddle
  integrals (`oscillatoryGaussianIntegral_dim_one`, `oscillatoryGaussianIntegral_dim_two`,
  `oscillatoryGaussianIntegral_dim_two_witness`).
- **`Papers.arxiv_2606_28271.ResurgenceBorel`** (`ResurgenceBorel.lean`): Generalized
  $\beta$-shifted Borel transform (`genBorelTransform`), Borel pushforward measures with explicit
  integrability and Gaussian-regulated limits (`borelPushforwardMeasure`,
  `borelPushforwardRegulatedMeasure`, `oscillatoryIntegral_eq_integral_borelPushforward`,
  `rotatedOscillatoryIntegral_eq_integral_borelPushforward`,
  `euclideanOscillatoryIntegral_eq_integral_borelPushforward`,
  `setIntegral_oscillatory_eq_integral_borelPushforwardDomain`), Borel--Laplace resummation
  (`borelLaplaceIntegral`, `summable_and_borelLaplaceIntegral_genBorelTransform`),
  Riemann--Liouville half-derivative bridge (`riemannLiouvilleDeriv_half_halfShiftedBorelTransform`),
  1D Borel coordinate Jacobian (`borelJacobian1D`, `deriv_borelCoord_mul_borelJacobian1D`,
  `jacobian_printed_sign_mul_deriv_eq_neg_one`), quadratic branch-sheet sign flip
  (`borelJacobian1D_quadratic_pos_eq_neg`), resurgence factorial algebra
  (`resurgence_factorial_factor`), Eq. (38) conformal branch unfolding
  $t(s) = F + e^{i \pi} F (s - 1)^2$ (`conformalPoleMap`, `darbouxHalfBorel`,
  `conformalRegularizedBorel`, `conformalPade_stokesConstant_tendsto`,
  `conformalPade_stokesConstant_eq`), diagonal Padé uniqueness and rational-model extraction
  (`IsDiagonalPade`, `isDiagonalPade_mul_eq`, `conformalPade_exact_rational_stokesConstant_eq`,
  `conformalPade_exact_rational_stokesConstant_witness`),
  and thimble reorientation invariance (`reorient_transseries_term_invariant`,
  `reorient_stokes_jump_equivariant`).
- **`Papers.arxiv_2606_28271.PadeAndResurgenceAsymptotics`** (`PadeAndResurgenceAsymptotics.lean`):
  General $[M/N]$ row Padé approximants and uniqueness (`IsRowPade`, `isRowPade_diagonal_iff`,
  `isRowPade_mul_eq`), explicit $[M/1]$ Montessus de Ballore pole, residue, and punctured-disk
  convergence (`montessusPadeDenom`, `montessusPadeNumer`, `isRowPade_montessus`,
  `montessus_simple_pole_one_pade_convergence`), transcendental conformal Padé Stokes-constant
  extraction (`conformalRegularizedBorel_eq_simplePole_plus_analytic`,
  `conformalPade_transcendental_stokesConstant_tendsto`, `conformalPade_transcendental_witness`),
  first-principles fold ($A_2$) Stokes constant calculation $K_{+-} = 1$ via Stirling
  asymptotics (`foldTransseriesIntegralCoeff_airy_stokesConstant`), and non-collapse Borel
  pushforward witnesses (`borelPushforward_euclidean_half_sq_witness`,
  `borelPushforwardDomain_oscillatory_unitInterval_witness`).
- **`Papers.arxiv_2606_28271.SouthEastRule`** (`SouthEastRule.lean`): Strict South-East partial
  order and open-quarter Stokes characterization (`exp_mem_stokesLine_open_quarter_iff`), Stokes
  edge jumps (`stokesEdgeJump`, `stokesEdgeJump_comm`), higher-order Stokes collinearity
  (`collinear_higherOrderStokesLine_of_same_borelEdgeSlope`), discrete algorithm `southEastRule`,
  homotopy evolution equivalence (`homotopy_evolution_eq_southEastRule`), green-region invariants
  and Schwarz-symmetric ascent seed bridge (`southEastRule_eq_n₀_of_re_nonpos`,
  `southEastRule_eq_zero_of_im_ge`, `southEastRule_of_schwarzSymmetric_ascent_support`),
  closed-quadrant counterexample (`stokesEdgeJump_closedSouthEast_corrupts_real_saddle`),
  eight-saddle Borel-plane configuration (`southEastRule_eight_saddle_configuration`,
  `exists_eight_saddle_configuration`), and dominated-convergence regulator reduction
  (`tendsto_rotatedOscillatoryIntegral_regulated`,
  `tendsto_rotatedOscillatoryIntegral_regulated_witness`, `southEastRule_sum_aux_eq`).
- **`Papers.arxiv_2606_28271.CatastropheSeriesAndWick`** (`CatastropheSeriesAndWick.lean`):
  Appendix A.1 1D catastrophe phases ($A_2$--$A_5$), critical-point Taylor expansions, complex
  Fresnel moments (`integral_cexp_half_I_mul_sq_pow`), general-$m$ integrability and closed-form
  transseries coefficients (`cuspTransseriesIntegralCoeff_eq_of_im_pos`,
  `swallowtailTransseriesIntegralCoeff_eq_of_im_pos`, `butterflyTransseriesIntegralCoeff_eq_of_im_pos`),
  Section VII particle Lagrangian action and Euler--Lagrange repair
  (`isActionStationary_particleLagrangian_iff`,
  `eulerLagrange_printed_second_deriv_counterexample`), smooth Wick rotation
  (`wickRotatedExpAction_pi_div_two`, `euclideanParticleAction_doubleWell_nonneg` on
  `TauCeti.doubleWell`), cubic Wick-rotation divergence (`not_integrable_rotated_cubic_phase`),
  and exact analytic quartic integral continuation (`integral_cexp_neg_mul_pow_four`,
  `tendsto_integral_cexp_I_mul_exp_I_mul_pow_four`).
- **`Papers.arxiv_2606_28271.UmbilicCatastrophes`** (`UmbilicCatastrophes.lean`): Appendix A.2
  2D umbilic catastrophe phases ($D_4^-$, $D_4^+$, $D_5$), holomorphic critical-point equations,
  complex Hessians and determinants, critical-point Taylor expansions, 2D Gaussian moments and Wick
  recurrences (`gaussian2DMoment`, `gaussian2DMoment_succ_left`, `gaussian2DMoment_succ_right`),
  2D odd-power vanishing (`integral_quadratic_gaussian_mul_odd_eq_zero`), and general-$m$
  integrability and parity-reduced umbilic transseries coefficients
  (`ellipticUmbilicTransseriesIntegralCoeff_eq_sum`,
  `hyperbolicUmbilicTransseriesIntegralCoeff_eq_sum`,
  `parabolicUmbilicTransseriesIntegralCoeff_eq_sum`).
- **`Papers.arxiv_2606_28271.PearceyContour`** (`PearceyContour.lean`): Sectoral Cauchy contour
  deformation to the convergent ray $e^{i\pi/8} \mathbb{R}$ and dominated-convergence limits for
  the Pearcey phase (`tendsto_pearcey_rotated_eq_zero_of_im_pos`,
  `tendsto_rotated_pearcey_eq_oscillatoryIntegral`).
- **`Papers.arxiv_2606_28271.PearceyAndAiryExamples`** (`PearceyAndAiryExamples.lean`):
  Analytically continued Pearcey integral (`pearceyIntegral`, `pearceyIntegral_zero_zero_ne_zero`,
  `pearceyIntegral_eq_rotatedPearceyIntegral_zero`, `pearceyIntegral_ofReal_eq_oscillatoryIntegral`,
  `integrable_rotatedPearceyIntegrand`), $(y=0, z=1)$ exact roots, `southEastRule_pearceyZeroOne`,
  and `southEastRule_pearceyZeroOne_of_ascent_support`,
  caption counterexamples (`figPearcey_caption_irrelevance_counterexample`,
  `figPearcey_rotate_stokes_angle_counterexample`),
  complex-exponent Pearcey divergence, critical-point Borel geometry, and relevance
  (`not_integrable_pearceyPhase_complex_real_axis`,
  `exists_pearceyComplex_critical_points_and_borel_geometry`,
  `southEastRule_pearceyComplex_of_left_zero`), unbounded Airy integral
  (`airyPhase_zero_not_integrable_and_tendsto_airyAi`), and $u^4 / L$-regulated Airy auxiliary
  saddle asymptotics (`regulatedAiryAux_borelValue_asymptotics`, `southEastRule_regulatedAiry`).
- **`Papers.arxiv_2606_28271.PearceyThimbleDecomposition`** (`PearceyThimbleDecomposition.lean`):
  Unconditional 1D ODE Picard--Lefschetz thimble decomposition for Pearcey $(0, 1)$ at
  $\theta = \pi / 2$ (`pearceyZeroOne_real_strictGlobalMin`,
  `pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus`,
  `pearceyZeroOne_steepestDescent_pi_div_two_eq_realLocus`) and unconditional geometric-seed
  South-East rule theorem (`southEastRule_pearceyZeroOne_unconditional`).
- **`Papers.arxiv_2606_28271.CuspAndLensExamples`** (`CuspAndLensExamples.lean`): Cusp ($A_3$)
  fold caustic characterization (`cuspFoldCaustic`, `cuspFoldCaustic_iff_exists_degenerate_saddle`),
  Stokes curves (`cuspStokesCurve`), Regions 1--3 saddle transitions
  (`cusp_region2_vs_region3_southEast_flip`, `cusp_region1_three_real_saddles`,
  `cusp_single_real_root_and_conjugate_pair_of_pos`, `cusp_one_zero_real_root_and_conjugate_pair`),
  and Region 3 non-global-minimum irrelevance counterexample
  (`southEastRule_cusp_region3_global_min_counterexample`,
  `exists_cusp_region3_global_min_counterexample`).
- **`Papers.arxiv_2606_28271.RootLocalization`** (`RootLocalization.lean`): Holomorphic closed-ball
  contraction and uniqueness bounds (`exists_unique_root_closedBall_and_bounds`), 1D IVT real-root
  localization and monotonicity uniqueness (`exists_real_root_Ioo_of_mul_neg`,
  `exists_unique_real_root_Ioo_of_strictMonoOn`, `exists_unique_real_root_Ioo_of_strictAntiOn`),
  and Ferrari depressed quartic factorization helpers (`depressedQuartic_eq_zero_iff`).
- **`Papers.arxiv_2606_28271.DoubleLorentzianExamples`** (`DoubleLorentzianExamples.lean`):
  1D double-Lorentzian time-delay calculus (`doubleLorentzianDelay`,
  `doubleLorentzianDelay_deriv_eq_zero_iff`), pole non-differentiability, simple-root nondegeneracy,
  conjugation symmetry, degree-9 Taylor contraction bounds, and three real saddles at $y = 1/10$
  (`exists_three_real_saddles_doubleLorentzian_tenth`).
- **`Papers.arxiv_2606_28271.DoubleLorentzianNineSaddles`** (`DoubleLorentzianNineSaddles.lean`):
  Exhaustive 9-saddle critical-point localization and Borel geometry at $y = 1/10$
  (`exists_doubleLorentzian_nine_critical_points_tenth`), nine-saddle Kirchhoff--Fresnel
  `southEastRule` (`southEastRule_doubleLorentzian_nine_saddles`,
  `exists_doubleLorentzian_nine_saddles`), and 2D gravitational lens phase critical, real Fermat,
  and Hessian determinant characterizations (`lens2DPhase`, `isHolomorphicCriticalPoint_lens2DPhase_iff`,
  `lens2DPhase_real_fermat_eq_iff`, `lens2DPhase_hessianDet`).
- **`Papers.arxiv_2606_28271.SwallowtailAndUmbilic`** (`SwallowtailAndUmbilic.lean`):
  Swallowtail ($A_4$) fold caustic (`swallowtailFoldCaustic_iff_exists_degenerate_saddle`), real
  unboundedness and naive rotation divergence (`not_integrable_rotated_catastropheA4Real`),
  $u^6 / L$ regulation (`integrable_rotated_regulatedSwallowtailReal`,
  `exists_regulatedSwallowtail_aux_minimum`), Regions 1--5 `southEastRule` theorems
  (`southEastRule_swallowtail_region1` through `southEastRule_swallowtail_region5`,
  `exists_swallowtail_all_regions_configurations`), and concrete rational parameter realizations
  across Regions 1--5 (`exists_swallowtail_concrete_phase_saddles`).
- **`Papers.arxiv_2606_28271.HyperbolicBerryHowls`** (`HyperbolicBerryHowls.lean`):
  Berry--Howls 2D-to-1D Fubini--Gaussian integral reduction (`integral_cexp_hyperbolic_2d_to_1d_fubini`,
  `hyperbolic_berryHowls_1d_reduction_integrand`), 2-to-1 critical symmetry of $D_4^+$
  (`hyperbolic1DBerryHowls_critical_iff_catastropheD4Plus`, `hyperbolic1DBerryHowls_ray_pi_div_twelve_re`),
  and per-region $z = 1$ Ferrari root bounds (`hyperbolicPade_zOne_region1_critical_points_borel`
  through `hyperbolicPade_zOne_region4_critical_points_borel`).
- **`Papers.arxiv_2606_28271.HyperbolicUmbilicExamples`** (`HyperbolicUmbilicExamples.lean`):
  Hyperbolic umbilic ($D_4^+$) fold caustic (`hyperbolicFoldCaustic_iff_exists_degenerate_saddle`),
  real unboundedness (`not_bddBelow_range_catastropheD4PlusReal`,
  `not_integrable_rotated_catastropheD4PlusReal`), quartic $(u^4 + v^4) / L$ regulation
  (`integrable_rotated_regulatedHyperbolicReal`, `exists_regulatedHyperbolic_aux_minimum`),
  higher-order Stokes collinearity (`hyperbolic_collinear_higherOrderStokes`), Regions 1--4
  relevance theorems (`southEastRule_hyperbolic_region1` through
  `southEastRule_hyperbolic_region4`, `exists_hyperbolic_all_regions_configurations`), and
  exhaustive $z = 1$ complex critical-point Borel witnesses (`hyperbolicPade_zOne_real_critical_points`,
  `hyperbolicPade_zOne_all_critical_points_borel`).
