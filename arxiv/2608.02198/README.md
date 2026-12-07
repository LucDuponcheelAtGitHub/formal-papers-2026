# Balance between Degenerate Elliptic Operators and Coercive Hamiltonians (`arXiv:2608.02198v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Balance between degenerate elliptic operators and coercive Hamiltonians*
by Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii (`arXiv:2608.02198v2`).

## Formalization Notes

Source: Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians*
(`arXiv:2608.02198v2`, compiled source `BirGalIsh2026v14.tex`).

All three items below are minor, repairable discrepancies; all downstream results in the paper
remain unaffected and are proved in full.

### 1. Missing $N \ge 2$ hypothesis in Example 2.6

- **Location**: Example 2.6 (`BirGalIsh2026v14.tex:643-649`, `arXiv:2608.02198v2`).
- **Note**: The example asserts that $u(x) = (\log |x|)^{-1}$ (with $u(0) = 0$) is
  superharmonic in $B_1 \subseteq \mathbb{R}^N$, citing
  $$-\Delta u(x) = \frac{1}{r^2 \log^2 r}\left(N - 2 - \frac{2}{\log r}\right) > 0 \quad (x \in B_1 \setminus \{0\}).$$
  For $N = 1$ and $r \in (0, e^{-2})$, $\log r < -2$, so $N - 2 - \frac{2}{\log r} = -1 - \frac{2}{\log r} < 0$
  and $-\Delta u(x) < 0$. Hence $u$ is not superharmonic in $B_1$ when $N = 1$.
- **Counterexample**:
  `Papers.arxiv_2608_02198.not_superharmonic_oneDim_example` (`Papers/arxiv_2608_02198/Regularity.lean`).
- **Formalization**: Assuming $N \ge 2$, $N - 2 - \frac{2}{\log r} > 0$ on $(0, 1)$, so $u$ is
  superharmonic on $B_1$ and fails to be $\alpha$-Hölder continuous at $0$ for every $\alpha > 0$,
  proved as `Papers.arxiv_2608_02198.superharmonic_nonHolder_example`
  (`Papers/arxiv_2608_02198/Regularity.lean`).

### 2. Boundary $C^2(\overline{B_R})$ regularity at $r = R$ in Proposition 3.4

- **Location**: Proposition 3.4 (`BirGalIsh2026v14.tex:1913-1929`, `arXiv:2608.02198v2`).
- **Note**: The lower-bound hypothesis in Proposition 3.4 assumes
  $$-\frac{p - 1}{(p r)^{p/(p-1)}} < f(r) \quad \text{for } r \in (0, R),$$
  on the open interval $(0, R)$, while the conclusion asserts a radial solution
  $u \in C^2(\overline{B_R})$ and the proof (`BirGalIsh2026v14.tex:1931`) applies the strict
  inequality on the half-closed interval $(0, R]$. When $1 < i < N$ (i.e. $N \ge 3$ and
  $0 < i < N - 1$ in $0$-based indexing) and $f(r) \equiv -\frac{p - 1}{(p R)^{p/(p-1)}}$ attains
  equality at $r = R$, every hypothesis of Proposition 3.4(a) holds on $(0, R)$, yet no radial
  $u \in C^2(\overline{B_R})$ can solve $-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ on $B_R$ (since
  differentiating $-s(r)/r + s(r)^p = f(R)$ at $r = R$ where $p s(R)^{p-1} = 1/R$ forces
  $s(R)/R^2 = 0$, contradicting $s(R) = (p R)^{-1/(p-1)} > 0$).
- **Counterexample**:
  `Papers.arxiv_2608_02198.not_exists_radial_C2_closed_of_open_strict_bound`
  (`Papers/arxiv_2608_02198/Witnesses.lean`).
- **Adjusted formulations**:
  1. Under the open-interval hypothesis on $(0, R)$, a radial solution exists in
     $C^2(B_R) \cap C^1(\overline{B_R})$ (and Lipschitz on $\overline{B_R}$), proved as
     `Papers.arxiv_2608_02198.exists_radial_C2_open_C1_closed_subtop`
     (`Papers/arxiv_2608_02198/RadialExistence.lean`).
  2. Under the closed-endpoint hypothesis on $(0, R]$, a radial solution exists in
     $C^2(\overline{B_R})$, proved as `Papers.arxiv_2608_02198.exists_radial_C2_closed_subtop`
     (`Papers/arxiv_2608_02198/RadialExistence.lean`).

### 3. Typographical condition `a_1 = 0` in Remark 3.6(b')

- **Location**: Remark 3.6(b') (`BirGalIsh2026v14.tex:2048-2049`, `arXiv:2608.02198v2`).
- **Note**: Item `(a')` treats $a_1 = 0$, and item `(b')` prints `if $a_1=0$` a second time
  where `if $a_1>0$` is intended (matching parts (a) and (b)–(c) of Proposition 3.4).
- **Formalization**: Formalized for all nonnegative $a_1 \ge 0$ (covering the intended $a_1 > 0$,
  with closed-endpoint strict inequality as in Note 2) in
  `Papers.arxiv_2608_02198.exists_radial_C2_closed_weightedSubTop`
  (`Papers/arxiv_2608_02198/RadialTopExistence.lean`).

## Source & Attribution

- **Title**: *Balance between degenerate elliptic operators and coercive Hamiltonians*
- **Author(s)**: Isabeau Birindelli, Giulio Galise, Hitoshi Ishii
- **Copyright**: Copyright © 2026 Isabeau Birindelli, Giulio Galise, Hitoshi Ishii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02198 (`arXiv:2608.02198v2`); arXiv math.AP (2026), compiled source `BirGalIsh2026v14.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all compiled theorems, propositions, corollaries, examples, and
mathematical remarks in `BirGalIsh2026v14.tex` on canonical `EuclideanSpace ℝ (Fin N)` carriers
using the viscosity solution, Crandall–Ishii comparison, Perron method, ordered Hessian
eigenvalue, and $C^2$ tubular distance infrastructure in `PaperLib`.

Every statement is proved without `sorry` using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Three minor repairable discrepancies in the source preprint (Example 2.6 for
$N = 1$, Proposition 3.4(a) boundary $C^2(\overline{B_R})$ regularity at $r = R$, and a
typographical `a_1 = 0` for `a_1 > 0` in Remark 3.6(b')) are documented with verified
counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2608_02198/Defs.lean`: Core operators (`eigVal`, `eigOp`, `scaledEigOp`,
  `generalOp`, `weightedSubTopOp`), admissibility conditions `(F0)–(F2)`, Dirichlet and boundary
  blow-up formulations, interior sphere condition, radial constants (`radialGammaMin`,
  `integralConst`, `ergodicThreshold`, `blowUpExp`, `blowUpRateFn`, `blowUpRateConst`), and
  comparison/Perron wrappers.
- `Papers/arxiv_2608_02198/Regularity.lean`: Interior Lipschitz regularity for radial subsolutions
  (Proposition 2.1, Remark 2.2) and top-eigenvalue supersolutions (Proposition 2.3, Remark 2.4),
  non-Hölder counterexamples (Examples 2.5 and 2.6, including the $N = 1$ formalization note witness), and
  the superquadratic ($p > 2$) subsolution Hölder estimate.
- `Papers/arxiv_2608_02198/LipschitzSolutions.lean`: Ishii–Lions blow-up cutoff and interior
  Lipschitz estimates for general admissible operators (Proposition 2.7, Remark 2.8) and ball
  rescaling.
- `Papers/arxiv_2608_02198/RadialExistence.lean`: Necessary conditions for radial and general
  sub-top subsolutions (Proposition 3.1, Remarks 3.2 and 3.3), classical radial $C^2$ existence
  for $i < N$ (Proposition 3.4 in sharp open- and closed-interval forms, Remark 3.5), and
  constant-forcing Dirichlet ball existence.
- `Papers/arxiv_2608_02198/RadialTopExistence.lean`: Weighted sub-top extension (Remark 3.6) and
  classical radial $C^2$ existence for the top eigenvalue operator $-\lambda_N(D^2 u) + |Du|^p =
  f(|x|)$ (Proposition 3.7) and its Dirichlet ball corollary.
- `Papers/arxiv_2608_02198/RadialEquivalence.lean`: PDE–ODE viscosity equivalence for radial
  subsolutions, supersolutions, and solutions (Proposition 3.8 and the Appendix Remark for general
  rotation-invariant spectral operators).
- `Papers/arxiv_2608_02198/SubTopEigenvalue.lean`: Nonexistence of boundary blow-up subsolutions
  for $i < N$ (Theorem 1.1, Remark 4.1), blow-down analysis (Remark 4.2), critical threshold
  equivalence on balls (Proposition 1.2), and Dirichlet existence on uniformly convex domains
  (Proposition 4.3).
- `Papers/arxiv_2608_02198/TopEigenvalueRadial.lean`: Explicit radial $C^2$ boundary blow-up
  solutions on balls for $-\lambda_N(D^2 u) + |Du|^p = -C$ (Proposition 5.1) and $C^2$ boundary
  collar barriers on bounded $C^2$ domains (Proposition 5.13).
- `Papers/arxiv_2608_02198/TopEigenvalueDirichlet.lean`: Damped Dirichlet existence and uniqueness
  on bounded $C^2$ domains (Proposition 5.12), Arzelà–Ascoli vanishing-discount compactness, and
  uniformly convex Dirichlet problems for $\gamma > 0$ and $\gamma = 0$ (Proposition 5.16,
  Remark 5.17, Corollary 5.18).
- `Papers/arxiv_2608_02198/BlowUpRate.lean`: Boundary-approach filter (`boundaryFilter`),
  asymptotic weight (`blowUpWeight`), and monotonicity/inversion of $h_\gamma$ (`blowUpRateConst`).
- `Papers/arxiv_2608_02198/BlowUpBehavior.lean`: Exact boundary blow-up asymptotics
  (Proposition 5.8), damped extension ($\alpha \ge 0$), and boundary ratio-one limit.
- `Papers/arxiv_2608_02198/TopEigenvalueExplosive.lean`: Existence, quantitative two-sided blow-up
  bounds, and uniqueness for damped explosive solutions (Propositions 5.14 and 5.15).
- `Papers/arxiv_2608_02198/ErgodicDichotomy.lean`: Vanishing-discount ergodic dichotomy in bounded
  and unbounded regimes (Theorems 5.2 and 5.4), existence and uniqueness of the ergodic constant
  and its variational characterization $\mu_N^*(\Omega, f)$ (Theorem 5.7), and explicit ball
  bounds (Remark 5.6).
- `Papers/arxiv_2608_02198/ErgodicThreshold.lean`: Generalized ergodic thresholds
  $\mu_i^*(\Omega, f)$ (Remark 5.9), Alex Gu sharp lower bound (Remark 5.10), and one-dimensional
  strip upper bound (Remark 5.11).
- `Papers/arxiv_2608_02198/Witnesses.lean`: Proposition 3.4(a) boundary-regularity formalization note
  counterexample and joint non-vacuity witnesses for headline theorems on
  $B_1(0) \subseteq \mathbb{R}^2$.

### Reusable `PaperLib` Modules

- `PaperLib.Analysis.EllipticPDE.TubularProjection`: $C^2$ domains, boundary collars, inward
  unit normals, and local tubular diffeomorphisms.
- `PaperLib.Analysis.EllipticPDE.C2DistanceFunction`: $C^2$ regularity of the boundary distance
  function on a collar and chain-rule formulas for $\psi \circ d$.
- `PaperLib.Analysis.Viscosity.OrderedEigenvalue`: Ordered eigenvalues of symmetric linear
  operators, rank-one perturbations, radial Hessians, and monotonicity.
- `PaperLib.Analysis.Viscosity.EllipticComparison`: Semijet equivalence, stability under
  locally uniform convergence, Crandall–Ishii lemma, and comparison principles.
- `PaperLib.Analysis.Viscosity.Perron`: Perron's method and Dirichlet existence/uniqueness for
  proper degenerate elliptic equations.

## Statement Correspondence

| Source Item (`BirGalIsh2026v14.tex`) | Lean Declaration(s) in `Papers.arxiv_2608_02198` |
| --- | --- |
| Theorem 1.1 (`noblowupint`, L262) | `no_blowUp_subsolution_subtop`, `no_radial_blowUp_subsolution_subtop` |
| Proposition 1.2 (`DPvsDP0`, L292) | `dirichlet_ball_const_neg_equiv`, `unique_dirichlet_ball_const_neg_zero` |
| Proposition 2.1 (`prop2regularity`, L376) | `radial_subsolution_locallyLipschitz`, `radial_subsolution_lipschitzOn_of_margin` |
| Remark 2.2 (`convexity`, L427) | `semiconvex_of_subsolution_lambda1`, `locallyLipschitzOn_of_subsolution_lambda1`, `nonHolder_subsolution_counterexample` |
| Proposition 2.3 (`prop4regularity`, L502) | `supersolution_lambdaN_locallyLipschitz`, `supersolution_lambdaN_scaled_locallyLipschitz` |
| Remark 2.4 (`3lug26eq1`, L606) | `subsolution_lambda1_scaled_locallyLipschitz` |
| Example 2.5 (`ex1`, L618) | `supersolution_lambdaN_nonHolder_superquadratic` |
| Example 2.6 (L643) | `superharmonic_nonHolder_example` ($N \ge 2$), `not_superharmonic_oneDim_example` ($N = 1$ formalization note) |
| Proposition 2.7 (`prop1regularity`, L681) | `solution_lipschitz_estimate` |
| Remark 2.8 (L696) | `solution_lipschitz_estimate_general`, `solution_local_equiLipschitz_ball` |
| Proposition 3.1 (`4marprop1`, L1831) | `necessary_cond_radial_subsolution` |
| Remark 3.2 (L1880) | `no_subsolution_const_neg_of_gt_threshold` |
| Remark 3.3 (`12mareq1`, L1885) | `necessary_cond_weightedSubTop_subsolution` |
| Proposition 3.4 (`4marprop2`, L1913) | `exists_radial_C2_open_C1_closed_subtop`, `exists_radial_C2_closed_subtop`, `not_exists_radial_C2_closed_of_open_strict_bound` |
| Remark 3.5 (L2030) | `exists_classical_subsolution_continuous`, `exists_classical_supersolution_quad` |
| Remark 3.6 (L2039) | `exists_radial_C2_closed_weightedSubTop` |
| Proposition 3.7 (`propLN`, L2055) | `exists_radial_C2_solution_lambdaN`, `exists_radial_dirichlet_ball_lambdaN_const_neg` |
| Proposition 3.8 (`eqv-rad-gen`, L2156) | `isSubsolutionOn_radial_iff`, `isSupersolutionOn_radial_iff`, `isSolutionOn_radial_iff` |
| Remark 4.1 (L2378) | `radial_subsolution_eikonal_lipschitz`, `no_radial_blowUp_subsolution_subtop` |
| Remark 4.2 (`28lug26eq1`, L2383) | `no_blowDown_subsolution_lambda1`, `exists_blowDown_solution_puncturedBall` |
| Proposition 4.3 (`suffcondDP`, L2441) | `existsUnique_dirichlet_subtop_uniformConvex` |
| Proposition 5.1 (`proErgRad`, L2485) | `exists_radial_blowUp_lambdaN_ball`, `exists_radial_blowUp_lambdaN_ball_center` |
| Theorem 5.2 (`propergodic1`, L2550) | `ergodic_dichotomy_bounded`, `ergodic_dichotomy_of_bounded_subseq` |
| Theorem 5.4 (`prop2erg`, L2608) | `ergodic_dichotomy_unbounded` |
| Remark 5.6 (`rem-mu*`, L2708) | `ergodicThreshold_bddBelow_and_nonempty`, `ergodicThreshold_le_of_contDiffOn`, `ergodicThreshold_ge_of_ball_subset` |
| Theorem 5.7 (`proergconst`, L2757) | `exists_ergodic_pair`, `unique_ergodic_const`, `ergodic_const_eq_ergodicThreshold`, `ergodicThreshold_bounds_of_balls` |
| Proposition 5.8 (`boundbeh`, L2788) | `blowUp_subsolution_upper_bound`, `blowUp_supersolution_lower_bound`, `blowUp_solution_tendsto_rateConst`, `blowUp_solutions_tendsto_ratio_one` |
| Remark 5.9 (`mui`, L2970) | `ergodicThreshold_antitone_index`, `ergodicThreshold_le_of_contDiffOn_index`, `ergodicThreshold_le_quad_ball`, `no_ergodic_blowUp_subtop`, `quad_const_lt_integralConst_pow` |
| Remark 5.10 (`rem-ag`, L3022) | `agBeta`, `ergodicThreshold_ge_neg_agBeta`, `agBeta_lt_ball_bound` |
| Remark 5.11 (`rem-strip`, L3063) | `openStrip`, `ergodicThreshold_le_strip` |
| Proposition 5.12 (`DirN`, L3135) | `existsUnique_dirichlet_lambdaN_damped`, `existsUnique_dirichlet_lambdaN_damped_const_bdry` |
| Proposition 5.13 (`Nbarriers`, L3149) | `exists_lambdaN_boundary_barriers` |
| Proposition 5.14 (`DirNinfty`, L3235) | `exists_blowUp_lambdaN_damped` |
| Proposition 5.15 (`DirNinftyUniq`, L3337) | `unique_blowUp_lambdaN_damped`, `existsUnique_blowUp_lambdaN_damped` |
| Proposition 5.16 (`DPl`, L3364) | `existsUnique_dirichlet_lambdaN_uniformConvex` |
| Remark 5.17 (L3376) | `subTopBallThreshold_lt_topBallThreshold` |
| Corollary 5.18 (`cor6lug26`, L3458) | `exists_dirichlet_lambdaN_zero_uniformConvex` |
| Appendix Remark (L3731) | `isSubsolutionOn_radial_iff_general`, `isSupersolutionOn_radial_iff_general`, `isSolutionOn_radial_iff_general` |
