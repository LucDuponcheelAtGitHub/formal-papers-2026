# Subgradient Gliding Method for Nonsmooth Convex Optimization (`arXiv:2602.14139`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhihan Zhu, Yanhao Zhang, and Yong Xia, *"Subgradient Gliding Method for
Nonsmooth Convex Optimization"* (`arXiv:2602.14139v1`, dated `2026-02-15` in
`SOURCE_LICENSE.txt`, compiled source
`Subgradient_Gliding.tex`).

## Source & Attribution

- **Title**: *Subgradient Gliding Method for Nonsmooth Convex Optimization*
- **Author(s)**: Zhihan Zhu, Yanhao Zhang, Yong Xia
- **Copyright**: Copyright © 2026 Zhihan Zhu, Yanhao Zhang, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14139 (`arXiv:2602.14139v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations live strictly in `namespace Papers.arxiv_2602_14139` and are proved **entirely
under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero `sorry`, and zero imported conjectures or external megatheorems.

- **Boundary initialization in Theorem 5.1**: Theorem 5.1 (`Subgradient_Gliding.tex:944-946`)
  literally states `x₁ ∈ X` instead of `x₁ ∈ int(X)`. A counterexample on `[0, 1]` is proved under
  standard Lean axioms in `Papers.arxiv_2602_14139.thm5_boundary_counterexample`, and the
  repaired statement (`x₁ ∈ interior X`) is proved in `thm5_case1`--`thm5_case3` and
  `thm5_stoch_gliding_design`. See [Formalization Notes](#formalization-notes) for full details.
- **Notational note in Theorem 5.2(3)**: In the Case (3) display of Theorem 5.2
  (`Subgradient_Gliding.tex:1043`), the inequality prints `\|g_s\|` where the preceding proof
  (`lines 1072-1082`) and Theorem 5.1(3) use the stochastic subgradient estimate `\|\tilde{g}_s\|`;
  `cor_joint_design1_case3` formalizes the bound on the stochastic sequence `g s ω`.
- **Non-theorem sections**: Section 6 (`Experiments`, `lines 1130-1486`, numerical simulations and
  plots on Examples 1--3) and Section 8 (`Conclusions`, `lines 1652-1669`, narrative summary and
  future directions) contain no mathematical theorems, lemmas, or corollaries and are not formalized
  as numerical benchmarks. The mathematical subdifferential, non-Lipschitz, and geometric convergence
  properties of Examples 1--3 used in Section 6 are proved in `Examples.lean`, `PSGFailure.lean`,
  and `Example2Convergence.lean`.

## Module Map

- [`Papers/arxiv_2602_14139.lean`](Papers/arxiv_2602_14139/): Root umbrella re-exporting all six
  formalization modules.
- [`Defs.lean`](Papers/arxiv_2602_14139/Defs.lean): Core SGM definitions and Section 1 preliminaries:
  - Gliding update `subgradGlidingStep`, finite- and infinite-horizon trajectories
    `IsSubgradGlidingTraj`, `IsInfSubgradGlidingTraj`, and weighted ergodic average
    `glidingErgodicAvg`.
  - Step-size families `constSubgradStep` (Eq. (1)), `timeVaryingSubgradStep`
    (Eq. (2)), `normSubgradStep` (Eq. (4)), `adaptiveSubgradG` and
    `adaptiveSubgradStep` (Eqs. (7) and (6)), `psgStronglyConvexStep`
    (Eq. (9)), and ergodic weights `ergodicWeightK` (Eq. (22)).
  - Design conditions `ConditionC1`, `ConditionC2`, `ConditionC2Plus`, and `ConditionC3`.
  - Elementary sum bounds `sum_Icc_inv_sqrt_le_two_sqrt`,
    `two_mul_sqrt_succ_sub_one_le_sum_Icc_inv_sqrt`, `sum_Icc_inv_le_one_add_log`, and
    `sum_Icc_two_mul_div_eq_one`.
  - Interior subdifferential existence (Theorem 1.1:
    `nonempty_subdiffOn_of_mem_interior` and `nonempty_subdifferential_of_mem_interior_ereal`) via
    `TauCeti.nonempty_subdifferential_of_mem_interior`, and the strongly convex constrained
    subdifferential inequality `strongConvexOn_subdiffOn_ineq`.
- [`Examples.lean`](Papers/arxiv_2602_14139/Examples.lean): Illustrative boundary-subdifferential examples from Section 1.2:
  - Example 1: `example1Set`, `example1Fun`, `example1Grad`, convexity
    (`example1Fun_convexOn`), interior singleton subdifferential (`example1_subdiffOn_eq_singleton`),
    and empty boundary subdifferential (`example1_subdiffOn_boundary_empty`,
    `example1_hilbertSubdiff_boundary_empty`).
  - Example 2: `example2Set`, `example2FunEReal`, `example2Fun`, `example2Grad`,
    epigraph convexity (`example2FunEReal_convex_epigraph`), convexity on `example2Set`
    (`example2Fun_convexOn`), empty boundary extended-real subdifferential
    (`example2_erealSubdifferential_boundary_empty`), non-existence of any convex extension on the
    boundary (`example2_not_exists_convexOn_extension`), interior gradient formula
    (`example2_erealSubdifferential_eq_singleton`, `example2_subdiffOn_interior_eq_singleton`), and
    failure of Lipschitz continuity on sublevel sets (`example2_not_lipschitzOn_sublevel`,
    `example2_not_lipschitzOn_sublevel_interior`).
  - Example 3: `example3Set`, `example3Fun`, `example3Grad`, `(1/B)`-strong
    convexity (`example3Fun_strongConvexOn`), interior singleton subdifferential
    (`example3_subdiffOn_eq_singleton`), and empty boundary subdifferential
    (`example3_subdiffOn_boundary_empty`, `example3_hilbertSubdiff_boundary_empty`).
- [`PSGFailure.lean`](Papers/arxiv_2602_14139/PSGFailure.lean): Section 2 worst-case failure of the classical projected
  subgradient method (inspecting Figure `fig13.png`):
  - General boundary projection lemma `projSubgradStep_mem_frontier_of_notMem_interior`.
  - Theorem 2.1: one-step failure on Example 1 (`uniformEllipsoidProb`,
    `psgExample1FailSet`, `thm2_1_sector_prob_ge`, `thm2_1_one_step_psg_failure`,
    `thm2_1_tendsto_one`).
  - Theorem 2.2: one-step failure on Example 3 (`uniformCubeProb`,
    `psgExample3FailSet`, `thm2_2_prob_eq`, `thm2_2_one_step_psg_failure`, `thm2_2_tendsto_one`).
- [`Deterministic.lean`](Papers/arxiv_2602_14139/Deterministic.lean): Sections 3 and 4 deterministic SGM convergence:
  - Theorem 3.1 (Eq. (16)): `sgm_one_step_ineq`,
    `sgm_convex_weighted_sum`, `thm2_sgm_convex`, and best-iterate bounds
    `thm2_sgm_convex_best_tail`, `thm2_sgm_convex_best`.
  - Theorem 3.2 (Eqs. (23)–(26)):
    `thm3_case1_const`, `thm3_case2_timeVarying`, `thm3_case3_normStep`, `thm3_case4_adaptive`,
    combined `thm3_gliding_design`, constant-`β` sufficiency (`conditionC2Plus_const`,
    `conditionC1_const_gliding`), and joint non-vacuity `thm3_nonvacuity_witness`.
  - Corollary 3.1: specialization `β ≡ 1` to `Optimization.IsProjSubgradTraj`
    (`isSubgradGlidingTraj_const_one_iff`, `psg_special1_rates`) and interiority loss
    counterexample (`psg_special1_interior_counterexample`).
  - Theorem 3.3 (Eqs. (31)–(34)):
    `cor_joint_design_case1`--`cor_joint_design_case4`, `cor_joint_design`, tail and best-iterate
    bounds `cor_joint_design_case4_tail_weighted_sum`, `cor_joint_design_case4_tail_best`,
    `cor_joint_design_best`.
  - Theorem 4.1 (Eq. (38)): `thm4_sgm_strongly_convex`,
    `thm4_sgm_strongly_convex_best`.
  - Corollary 4.1: strongly convex PSG specialization `β ≡ 1`
    (`psg_special2_strongly_convex`) and interiority counterexample
    (`psg_special2_interior_counterexample`).
- [`Stochastic.lean`](Papers/arxiv_2602_14139/Stochastic.lean): Section 5 stochastic SGM convergence:
  - Unbiased stochastic trajectory `IsStochSubgradGlidingTraj` via `ProbabilityTheory.condExp`.
  - Boundary counterexample (`thm5_boundary_counterexample`) and repaired Theorem 5.1
    (Cases (1)–(3)):
    `stoch_sgm_weighted_sum`, `thm5_case1`--`thm5_case3`, `thm5_stoch_gliding_design` (Cases
    (2)--(3) hold for arbitrary `k : ℝ` and `a ≤ 1` directly from `(C1)`).
  - Theorem 5.2 (Cases (1)–(3)):
    `cor_joint_design1_case1`--`cor_joint_design1_case3`, `cor_joint_design1`.
  - Theorem 5.3: `thm6_strongly_convex_stoch` and
    nontrivial probability-space non-vacuity witness `stoch_sgm_nonvacuous_witness`.
- [`Example2Convergence.lean`](Papers/arxiv_2602_14139/Example2Convergence.lean): Section 7 convergence of SGM on
  non-Lipschitz Example 2 (inspecting Figures `fig17.png` and `fig19.png`):
  - Infinite-horizon extended-real trajectory `IsInfERealSubgradGlidingTraj`.
  - Lemma 7.1: `example2GradNorm_hasGradientAt`,
    `example2_subgrad_angle_eq`, `example2_neg_subgrad_descent`,
    `example2_neg_subgrad_normGrad_angle`, `example2_geometry`.
  - Section 7 Claim (`line 1579`): `example2_sgm_step_cone_invariance` and
    `example2_sgm_grad_norm_bounded_of_far`.
  - Theorem 7.1: `example2_sgm_convergence` and explicit
    joint non-vacuity witness `example2_sgm_nonvacuous_witness`.

## Formalization Notes

Formalization notes for Zhihan Zhu, Yanhao Zhang, and Yong Xia, *"Subgradient Gliding Method for
Nonsmooth Convex Optimization"* (`arXiv:2602.14139v1`, dated `2026-02-15` in
`SOURCE_LICENSE.txt`, compiled source
`Subgradient_Gliding.tex`).

### 1. Boundary initialization hypothesis in Theorem 5.1

- **Source location**: Theorem 5.1, `Subgradient_Gliding.tex:944-946` (`arXiv:2602.14139v1`).
- **Discrepancy**: The statement of Theorem 5.1 reads *"If the initial point $x_1 \in \mathcal{X}$,
  then all iterates $x_s \in \mathrm{int}(\mathcal{X})$"*, assuming only $x_1 \in \mathcal{X}$
  rather than $x_1 \in \mathrm{int}(\mathcal{X})$. Under the standing assumptions of the paper
  ($\mathcal{X}$ compact convex with $\mathrm{int}(\mathcal{X}) \neq \emptyset$, $f$ convex on
  $\mathcal{X}$), if $x_1$ lies on the boundary $\partial\mathcal{X}$, then:
  1. $x_1 \notin \mathrm{int}(\mathcal{X})$ immediately violates the conclusion $x_s \in
     \mathrm{int}(\mathcal{X})$ at $s = 1$;
  2. subsequent iterates $x_2, x_3, \dots$ need not enter $\mathrm{int}(\mathcal{X})$ either, for
     example when $z_2 = \Pi_{\mathcal{X}}(y_2) = x_1$ gives $x_2 = (1 - \beta_1)x_1 + \beta_1 x_1
     = x_1 \in \partial\mathcal{X}$; and
  3. a convex function on $\mathcal{X}$ need not admit any subgradient at boundary points of
     $\mathcal{X}$ (as illustrated by Examples 1–3 of the source paper itself).
  In contrast, all corresponding deterministic and stochastic results in the manuscript—Theorems 3.1,
  3.2, 3.3, 4.1, 5.2, 5.3, and 7.1—explicitly assume $x_1 \in \mathrm{int}(\mathcal{X})$.
- **Formalized counterexample**: `Papers.arxiv_2602_14139.thm5_boundary_counterexample` in
  `Papers/arxiv_2602_14139/Stochastic.lean` proves under standard Lean axioms that on the compact
  convex interval $X = [0, 1] \subset \mathbb{R}$ with $f(u) = u$, $x^* = 0$, $R = L = 1$, $t = 1$,
  $c = 1/2$, positive constant weight $w_0 = 1$, $\beta_s \equiv 1/2$, constant step size
  $\alpha_s = R / (L \sqrt{t}) = 1$ (`constSubgradStep 1 1 1`), point-mass probability measure
  $P = \delta_{()}$, $x_1(()) = 0 \in X$, and $g_1(()) = 1$, every standing, regularity, and
  Case-(1) hypothesis of Theorem 5.1 holds, yet $x_1(()) \notin \mathrm{int}(X)$ and
  $x_2(()) = 0 \notin \mathrm{int}(X)$.
- **Repaired formalization and non-vacuity**: Strengthening the initial-point condition to
  $\forall \omega,\, x_1(\omega) \in \mathrm{int}(X)$ restores interiority of all iterates
  $x_s(\omega) \in \mathrm{int}(X)$ ($1 \le s \le t + 1$) as well as interior subgradient
  existence and all three ergodic convergence bounds of Theorem 5.1 (Cases (1)–(3)). This repaired
  form is proved in `Papers.arxiv_2602_14139.stoch_sgm_weighted_sum`,
  `Papers.arxiv_2602_14139.thm5_case1`, `Papers.arxiv_2602_14139.thm5_case2`,
  `Papers.arxiv_2602_14139.thm5_case3`, and `Papers.arxiv_2602_14139.thm5_stoch_gliding_design`
  (`Papers/arxiv_2602_14139/Stochastic.lean`), with joint satisfiability on a nontrivial binary
  probability space verified in `Papers.arxiv_2602_14139.stoch_sgm_nonvacuous_witness`.
