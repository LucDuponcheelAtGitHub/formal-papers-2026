# Lower Bounds for Frank-Wolfe on Strongly Convex Sets (`arXiv:2602.04378v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux,
Bartolomeo Stellato, and Sebastian Pokutta**, *"Lower Bounds for Frank-Wolfe on Strongly Convex
Sets"*, `arXiv:2602.04378v3` (2026).

---

## Source & Attribution

- **Title**: *Lower Bounds for Frank-Wolfe on Strongly Convex Sets*
- **Authors**: Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux, Bartolomeo Stellato, and
  Sebastian Pokutta
- **Copyright**: Copyright © 2026 Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux,
  Bartolomeo Stellato, and Sebastian Pokutta (retained under the source license below)
- **Source**: https://arxiv.org/abs/2602.04378 (formalized version: `arXiv:2602.04378v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed: https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed on an "as-is" and "as-available"
  basis without warranties or representations of any kind, as set forth in Section 5 (*Disclaimer
  of Warranties and Limitation of Liability*) of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_04378/`, the
  umbrella file `Papers/arxiv_2602_04378.lean`, and this companion `README.md` (`## Formalization
  Notes`) constitute an AI-generated formalization adapted from the source preprint
  `arXiv:2602.04378v3`, translating and formalizing its mathematical definitions, lemmas,
  propositions, theorems, corollaries, and proofs in Lean 4. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

---

## Mathematical Scope

All declarations exported by `Papers.arxiv_2602_04378` and its supporting general infrastructure
in `PaperLib.Optimization.FrankWolfe.StronglyConvexSet` and
`PaperLib.Optimization.FrankWolfe.LineSearch` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and
zero unproven or conditional conjecture assumptions.

- **Formalized content**: Every mathematical definition, lemma, proposition, theorem, corollary,
  and the exact backward reconstruction procedure (`Algorithm 1`) across Sections 1–4 and
  Appendices A–C of `arXiv:2602.04378v3`, modeled directly on canonical real Hilbert-space and
  finite-dimensional Euclidean carriers (`InnerProductSpace ℝ E`, `EuclideanSpace ℝ (Fin d)`,
  `Metric.closedBall`, `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `Convex.IsEllipsoid`,
  `Matrix.weightedClosedBall`, and `Matrix.PosDef`).
- **Empirical illustrations not formalized as theorems**: The exploratory floating-point forward
  grid search and heatmap plots in Section 3.1 (*Forward Search*) and the numerical bisection-search
  plots in Appendix B.3 (*Bisection search*) are empirical illustrations motivating the backward
  reconstruction approach; all analytic phase-space dynamical systems, jump and monotonicity
  thresholds, and exact worst-case trajectory bounds they motivate are formalized in full.

---

## Formalization Notes

1. **Boundary locus `s = 0` in Lemma 8 (`appendix.tex`, lines 164–204 of `arXiv:2602.04378v3`)**:
   - Definition 7 (`appendix.tex`, lines 149–161) defines the forward phase-space domain
     $$M := \left\{(r, s) \in \mathbb{R}^2 \;\middle|\; \bigl(0 < r \le 1 \text{ and } 0 \le s \le \tfrac{1}{1 + r}\bigr) \text{ or } \bigl(1 < r \le 2 \text{ and } 0 \le s \le \sqrt{\tfrac{2 - r}{4}}\bigr)\right\},$$
     which requires $0 < r$ on the first coordinate while permitting $s = 0$ on the second
     coordinate, together with
     $$F(r, s) := \left(r s,\; \sqrt{\frac{1 - (r + 1)^2 s^2}{2 - 2 s - (2 + r) r s^2}}\right).$$
   - Lemma 8 states that $F : M \to M$ is well defined, and line 185 of its proof writes *"Since
     $r_+ = r s$ and $(r, s) \in M$, we have $r_+ > 0$"*, which requires $s > 0$. At any boundary
     point $(r, 0) \in M$ ($0 < r \le 2$), one has $F(r, 0) = (0, 1/\sqrt{2}) \notin M$ because its
     first coordinate vanishes ($r_+ = 0$), corresponding geometrically to one-step exact
     termination $x_{t+1} = p$ ($r_{t+1} = 0$).
   - **Counterexamples on canonical carriers**:
     - `Papers.arxiv_2602_04378.one_zero_mem_forwardDomain_and_forwardMap_notMem`
       (`Papers/arxiv_2602_04378/PhaseSpace.lean`) certifies directly on $\mathbb{R} \times \mathbb{R}$
       that `(1, 0) ∈ forwardDomain` and `forwardMap (1, 0) ∉ forwardDomain`.
     - `Papers.arxiv_2602_04378.exists_mem_closedBall_forwardDomain_and_forwardMap_notMem`
       (`Papers/arxiv_2602_04378/LowerBound.lean`) realizes this boundary point on
       `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1` for every dimension $d \ge 2$ and unit
       target $\|p\|_2 = 1$, exhibiting $x_0 \in B_1(0) \setminus \{p\}$ (at $x_0 = 0$) whose
       residual–contraction state `(ballResidual p x₀, ballOneStepContraction p x₀) = (1, 0)` lies
       in `forwardDomain` while its `forwardMap` image lies outside `forwardDomain`.
   - **Sharp repair and downstream preservation**:
     - Denominator positivity (`Papers.arxiv_2602_04378.forwardMap_denom_pos`), numerator
       non-negativity (`Papers.arxiv_2602_04378.forwardMap_num_nonneg`), and the upper-curve
       bound $s_+ \le 1 / (1 + r_+)$ (`Papers.arxiv_2602_04378.forwardMap_snd_le`) hold
       unconditionally on all of $M$.
     - `Papers.arxiv_2602_04378.forwardMap_mem_of_pos` and
       `Papers.arxiv_2602_04378.forwardMap_mem_iff` prove the exact self-map equivalence
       `forwardMap (r, s) ∈ forwardDomain ↔ 0 < s` for `(r, s) ∈ forwardDomain`.
     - All downstream results hold without modification: active Frank–Wolfe steps with $r_{t+1} > 0$
       automatically satisfy $s_t = r_{t+1}/r_t > 0$
       (`Papers.arxiv_2602_04378.ballResidual_ballContraction_succ_eq`), and every state produced
       by the backward map $G : \widetilde{M} \to M$ satisfies $s_- \ge 5 / 12 > 0$
       (`Papers.arxiv_2602_04378.five_twelfths_le_backwardMap_snd`).

---

## Section-to-Module Mapping

| Paper section (`arXiv:2602.04378v3`) | Source items | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Sec. 1–2 & Sec. 4 preliminaries (strongly convex & smooth sets, FW with exact line search & short steps) | Problem $(\mathcal{P})$, Eq. (1) (FW update), set curvature & affine/homothety invariance | `PaperLib/Optimization/FrankWolfe/StronglyConvexSet.lean`, `PaperLib/Optimization/FrankWolfe/LineSearch.lean` | `Optimization.IsStronglyConvexSet`, `Optimization.IsBallIntersectionSet`, `Optimization.IsSmoothConvexSet`, `Optimization.isStronglyConvexSet_iff_isBallIntersectionSet`, `Optimization.isStronglyConvexSet_closedBall`, `Optimization.isSmoothConvexSet_closedBall`, `Optimization.IsLinearMinOracle`, `Optimization.IsExactLineSearchFW`, `Optimization.IsShortStepFW`, `Optimization.isExactLineSearchFW_iff_isShortStepFW_isotropicQuad` |
| Sec. 2 & App. A.1 (Euclidean ball projection $(\mathcal{P}_B)$, invariant 2D subspace, polar coordinates, two-step termination) | Problem $(\mathcal{P}_B)$, Eq. (2) (ball LMO), Lemma 1, Eqs. (3)–(5) (polar coordinates & recurrences), App. A.1 feasibility bound, Proposition 2 | `Papers/arxiv_2602_04378/ModelSetup.lean` | `Papers.arxiv_2602_04378.ballTargetObj`, `Papers.arxiv_2602_04378.ballTargetGrad`, `Papers.arxiv_2602_04378.ballLMO`, `Papers.arxiv_2602_04378.mem_span_pair_of_isFrankWolfeSeq_ballTargetGrad`, `Papers.arxiv_2602_04378.mem_span_pair_of_isExactLineSearchFW_ballTarget`, `Papers.arxiv_2602_04378.exists_two_step_isFrankWolfeSeq_ball` |
| Sec. 2 & App. A.2 (exact line-search and short-step dynamics on `B₁(0)`, `O(1/t²)` upper bound) | App. A.2 exact line-search polar recurrences & universal contraction, Proposition 3, Eq. (6) | `Papers/arxiv_2602_04378/ExactLineSearch.lean` | `Papers.arxiv_2602_04378.ballExactStepSize`, `Papers.arxiv_2602_04378.ballExactFWStep`, `Papers.arxiv_2602_04378.isExactLineSearchFW_ball_iff`, `Papers.arxiv_2602_04378.isShortStepFW_ball_iff`, `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_le`, `Papers.arxiv_2602_04378.ballTargetObj_sub_le_inv_add_sq`, `Papers.arxiv_2602_04378.ballTargetObj_sub_le_of_inv_sqrt_le` |
| Sec. 3 & App. B.1–B.2 (planar forward `(r, s)` dynamics `F`, jump regime, monotonicity threshold) | Proposition 5, Definition 7 (forward map $F$ and domain $M$), Lemma 8, App. B.2 monotonicity threshold | `Papers/arxiv_2602_04378/PhaseSpace.lean` | `Papers.arxiv_2602_04378.forwardDomain`, `Papers.arxiv_2602_04378.forwardMap`, `Papers.arxiv_2602_04378.forwardMap_mem_iff`, `Papers.arxiv_2602_04378.one_zero_mem_forwardDomain_and_forwardMap_notMem`, `Papers.arxiv_2602_04378.lt_of_forwardMap_snd_lt_half`, `Papers.arxiv_2602_04378.snd_gt_forwardMap_snd_of_lt_half`, `Papers.arxiv_2602_04378.monotonicityThresholdInv` |
| Sec. 3 & App. B.1 (trajectory-to-phase-space bridge and angle reconstruction on `B₁(0)`) | Proposition 4, Eq. (7), Proposition 5, Lemma 9 | `Papers/arxiv_2602_04378/TrajectoryBridge.lean` | `Papers.arxiv_2602_04378.ballContraction`, `Papers.arxiv_2602_04378.ballOneStepContraction`, `Papers.arxiv_2602_04378.ballResidual_ballContraction_eq_forwardMap_iterate`, `Papers.arxiv_2602_04378.one_div_add_sq_lt_ballContraction_of_lt_half`, `Papers.arxiv_2602_04378.exists_mem_closedBall_reconstruct_of_mem_forwardDomain` |
| Sec. 3.2 & App. B.4 (backward dynamics `G`, right inversion `F ∘ G = id`, monotonicity criterion) | Eq. (10), Definition 10 (backward map $G$, $X$, and $Y$), Lemma 11, Lemma 12, Lemma 13 | `Papers/arxiv_2602_04378/BackwardMap.lean` | `Papers.arxiv_2602_04378.backwardDomain`, `Papers.arxiv_2602_04378.backwardX`, `Papers.arxiv_2602_04378.backwardY`, `Papers.arxiv_2602_04378.backwardMap`, `Papers.arxiv_2602_04378.five_twelfths_le_backwardX_add_backwardY`, `Papers.arxiv_2602_04378.forwardMap_backwardMap`, `Papers.arxiv_2602_04378.backwardMap_snd_le_iff` |
| Sec. 4 & App. C (second-order envelopes on `X + Y` and invariance of `c' ∈ [1, 5/2]`) | Eq. (11), Lemma 14, Lemma 15 | `Papers/arxiv_2602_04378/StableBounds.lean` | `Papers.arxiv_2602_04378.backwardX_add_backwardY_ge_of_stable`, `Papers.arxiv_2602_04378.backwardX_add_backwardY_le_of_stable`, `Papers.arxiv_2602_04378.backwardQuadCoeff`, `Papers.arxiv_2602_04378.backwardQuadCoeff_mem_Icc`, `Papers.arxiv_2602_04378.exists_quadCoeff_backwardMap_of_stable`, `Papers.arxiv_2602_04378.backwardMap_snd_lt_of_stable` |
| Sec. 3.2, Sec. 4 & App. C (`Algorithm 1` backward stopping horizon, harmonic residual bound, monotone contraction rates) | Algorithm 1, App. C terminal $\varepsilon$ choice, harmonic residual bound & forward–backward relation, Corollary 16 | `Papers/arxiv_2602_04378/BackwardTrajectory.lean` | `Papers.arxiv_2602_04378.backwardStopHorizon`, `Papers.arxiv_2602_04378.constructedStartState`, `Papers.arxiv_2602_04378.le_backwardStopHorizon`, `Papers.arxiv_2602_04378.residual_lower_bound_constructedStartState`, `Papers.arxiv_2602_04378.sq_residual_lower_bound_constructedStartState`, `Papers.arxiv_2602_04378.exists_strict_monotone_contraction_rates`, `Papers.arxiv_2602_04378.exists_monotone_contraction_rates` |
| Sec. 4 & App. C (Theorem 6 lower bound on smooth strongly convex sets and `d = 2` witnesses) | Theorem 6 | `Papers/arxiv_2602_04378/LowerBound.lean` | `Papers.arxiv_2602_04378.exists_start_unitBall_lower_bound`, `Papers.arxiv_2602_04378.frankWolfeLowerBoundConst`, `Papers.arxiv_2602_04378.lower_bound_frankWolfe_stronglyConvexSet_explicit`, `Papers.arxiv_2602_04378.exists_lower_bound_frankWolfe_stronglyConvexSet`, `Papers.arxiv_2602_04378.exists_iter_lower_bound_frankWolfe_stronglyConvexSet`, `Papers.arxiv_2602_04378.witness_unitBall_fin2_horizon10`, `Papers.arxiv_2602_04378.exists_mem_closedBall_forwardDomain_and_forwardMap_notMem` |
| App. C (Corollary 17 lower bound for strongly convex quadratics on centered ellipsoids) | Corollary 17 | `Papers/arxiv_2602_04378/EllipsoidLowerBound.lean` | `Papers.arxiv_2602_04378.ellipsoidSet_eq_weightedClosedBall`, `Papers.arxiv_2602_04378.isEllipsoid_weightedClosedBall`, `Papers.arxiv_2602_04378.quadraticObj`, `Papers.arxiv_2602_04378.quadraticGrad`, `Papers.arxiv_2602_04378.IsStronglyConvexQuadratic`, `Papers.arxiv_2602_04378.lower_bound_quadratic_on_any_ellipsoid`, `Papers.arxiv_2602_04378.exists_ellipsoid_quadratic_lower_bound`, `Papers.arxiv_2602_04378.witness_anisotropicEllipse_fin2_horizon10` |

---

## Headline Theorems

- **`Papers.arxiv_2602_04378.exists_lower_bound_frankWolfe_stronglyConvexSet`** (and explicit-constant form
  `Papers.arxiv_2602_04378.lower_bound_frankWolfe_stronglyConvexSet_explicit` with
  `frankWolfeLowerBoundConst = 9 / 30752`, plus complexity form
  `Papers.arxiv_2602_04378.exists_iter_lower_bound_frankWolfe_stronglyConvexSet`):
  for every dimension $d \ge 2$, strong convexity parameter $\mu > 0$, and diameter $D > 0$, there
  exist a compact, smooth, strongly convex (and supporting-ball intersection) set
  $X \subseteq \mathbb{R}^d$ of diameter $D$ and a $\mu$-strongly convex, $L$-smooth objective $f$
  with minimizer $x^* \in X$ such that for every horizon $T \in \mathbb{N}$, there exists
  $x_0 \in X$ on which short-step and exact line-search Frank-Wolfe satisfy
  $$\frac{9}{30752} \cdot \frac{\mu D^2}{t^2} \le f(x_t) - f(x^*) \quad \text{for all } 1 \le t \le T.$$
- **`Papers.arxiv_2602_04378.exists_start_unitBall_lower_bound`**:
  on the unit Euclidean ball $B_1(0) \subseteq \mathbb{R}^d$ ($d \ge 2$) with $\|p\|_2 = 1$, for
  every horizon $T \in \mathbb{N}$, there exists $x_0 \in B_1(0)$ with
  $\frac{1}{18} \le \|x_0 - p\|_2 \le \frac{1}{10}$ whose exact line-search / $2$-short-step
  Frank-Wolfe trajectory simultaneously satisfies $r_t \ge r_0 / (1 + \frac{8}{3} r_0 t)$ for
  $t \le T$, $f(x_t) - f(p) \ge \frac{9 / 3844}{t^2}$ for $1 \le t \le T$, and strictly increasing
  contraction factors $s_t < s_{t+1}$ for $0 \le t < T$.
- **`Papers.arxiv_2602_04378.lower_bound_quadratic_on_any_ellipsoid`** and
  **`Papers.arxiv_2602_04378.exists_ellipsoid_quadratic_lower_bound`**:
  via the positive-definite matrix square-root equivalence $\Phi = A^{1/2}$, every centered
  ellipsoid `Matrix.weightedClosedBall A 0 1` ($= \{x \in \mathbb{R}^d \mid \langle x, A x \rangle \le 1\}$,
  $A \succ 0$, $d \ge 2$) and curvature scale $\alpha > 0$ admit a strongly convex quadratic
  objective achieving the $\frac{9}{7688} \alpha / t^2$ exact line-search lower bound, specializing
  on the anisotropic ellipsoid $\mathrm{diag}(1, 2, \dots, 2)$ ($\alpha = 2$) to the uniform
  constant $9 / 3844$.

---

## Verification

From the repository root, build, lint, and check the axiom footprint of the formalization via:

```bash
lake build --no-ansi -q PaperLib.Optimization.FrankWolfe.StronglyConvexSet PaperLib.Optimization.FrankWolfe.LineSearch Papers.arxiv_2602_04378
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2602_04378
```
