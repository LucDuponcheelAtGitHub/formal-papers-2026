# Local Safety Filters for Networked Systems via Two-Time-Scale Design

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Emiliano Dall'Anese, *"Local Safety Filters for Networked Systems via Two-Time-Scale Design"* (`arXiv:2603.03632v3`, `main_final_long.tex`).

## Formalization Notes

The following four statement discrepancies were identified while formalizing Emiliano Dall'Anese, *"Local Safety Filters for Networked Systems via Two-Time-Scale Design"* (`arXiv:2603.03632v3`, `main_final_long.tex`). Each item below cites the exact compiled source location in `arXiv:2603.03632v3`, explains the mathematical gap under the paper's stated assumptions, and links to compiling Lean counterexamples on canonical carriers together with the amended theorem statement.

---

### 1. Block-Monotonicity of the Subsystem Product Input Norm (Eq. (16), Proposition 1, Theorem 1)

- **Source location**: `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2 (lines 225–230), Section 3.2 (Proposition 1, lines 494–506; Theorem 1, lines 518–538), and Section 4.1 (Eq. (16), lines 600–605).
- **Note**: Section 2 states that all subsequent results hold for arbitrary given norms on $\mathbb{R}^n$ and $\mathbb{R}^m$ and their corresponding induced norms. In Section 4.1, comparing the perturbed static filter
  $$s_{e,i}(x, t) = d_i(x_i) \max\{0, -\eta_i(x) - \nabla h_i(x_i)^\top e_i(t)\}$$
  against $s_i(x) = d_i(x_i) \max\{0, -\eta_i(x)\}$ yields a componentwise contraction $s_{e,i}(x, t) - s_i(x) = \theta_i \, d_i(x_i) \nabla h_i(x_i)^\top e_i(t)$ with $|\theta_i| \le 1$ on each subsystem $i \in \{1, \dots, N\}$. However, on a product space $\mathbb{R}^m = \prod_{i=1}^N \mathbb{R}^{m_i}$ equipped with an arbitrary norm $\nu_U$ that is not block-monotone across subsystem blocks, componentwise scaling by $|\theta_i| \le 1$ can increase the global vector norm, violating both $\|s_e(x, t) - s(x)\| \le \|d(x)\nabla h(x)^\top\| \, \|e(t)\|$ (Eq. (16)) and Proposition 1 (Eq. (13)).
- **Lean counterexample**: `Papers.arxiv_2603_03632.erratum_non_block_monotone_norm_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2603_03632/Counterexamples.lean) exhibits the definite norm $\nu(v) = |v_0 - v_1| + \frac{1}{10}|v_0 + v_1|$ on $\mathbb{R}^2$ (`Fin 2 → ℝ`) together with a globally $(-1)$-contractive, strongly well-posed linear 2-subsystem network whose static filter is constant (`l_{s,x} = 0`), for which both Eq. (16) and Eq. (13) fail strictly.
- **Amended formalization**: We introduce the block-monotonicity predicate `Papers.arxiv_2603_03632.IsBlockMonotone` (`νU (fun i ↦ θ i • v i) ≤ νU v` whenever `∀ i, |θ i| ≤ 1`), prove in `isBlockMonotone_lpBlockSeminorm` that every $\ell^p$ product norm (`1 ≤ p ≤ ∞`) satisfies it, and include `[IsBlockMonotone νU]` in `norm_perturbedStaticFilter_sub_staticFilter_le`, `norm_dynamicFilterMap_sub_staticFilter_le`, `prop_dynamicFilterError`, and `thm_trajectoryDeviation`.

---

### 2. Interior Actuation Singularities Permitted by Boundary-Only Well-Posedness (Assumption 2, Eq. (6), Proposition 1, Theorem 1)

- **Source location**: `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2.1 (Assumption 2, lines 314–329), Section 3.2 (Proposition 1, lines 494–506; Theorem 1, lines 518–538), and Section 4.1 (line 606).
- **Note**: Literal Assumption 2 (lines 314–318; formalized as `IsLiteralWellPosedFilter`) assumes QP feasibility on $\mathcal{D}$ and $B_i^\top \nabla h_i(x_i) \ne 0$ only on the boundary $\{x \in \mathcal{D} : h_i(x_i) = 0\}$. However, the closed-form filter (Eq. (7)) and the sensitivity bound (Eq. (16)) divide by $\|B_i^\top \nabla h_i(x_i)\|^2$ through
  $$d_i(x_i) = \frac{B_i^\top \nabla h_i(x_i)}{\|B_i^\top \nabla h_i(x_i)\|^2}$$
  at arbitrary points $x \in \mathcal{D}$. Whenever $B_i^\top \nabla h_i(x_i) = 0$ at an interior safe point ($h_i(x_i) > 0$) adjacent to points where the nominal CBF constraint is violated ($\eta_i < 0$), $s(x)$ is discontinuous on $\mathcal{S}$ and $\sup_{x \in \mathcal{X}} \|d(x)\nabla h(x)^\top\| = +\infty$ on compact neighborhoods $\mathcal{X} \subset \mathcal{D}$, so local Lipschitz continuity of $s(x)$ and `N(x)` (Eq. (6)), together with Proposition 1 and Theorem 1, requires excluding such points.
- **Lean counterexample**: `Papers.arxiv_2603_03632.erratum_off_surface_singular_gain_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2603_03632/Counterexamples.lean) constructs a $(-1)$-contractive planar system on $\mathbb{R}^2$ with $B_0 u = (0, u)$, $h_0(x_1, x_2) = \frac{1}{4} + (x_1 - 1)x_2$, and $\alpha_0(r) = r$ that satisfies `IsNetworkCBFWithAlpha` and literal Assumption 2 (`IsLiteralWellPosedFilter`) on all of $\mathbb{R}^2$, yet has $B_0^\top \nabla h_0(p) = 0$ at the interior safe point $p = (1, \frac{1}{2})$ ($h_0(p) = \frac{1}{4} > 0$), where `staticFilter` jumps by $> 1$ arbitrarily close to $p$ inside `networkSafeSet` and `‖filterActuationGain‖` is unbounded on every ball around $p$.
- **Amended formalization**: We formalize both `IsLiteralWellPosedFilter` and the domain-wide non-singularity condition `IsStrongWellPosedFilter` (`∀ x ∈ D, ∀ i, controlLieVec (B i) (h i) (x.val i) ≠ 0`, matching the paper's informal statement on line 325 that $s(x)$ is well-defined on $\mathcal{D}$), proving local/compact Lipschitz regularity, Proposition 1, and Theorem 1 under `IsStrongWellPosedFilter`.

---

### 3. Time-Invariance of the Exogenous Disturbance `w` (Eq. (11), Proposition 1, Theorem 1)

- **Source location**: `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2.1 (line 248), Section 2.2 (Eq. (5), lines 304–310; Eq. (7), lines 340–348), Section 3.1 (Eq. (11), lines 458–462), Section 3.2 (Proposition 1, lines 494–506; Theorem 1, lines 518–538), and Section 4.1 (lines 566–578).
- **Note**: Section 2.1 (line 248) introduces $t \mapsto w(t)$ as a time-varying measurable, essentially bounded disturbance, whereas the static safety filter (Eq. (5) / Eq. (7)) is written as a function $s(x)$ of the state $x$ alone, and the proof of Proposition 1 (Eq. (18), lines 566–578) differentiates $t \mapsto s(x(t))$ via the chain rule $\frac{d}{dt} s(x(t)) = D s(x(t)) \dot{x}(t)$ without a partial time-derivative term $\partial_t s(x(t), t)$. When $w(t)$ varies with time, the static filter $s_{\mathrm{tv}}(x, t)$ depends explicitly on $t$, and omitting $\partial_t s_{\mathrm{tv}}(x, t)$ causes the tracking bound (Eq. (13)) to fail even when $s_{\mathrm{tv}}(\cdot, t)$ is independent of $x$ ($l_{s,x} = 0$) and derivative estimation is exact ($e \equiv 0$).
- **Lean counterexample**: `Papers.arxiv_2603_03632.timeVaryingStaticFilter` and `Papers.arxiv_2603_03632.erratum_time_varying_disturbance_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2603_03632/Counterexamples.lean) exhibit a smooth scalar linear contractive system ($\dot{x} = -x + z + w(t)$, $c_F = -1$, $B = 1$, $h(x) = x$, $\alpha(r) = r$) with bounded smooth time-varying disturbance $w(t) = -t - 1$ on $[0, 1]$, $\varepsilon = 1$, exact derivative measurements ($e \equiv 0$), and $l_{s,x} = 0$, where Eq. (13) evaluates to $0 < 1 - e^{-1}$.
- **Amended formalization**: The static filter `staticFilter`, filtered field `filteredVectorField`, Proposition 1 (`prop_dynamicFilterError`), and Theorem 1 (`thm_trajectoryDeviation`) are stated for a time-invariant disturbance `w : ∀ i, E i` (any time-varying disturbance discrepancy relative to a reference `w` enters through `estimationError`).

---

### 4. Second-Order Barrier Regularity and Local Lipschitzness of $\alpha_i$ for Filter Lipschitz Continuity (Eq. (6))

- **Source location**: `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2 (lines 231–232), Section 2.1 (lines 279–280), and Section 2.2 (lines 325–326).
- **Note**: Section 2 defines $\alpha_i$ as a continuous extended class-$\mathcal{K}_\infty$ function (lines 231–232), and Section 2.1 assumes only $h_i \in C^1$ (lines 279–280). Section 2.2 (lines 325–326) then concludes that the closed-form static safety filter $s(x)$ and the filtered closed-loop vector field $N(x)$ are locally Lipschitz on $\mathcal{D}$. Because $s_i(x)$ contains $\nabla h_i(x_i)$ and $\alpha_i(h_i(x_i))$, bare $C^1$ differentiability of $h_i$ (without locally Lipschitz $\nabla h_i$) or bare continuity of $\alpha_i$ (without local Lipschitzness) does not suffice for $s(x)$ to be locally Lipschitz.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_03632.erratum_c1_barrier_non_lipschitz_counterexample` in [`RegularityCounterexamples.lean`](Papers/arxiv_2603_03632/RegularityCounterexamples.lean) constructs a $(-1)$-contractive, strongly well-posed 2D system with $C^1$ barrier $h_0(x_1, x_2) = x_1 + x_2 + \frac{2}{3}x_2|x_2|^{1/2}$ and $\alpha_0(r) = r$ for which `staticFilter` fails to be locally Lipschitz at $0 \in \mathcal{S}$.
  - `Papers.arxiv_2603_03632.erratum_non_lipschitz_alpha_counterexample` in [`RegularityCounterexamples.lean`](Papers/arxiv_2603_03632/RegularityCounterexamples.lean) constructs a $(-1)$-contractive, strongly well-posed scalar system with linear barrier $h_0(x_0) = x_0$ and continuous extended class-$\mathcal{K}_\infty$ comparison function $\alpha_0(r) = \operatorname{sign}(r)|r|^{1/2}$ for which `staticFilter` fails to be locally Lipschitz at $0 \in \mathcal{S}$.
- **Amended formalization**: `networkSafeSet_forward_invariant` (`FilterRegularity.lean`), `prop_dynamicFilterError` (`TrackingError.lean`), and `thm_trajectoryDeviation` (`TrajectoryDeviation.lean`) require only `ContDiff ℝ 1 (h i)` and continuous `IsExtendedClassKInf (α i)`. The regularity theorems deriving local and compact Lipschitz constants (`locallyLipschitzOn_staticFilter`, `locallyLipschitzOn_filteredVectorField`, `exists_lipschitzOnWith_staticFilter_of_isCompact`, `prop_dynamicFilterError_exists_lipschitz`, `thm_trajectoryDeviation_exists_lipschitz`) include `∀ i, ContDiff ℝ 2 (h i)` and `∀ i, LocallyLipschitz (α i)`.

## Source & Attribution

- **Title**: *Local Safety Filters for Networked Systems via Two-Time-Scale Design*
- **Author(s)**: Emiliano Dall'Anese
- **Copyright**: Copyright © 2026 Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03632 (`arXiv:2603.03632v3`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, closed-form filter identities, and counterexamples in `Papers/arxiv_2603_03632/` live inside `namespace Papers.arxiv_2603_03632` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero external megatheorems.

- **Exact formalized version**: `arXiv:2603.03632v3` (`main_final_long.tex`).
- **Repaired structural hypotheses**: Four unstated structural hypotheses required for the literal claims of `arXiv:2603.03632v3` are made explicit in the formalized statements and paired with concrete Lean counterexamples on canonical carriers in [`Papers/arxiv_2603_03632/Counterexamples.lean`](Papers/arxiv_2603_03632/Counterexamples.lean), [`Papers/arxiv_2603_03632/RegularityCounterexamples.lean`](Papers/arxiv_2603_03632/RegularityCounterexamples.lean), and `## Formalization Notes`:
  1. Block-monotonicity of the subsystem product input norm (`IsBlockMonotone νU`, satisfied by all $\ell^p$ product norms `1 ≤ p ≤ ∞`);
  2. Domain-wide actuation non-singularity (`IsStrongWellPosedFilter`, strengthening boundary-only `IsLiteralWellPosedFilter` to prevent interior singularities of `dᵢ(xᵢ)` inside the safe set);
  3. Time-invariance of the exogenous disturbance vector `w`;
  4. Second-order barrier differentiability (`ContDiff ℝ 2 (h i)`) and local Lipschitz continuity of `αᵢ` (`LocallyLipschitz (α i)`) when deriving local/compact Lipschitz constants of `s(x)` and `N(x)` (whereas `networkSafeSet_forward_invariant`, `prop_dynamicFilterError`, and `thm_trajectoryDeviation` require only `ContDiff ℝ 1 (h i)` and continuous `IsExtendedClassKInf (α i)`).
- **Empirical simulation plots**: The numerical IEEE-14 bus forward-Euler simulation figures in Section 5 (Figure 1, Figure 2) are empirical simulation outputs and are not formalized as theorem statements; Section 5's closed-form grid-following inverter static and dynamic frequency nadir filters and the Appendix dirty-derivative equations are formalized in [`Papers/arxiv_2603_03632/PowerGridNetwork.lean`](Papers/arxiv_2603_03632/PowerGridNetwork.lean), together with a non-degenerate coupled 2-subsystem joint-inhabitation witness (`exists_joint_trajectoryDeviation_witness`).

## Module Map

| Source Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2.1 (Assumption 1, Definition 1) | [`Defs.lean`](Papers/arxiv_2603_03632/Defs.lean) | Extended class-$\mathcal{K}_\infty$ functions, block-monotone product seminorms (`lpBlockSeminorm`), block-diagonal operators, nominal closed-loop dynamics, logarithmic-norm incremental contractivity (`IsContractiveOn`), `nominal_incremental_exp_stable`, safe sets, and `IsNetworkCBF` |
| Section 2.1–2.2 (Eq. (5), Assumption 2, Eq. (6)) | [`StaticFilter.lean`](Papers/arxiv_2603_03632/StaticFilter.lean) | Centralized CBF-QP feasibility, closed-form ReLU projection `staticFilter`, strict global optimality (`staticFilter_unique_min`), `IsLiteralWellPosedFilter` vs. `IsStrongWellPosedFilter`, and `filteredVectorField` |
| Section 2.1 (Eq. (6)) | [`FilterRegularity.lean`](Papers/arxiv_2603_03632/FilterRegularity.lean) | `C¹` regularity of Riesz gradients and normalized control directions, local and compact Lipschitz continuity (`locallyLipschitzOn_staticFilter`, `locallyLipschitzOn_filteredVectorField`), and safe-set forward invariance (`networkSafeSet_forward_invariant`) |
| Section 3.1 (Eq. (8), Eq. (9), Eq. (10), Eq. (11), Eq. (12)) | [`DynamicFilter.lean`](Papers/arxiv_2603_03632/DynamicFilter.lean) | Frozen-state dynamic relaxation and exponential tracking, measurement-based dynamic filter `dynamicFilterMap`, perturbed static filter equivalence (`dynamicFilterMap_eq_perturbedStaticFilter`), and trajectory predicates `IsTwoTimeScaleTraj` / `IsFilteredTraj` |
| Section 3.1 (Remark 3) | [`DirtyDerivative.lean`](Papers/arxiv_2603_03632/DirtyDerivative.lean) | Essential supremum `essSupNormOn`, dirty-derivative velocity estimator `IsDirtyDerivative`, variation-of-constants representation, strong measurability, and explicit $L^\infty$ estimation error bound |
| Sections 3.2 & 4.1 (Eq. (16), Proposition 1) | [`TrackingError.lean`](Papers/arxiv_2603_03632/TrackingError.lean) | Actuation sensitivity operator `filterActuationGain`, pointwise mismatch bound (`norm_dynamicFilterMap_sub_staticFilter_le`), and Proposition 1 (`prop_dynamicFilterError`, `prop_dynamicFilterError_exists_lipschitz`) |
| Sections 3.2 & 4.2 (Theorem 1) | [`TrajectoryDeviation.lean`](Papers/arxiv_2603_03632/TrajectoryDeviation.lean) | Inactive/active filter sets `filterInactiveSet` / `filterActiveSet`, cumulative activation time `filterActiveTime`, and Theorem 1 (`thm_trajectoryDeviation`, `thm_trajectoryDeviation_exists_lipschitz`) |
| Section 5 & Appendix | [`PowerGridNetwork.lean`](Papers/arxiv_2603_03632/PowerGridNetwork.lean) | Closed-form static and dynamic grid-following IBR frequency nadir safety filters (`ibrStaticFilter_eq_closedForm`, `ibrDynamicFastFilterField_eq_closedForm`), `ibrDirtyDerivative_freq`, and non-degenerate 2-subsystem witness `exists_joint_trajectoryDeviation_witness` |
| Structural Discrepancies | [`Counterexamples.lean`](Papers/arxiv_2603_03632/Counterexamples.lean), [`RegularityCounterexamples.lean`](Papers/arxiv_2603_03632/RegularityCounterexamples.lean) | Compiling counterexamples on canonical carriers for non-block-monotone input norms, interior actuation singularities, time-varying disturbances, and `C¹`/non-Lipschitz `αᵢ` regularity failures |
| Root Umbrella | [`../arxiv_2603_03632.lean`](Papers/arxiv_2603_03632/) | Public imports re-exporting all formalization modules |
