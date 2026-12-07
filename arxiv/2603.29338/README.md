# One-parameter Filled Function Method for Non-convex Multi-objective Optimization Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithmic guarantees of Bikram Adhikary and Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for Non-convex Multi-objective Optimization Problems"* (`arXiv:2603.29338v1`).

## Source & Attribution

- **Title**: *One-parameter Filled Function Method for Non-convex Multi-objective Optimization Problems*
- **Author(s)**: Bikram Adhikary, Md Abu Talhamainuddin Ansary
- **Copyright**: Copyright © 2026 Bikram Adhikary, Md Abu Talhamainuddin Ansary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29338 (`arXiv:2603.29338v1`, submitted 2026-03-31, compiled source `3rd_paper_OMAS.tex`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and lemma is verified in Lean 4 strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Namespace and carriers**: All paper declarations live inside `namespace Papers.arxiv_2603_29338`, stated directly on the shared multi-objective optimization types of `PaperLib.Optimization.Multiobjective` (`IsEfficient`, `IsWeaklyEfficient`, `IsLocallyEfficient`, `IsLocallyWeaklyEfficient`, `IsParetoCritical`, `paretoSet`, `paretoFront`, `weakParetoSet`, `weakParetoFront`) over real Hilbert spaces and proper normed spaces.
- **Theoretical coverage**:
  - **Section 2 (Preliminaries)**: Formalized as stated, including index sets, nonnegative orthants, ideal solutions, first-order necessary conditions for interior weak efficiency (Theorem 2.1, eq. (1)), interior critical points, convex and strict-convex sufficiency, and concrete `EuclideanSpace ℝ (Fin 2)` witnesses.
  - **Section 3 (OMFFM)**: Assumptions 1–2, Definition 3.1, front separation (eq. (2)), $C^1$ regularity and closed-form gradients of $\varphi_\nu$ (eq. (3)) and $\mathcal{F}_{y^\dagger,\mu}$ (eq. (4)), Theorem 3.2, Remark 3.2, and Remark 3.4 are formalized as stated.
  - **Statement discrepancies (Theorems 3.3 and 3.4)**: As documented in [Formalization Notes](#formalization-notes), the unmodified statements of Theorem 3.3 and Theorem 3.4 admit counterexamples satisfying all standing assumptions of the paper. Counterexamples for both theorems are formalized in Lean alongside sharp repaired theorems (pointwise and uniform-$\mu$ non-criticality results for Theorem 3.3, and a minimax-scalarization local-weak-efficiency result near strictly locally efficient dominating points for Theorem 3.4).
  - **Subsection 3.1 (Algorithm 1) & Section 4.1**: Formalizes the mathematical guarantees of the algorithm's building blocks (idempotence and finite external stability of non-dominated front extraction, finite termination of geometric $\mu$-decay, existence of the Step 3(e) gradient-norm/descent exponent, and adaptive $\mu_L$ bounds) together with a concrete non-convex bi-objective witness exercising all standing assumptions and main results simultaneously.
  - **Empirical benchmarks (Section 4 & Appendix A)**: The numerical experiments in Section 4 (Table 1 and Dolan–Moré performance profiles in Figures 1–5) and the benchmark test-problem listings in Appendix A (P1–P6) report MATLAB (R2024b) computational comparisons against MOSQCQP and NSGA-II and contain no mathematical theorems, propositions, lemmas, or corollaries.

## Module Map

| Module | Source section / items | Key declarations |
| :--- | :--- | :--- |
| [`Preliminaries.lean`](Papers/arxiv_2603_29338/Preliminaries.lean) | Section 2 (Theorem 2.1, eq. (1)) | `idxFinset`, `nonnegOrthant`, `IsIdealSolution`, `IsInteriorCriticalPoint`, `firstOrder_necessary_localWeaklyEfficient`, `firstOrder_necessary_weaklyEfficient`, `isWeaklyEfficient_of_isInteriorCriticalPoint_convex`, `isEfficient_of_isInteriorCriticalPoint_strictConvex`, `not_isInteriorCriticalPoint_of_forall_inner_gradient_neg` |
| [`FilledFunction.lean`](Papers/arxiv_2603_29338/FilledFunction.lean) | Section 3 (Assumptions 1–2, Definition 3.1, eqs. (2)–(4), Theorem 3.2, Remark 3.2) | `HasFiniteLocalWeakParetoFronts`, `GlobalEfficientInInterior`, `upperBasin`, `strictImproveRegion`, `dominatedBasin`, `IsMultiobjectiveFilledFunction`, `IsFrontSeparation`, `filledTransform`, `contDiff_one_filledTransform`, `filledFunc`, `contDiff_one_filledFunc_component`, `gradient_filledFunc_component`, `filledFunc_satisfies_F1`, `filledFunc_global_weaklyEfficient_of_isWeaklyEfficient` |
| [`CriticalityF2.lean`](Papers/arxiv_2603_29338/CriticalityF2.lean) | Section 3 (Theorem 3.3, Remark 3.3) | `idxEq`, `idxGt`, `idxLt`, `idxGtZero`/`Pos`/`Neg`, `idxLtZero`/`Pos`/`Neg`, `muLower`, `muUpper`, `filledFunc_descent_of_mem_admissible_interval`, `filledFunc_not_critical_of_mem_admissible_interval`, `exists_nonneg_inner_gradient_of_le_muLower`, `filledFunc_no_critical_on_dominatedBasin`, `filledFunc_no_critical_on_compact_no_Q2`, `counterexample_theorem_f2_biobjective`, `counterexample_theorem_f2_single_point_triobjective` |
| [`ExistenceF3.lean`](Papers/arxiv_2603_29338/ExistenceF3.lean) | Section 3 (Theorem 3.4, Remark 3.4) | `IsStrictlyLocallyEfficient`, `filledFunc_exists_localWeaklyEfficient_near_strict`, `filledFunc_satisfies_F3_of_frontSeparation`, `isWeaklyEfficient_of_no_strict_dominator`, `counterexample_theorem_f3_not_global`, `counterexample_theorem_f3_not_local` |
| [`Algorithm.lean`](Papers/arxiv_2603_29338/Algorithm.lean) | Subsection 3.1 (Algorithm 1, Step 3(e)) & Section 4.1 | `extractParetoFront`, `extractParetoFront_idempotent`, `exists_dominating_mem_extractParetoFront_finset`, `geomParam`, `exists_geomParam_lt`, `exists_step2d_exponent`, `adaptiveMuLower`, `nonconvex_biobjective_omffm_witness` |
| [`../arxiv_2603_29338.lean`](Papers/arxiv_2603_29338/) | Umbrella export | Re-exports all five modules above |

## Formalization Notes

All items below refer to the compiled LaTeX source `3rd_paper_OMAS.tex` of Bikram Adhikary and Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for Non-convex Multi-objective Optimization Problems"* (`arXiv:2603.29338v1`, submitted 2026-03-31).

---

### 1. Theorem 3.3 (`3rd_paper_OMAS.tex`, lines 544–815): Uniform Parameter Choice and Admissible Interval Nonemptiness on $\mathrm{U}_1$

### Compiled statement and proof

Theorem 3.3 (lines 544–546) states that if $y^\dagger \in \Omega$ is a local weak efficient solution of $(\mathrm{MOP})$, then for an appropriate value of $\mu$, the filled function $\mathcal{F}_{y^\dagger,\mu}$ admits no critical point in
$$\mathrm{U}_1 = \left\{ y \in \mathrm{int}(\Omega) : y \neq y^\dagger,\ \phi_j(y) \ge \phi_j(y^\dagger) \text{ for at least one } j \in \mathfrak{I}_m \right\}.$$
In the proof (lines 548–815), an arbitrary point $\bar{y} \in \mathrm{U}_1$ and direction $s$ with $s^\top(\bar{y} - y^\dagger) > 0$ are fixed first, yielding point-dependent bounds $\mu_L(\bar{y}, s)$ and $\mu_U(\bar{y}, s)$ (lines 795–811) from the index sets $\mathcal{P}_3(\bar{y}, s)$ and $\mathcal{Q}_2(\bar{y}, s)$.

### Mathematical discrepancy

Two obstructions arise when passing from the single-objective setting ($m = 1$, where $\mathcal{I}_3 = \emptyset$ and hence $\mathcal{Q}_2 = \emptyset$ on $\mathrm{U}_1$) to the multi-objective setting ($m \ge 2$):

1. **Quantifier dependence across $\mathrm{U}_1$**: Different points $\bar{y}_1, \bar{y}_2 \in \mathrm{U}_1$ can impose incompatible lower and upper constraints on $\mu$, so no single $\mu > 0$ avoids critical points throughout all of $\mathrm{U}_1$ simultaneously.
2. **Possible emptiness of $(\mu_L(\bar{y}, s), \mu_U(\bar{y}, s))$ at a single point**: When both $\mathcal{P}_3(\bar{y}, s)$ and $\mathcal{Q}_2(\bar{y}, s)$ are nonempty, one can have $\mu_L(\bar{y}, s) \ge \mu_U(\bar{y}, s)$, and for $m \ge 3$ a single point $\bar{y} \in \mathrm{U}_1$ can be an interior critical point of $\mathcal{F}_{y^\dagger,\mu}$ for every $\mu > 0$.

### Compiling Lean counterexamples

Both counterexamples satisfy every standing assumption of Sections 2–3 (compact connected $\Omega \subset \mathbb{R}$ with nonempty interior, $C^1$ polynomial objectives, Assumptions 1 and 2, and $y^\dagger = 0 \in \mathrm{int}(\Omega)$ locally efficient):

- `Papers.arxiv_2603_29338.counterexample_theorem_f2_biobjective` in [`CriticalityF2.lean`](Papers/arxiv_2603_29338/CriticalityF2.lean): with $m = 2$, $\Omega = [-1, 3]$, $\phi_1(y) = 3y^4 - 13y^3 + 15y^2$, $\phi_2(y) = (y - \tfrac{3}{2})^2$, $y^\dagger = 0$, and disjoint local weak Pareto fronts $\mathcal{P}_1 = [0, \tfrac{5}{4})$ and $\mathcal{P}_2 = [\tfrac{3}{2}, 2]$, every $\mu \in (0, 1]$ leaves $\bar{y} = 2 \in \mathrm{U}_1$ critical for $\mathcal{F}_{0,\mu}$, while every $\mu > 1$ leaves $\bar{y} = \tfrac{3}{2} \in \mathrm{U}_1$ critical for $\mathcal{F}_{0,\mu}$.
- `Papers.arxiv_2603_29338.counterexample_theorem_f2_single_point_triobjective` in [`CriticalityF2.lean`](Papers/arxiv_2603_29338/CriticalityF2.lean): with $m = 3$, $\Omega = [-1, 3]$, $\phi_1(y) = y^2(y - \tfrac{3}{2})^2$, $\phi_2(y) = 3y^4 - 13y^3 + 15y^2$, $\phi_3(y) = (y - 1)^2$, $y^\dagger = 0$, and single local weak Pareto front $\mathcal{P}_1 = [0, 2]$, the single point $\bar{y} = \tfrac{3}{2} \in \mathrm{U}_1$ satisfies $\mu_U(\bar{y}, \bar{y}) < \mu_L(\bar{y}, \bar{y})$ and is an interior critical point of $\mathcal{F}_{0,\mu}$ for every $\mu > 0$.

### Sharp repaired statements

Formalized in [`CriticalityF2.lean`](Papers/arxiv_2603_29338/CriticalityF2.lean):

- **Pointwise descent and non-criticality** (`filledFunc_descent_of_mem_admissible_interval`, `filledFunc_not_critical_of_mem_admissible_interval`): for any $\bar{y} \in \mathrm{int}(\Omega)$, any direction $s$ with $\langle s, \bar{y} - y^\dagger \rangle > 0$, and any $\mu \in (\mu_L(\bar{y}, s), \mu_U(\bar{y}, s))$, $s$ is a strict simultaneous descent direction of $\mathcal{F}_{y^\dagger,\mu}$ at $\bar{y}$, so $\bar{y}$ is not an interior critical point.
- **Uniform-$\mu$ non-criticality on the all-non-improving region $\mathrm{U}_1^+$** (`filledFunc_no_critical_on_dominatedBasin`): for compact $\Omega$ and $C^1$ objectives, there exists a single $\mu_0 > 0$ such that for all $\mu \in (0, \mu_0)$, $\mathcal{F}_{y^\dagger,\mu}$ has no interior critical points in $\mathrm{U}_1^+ = \{y \in \mathrm{int}(\Omega) : y \neq y^\dagger,\ \forall j,\ \phi_j(y^\dagger) \le \phi_j(y)\}$ (which coincides with $\mathrm{U}_1$ when $m = 1$).
- **Uniform-$\mu$ non-criticality on compact subsets with $\mathcal{Q}_2 = \emptyset$** (`filledFunc_no_critical_on_compact_no_Q2`): on any compact $K \subseteq \mathrm{U}_1$ where $\mathcal{Q}_2(\bar{y}, \bar{y} - y^\dagger) = \emptyset$ for all $\bar{y} \in K$, a single $\mu_0 > 0$ prevents critical points across all of $K$ for every $\mu \in (0, \mu_0)$.

---

### 2. Theorem 3.4 (`3rd_paper_OMAS.tex`, lines 848–947): Global vs. Local Weak Efficiency and Local Weak vs. Strict Local Efficiency

### Compiled statement and proof

Theorem 3.4 (lines 848–858) states that if $y^{\dagger\dagger} \in \mathrm{int}(\Omega)$ is a local weak efficient solution of $(\mathrm{MOP})$ on a local weak Pareto front different from that of $y^\dagger$ with $\phi_j(y^{\dagger\dagger}) < \phi_j(y^\dagger)$ for all $j \in \mathfrak{I}_m$, then for sufficiently small $\mu > 0$, $\mathcal{F}_{y^\dagger,\mu}$ has a *weak efficient solution* $y' \in \Omega$ with $y' \in N(y^{\dagger\dagger}, \epsilon) \subset \Omega$ and $\phi_j(y') < \phi_j(y^\dagger) - \tau$ for all $j$, where $\phi_j(y) < \phi_j(y^\dagger)$ on $N(y^{\dagger\dagger}, \epsilon)$.

### Mathematical discrepancies

1. **Global vs. local weak efficiency**: The theorem statement (line 850) and the final conclusion of the proof (line 946) state that $y'$ is a *weak efficient solution* of $\mathcal{F}_{y^\dagger,\mu}$ over $\Omega$, whereas Definition 3.1 (F3) (line 327) and the local neighborhood step (lines 940–945) establish only a *local* weak efficient solution. Whenever another feasible point $z \in \Omega \setminus N(y^{\dagger\dagger}, \epsilon)$ achieves strictly better objective values than $y^{\dagger\dagger}$ and lies further from $y^\dagger$, $z$ strictly dominates every point in $N(y^{\dagger\dagger}, \epsilon)$ under $\mathcal{F}_{y^\dagger,\mu}$ for every $\mu > 0$.
2. **Local weak efficiency vs. strict local efficiency**: Line 864 of the proof deduces $\phi_j(y^{\dagger\dagger}) \le \phi_j(y)$ for *all* $j \in \mathfrak{I}_m$ on $N(y^{\dagger\dagger}, \epsilon)$ (which holds for a local ideal minimizer, not an arbitrary local weak efficient solution), and line 884 assumes $\phi_j(y) = \phi_j(y^{\dagger\dagger}) + \delta$ simultaneously for all $j$ on $\mathrm{bd}(U_\delta^\le)$. When $y^{\dagger\dagger}$ is merely a local weak efficient solution (for instance on a flat segment of one objective where another objective decreases), the radial tilt $-\|y - y^\dagger\|^2$ can push all components of $\mathcal{F}_{y^\dagger,\mu}$ strictly downhill throughout every admissible neighborhood $N(y^{\dagger\dagger}, \epsilon)$, eliminating even *local* weak efficient solutions in $N(y^{\dagger\dagger}, \epsilon)$ for every $\mu > 0$.

### Compiling Lean counterexamples

Both counterexamples satisfy every standing assumption of Sections 2–3 (compact connected $\Omega \subset \mathbb{R}$ with nonempty interior, $C^1$ objectives, Assumptions 1 and 2, and coordinatewise front separation eq. (2)):

- `Papers.arxiv_2603_29338.counterexample_theorem_f3_not_global` in [`ExistenceF3.lean`](Papers/arxiv_2603_29338/ExistenceF3.lean): a 6-piece $C^1$ bi-objective problem on $\Omega = [-1, 4]$ with three disjoint singleton fronts $\{0\}, \{1\}, \{3\}$, front separation $\tau = \tfrac{1}{2}$, $y^\dagger = 0$, and strict local ideal minimizer $y^{\dagger\dagger} = 1$, where the deeper minimum at $z = 3$ strictly dominates every $y' \in N(1, \epsilon)$ under $\mathcal{F}_{0,\mu}$ for every admissible $\epsilon > 0$ and every $\mu > 0$.
- `Papers.arxiv_2603_29338.counterexample_theorem_f3_not_local` in [`ExistenceF3.lean`](Papers/arxiv_2603_29338/ExistenceF3.lean): a 5-piece $C^1$ bi-objective problem on $\Omega = [-1, 6]$ with disjoint fronts $\mathcal{P}_1 = [0, 2)$ and $\mathcal{P}_2 = [3, 5]$, global efficient set $[4, 5] \subset \mathrm{int}(\Omega)$, front separation $\tau = \tfrac{1}{4}$, $y^\dagger = 0 \in \mathcal{P}_1$, and local weak efficient point $y^{\dagger\dagger} = \tfrac{13}{4} \in \mathcal{P}_2$ with $\phi_j(y^{\dagger\dagger}) < \phi_j(y^\dagger) - \tfrac{1}{4}$, where every admissible ball $N(\tfrac{13}{4}, \epsilon)$ satisfies $\epsilon \le \tfrac{3}{4}$ and both components of $\mathcal{F}_{0,\mu}$ have strictly negative derivative throughout $N(\tfrac{13}{4}, \epsilon)$, so $\mathcal{F}_{0,\mu}$ has no *local* weak efficient solution in $N(\tfrac{13}{4}, \epsilon)$ for any $\mu > 0$.

### Sharp repaired statements

Formalized in [`ExistenceF3.lean`](Papers/arxiv_2603_29338/ExistenceF3.lean) via minimax scalarization $G_\mu(y) = \max_j (\mathcal{F}_{j, y^\dagger, \mu}(y) - \mathcal{F}_{j, y^\dagger, \mu}(y^{\dagger\dagger}))$ over compact closed balls in any proper normed space:

- `filledFunc_exists_localWeaklyEfficient_near_strict` and `filledFunc_satisfies_F3_of_frontSeparation`: when $y^{\dagger\dagger} \in \mathrm{int}(\Omega)$ is a *strict local efficient solution* (`IsStrictlyLocallyEfficient Ω Φ yStar2`, meaning near $y^{\dagger\dagger}$ every other feasible point strictly increases at least one objective — which covers strict Pareto fronts with conflicting objectives as well as strict local ideal minimizers) satisfying $\phi_j(y^{\dagger\dagger}) < \phi_j(y^\dagger) - \tau$ for all $j$ ($\tau \ge 0$), for every sufficiently small $\epsilon > 0$ and every sufficiently small $\mu > 0$, $\mathcal{F}_{y^\dagger,\mu}$ admits a *local weak efficient solution* $y' \in N(y^{\dagger\dagger}, \epsilon) \subset \Omega$ with $\phi_j(y') < \phi_j(y^\dagger) - \tau$ for all $j$.
