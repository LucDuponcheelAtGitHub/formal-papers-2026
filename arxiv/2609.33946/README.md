# Formalization of *An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled-source statement discrepancies identified while formalizing Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`, staged source `main_R0.tex`). Only compiled LaTeX strictly preceding `\end{document}` (lines 1–1693) is considered; `%`-commented lines and uncompiled notes are excluded.

### Statement Discrepancies (with Counterexamples and Adjusted Formulations)

#### 1. Section 4.2.2, Proposition 4.2, Part (3) (`main_R0.tex:444-452`)

- **Compiled source statement**: For the submodular scenario-requirement function $f : \{0, 1\}^N \to \mathbb{R}$ defined in Eq. (9) (`main_R0.tex:399-401`) and its extended envelope $\overline{F}_f : \mathbb{R}^N \to \mathbb{R}$ defined in Eq. (11) (`main_R0.tex:436-439`), Proposition 4.2(3) (`main_R0.tex:450`) states
  $$\mathrm{epi}(\overline{F}_f) = \mathrm{conv}\bigl(\mathrm{epi}(f)\bigr),$$
  where $\mathrm{epi}(\overline{F}_f)$ denotes the global epigraph `{(z, y) ∈ ℝ^N × ℝ | extendedEnvFn h z ≤ y}` over all of $\mathbb{R}^N$ (Section 1 Notation, `main_R0.tex:202`, and Proposition 4.2(1), `main_R0.tex:448`).
- **Note**: Because $\mathrm{epi}(f) \subseteq \{0, 1\}^N \times \mathbb{R}$, its convex hull $\mathrm{conv}(\mathrm{epi}(f))$ has $z$-projection contained in the unit hypercube $[0, 1]^N$, whereas $\mathrm{epi}(\overline{F}_f)$ contains points with $z \notin [0, 1]^N$. Hence $\mathrm{conv}(\mathrm{epi}(f))$ coincides with the restricted epigraph $\{(z, y) \in [0, 1]^N \times \mathbb{R} : y \ge \overline{F}_f(z)\}$, strictly contained in the unrestricted epigraph $\mathrm{epi}(\overline{F}_f)$. (Note that Xu and Liberti 2024 state this identity with the unit-cube domain restriction built into the definition of $\mathrm{epi}(\overline{F}_f)$.)
- **Compiling Lean counterexample**: `Papers.arxiv_2609_33946.exists_mem_epigraph_extendedEnvFn_notMem_convexHull` (`SubmodularEnvelope.lean`) constructs `h = ![1, 1]` on `Fin 2` (satisfying `0 ≤ h` and the WLOG ordering `h 1 ≤ h 0`) and `q = (![2, 0], extendedEnvFn h ![2, 0])`, proving that `q` lies in the global epigraph `{p | extendedEnvFn h p.1 ≤ p.2}` while `q ∉ convexHull ℝ (hypercubeEpigraph (submodularReqFn h))`.
- **Sharp formulation**: `Papers.arxiv_2609_33946.mem_convexHull_hypercubeEpigraph_submodularReqFn_iff` (`SubmodularEnvelope.lean`) proves that for every `h ≥ 0`,
  `(z, y) ∈ convexHull ℝ (hypercubeEpigraph (submodularReqFn h)) ↔ (∀ ω, 0 ≤ z ω ∧ z ω ≤ 1) ∧ extendedEnvFn h z ≤ y`.

#### 2. Section 4.2.3, Lemma 4.1 and Lemma 4.2 (`main_R0.tex:463-486`)

- **Compiled source statement**: Lemma 4.1 (`main_R0.tex:463-468`) defines the $S$-free set for $\mathrm{epi}(f)$ as the boxed set
  $$\mathcal{H}_\pi := \{(y, z) \in \mathbb{R} \times [0, 1]^N : y \le \pi^\top z\},$$
  and `main_R0.tex:470-471` together with Lemma 4.2 (Eq. (12), `main_R0.tex:476-486`) assert that $(\bar{y}, \bar{z}) \in \mathrm{int}(\mathcal{H}_{\bar{\pi}})$ whenever $\bar{y} < \overline{F}_f(\bar{z}) = \bar{\pi}^\top \bar{z}$, and that the ray exit distance $\eta_j^*$ from $\mathcal{H}_{\bar{\pi}}$ is $(\bar{\pi}^\top \bar{z} - \bar{y}) / (r_y^j - \bar{\pi}^\top r_z^j)$ if $r_y^j - \bar{\pi}^\top r_z^j > 0$ and $+\infty$ otherwise.
- **Note**: While $\mathcal{H}_\pi$ itself is closed, convex, and $S$-free with respect to $\mathrm{epi}(f)$ (`isClosedConvexSFree_submodularBoxedHalfspace`), retaining the $[0, 1]^N$ box constraint in $\mathcal{H}_\pi$ introduces two failures in the subsequent interiority claim and ray-exit formula:
  1. Whenever a fractional LP solution $\bar{\beta}$ has at least one integer component $\bar{\beta}_\omega \in \{0, 1\}$, $\bar{z}_\omega = 1 - \bar{\beta}_\omega \in \{0, 1\}$ lies on the boundary of $[0, 1]^N$, so $(\bar{y}, \bar{z}) \notin \mathrm{int}(\mathcal{H}_{\bar{\pi}})$.
  2. Even when $\bar{z} \in (0, 1)^N$ so $(\bar{y}, \bar{z}) \in \mathrm{int}(\mathcal{H}_{\bar{\pi}})$, a simplex tableau ray $(r_y^j, r_z^j)$ can exit the box $[0, 1]^N$ before crossing $y = \bar{\pi}^\top z$, making the true step length strictly smaller than $(\bar{\pi}^\top \bar{z} - \bar{y}) / (r_y^j - \bar{\pi}^\top r_z^j)$ when $r_y^j - \bar{\pi}^\top r_z^j > 0$, and finite (not $+\infty$) when $r_y^j - \bar{\pi}^\top r_z^j \le 0$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2609_33946.exists_notMem_interior_submodularBoxedHalfspace` (`SubmodularCut.lean`): on `Fin 2` with `h = ![1, 1]`, `π = ![1, 0]`, and `q = (0, ![1, 1/2])`, `q.2 ∈ [0, 1]^2`, `q.1 < extendedEnvFn h q.2 = π ⬝ᵥ q.2`, yet `q ∉ interior (submodularBoxedHalfspace π)`.
  - `Papers.arxiv_2609_33946.exists_stepLength_ne_formula_submodularBoxedHalfspace` (`SubmodularCut.lean`): on `Fin 2` with `h = ![1, 1]`, `π = ![0, 1]`, and strict interior apex `qbar = (0, ![1/2, 1/2])`, along `r₁ = (1, ![10, 0])` we have `0 < r₁.1 - π ⬝ᵥ r₁.2` and `stepLength (submodularBoxedHalfspace π) qbar r₁ ≤ 1/20 ≠ 1/2`, while along `r₂ = (0, ![1, 0])` we have `r₂.1 - π ⬝ᵥ r₂.2 ≤ 0` and `stepLength (submodularBoxedHalfspace π) qbar r₂ ≠ ⊤`.
- **Sharp formulation**: Dropping the redundant $[0, 1]^N$ box yields the closed convex unboxed half-space `Papers.arxiv_2609_33946.submodularHalfspace π := {q | q.1 ≤ π ⬝ᵥ q.2}`, which remains $S$-free with respect to `submodularHypercubeEpi h` (`isClosedConvexSFree_submodularHalfspace`), has `q ∈ interior (submodularHalfspace π) ↔ q.1 < π ⬝ᵥ q.2` (`mem_interior_submodularHalfspace_iff`), satisfies the exact closed-form exit distance formula (`stepLength_submodularHalfspace_of_pos`, `stepLength_submodularHalfspace_of_nonpos`, `invStepLength_submodularHalfspace`), and validates Theorem 4.1 (`submodularIntersectionCut_valid_and_violated`).

#### 3. Section 4.2.3 & Appendix EC.1, Remark 4.1 and Algorithm 4 (`main_R0.tex:519-535`, `1535-1587`)

- **Compiled source statement**: Remark 4.1 (`main_R0.tex:519-535`) observes that the ray residual
  $$\zeta^j(\eta) = (\bar{y} + \eta r_y^j) - \overline{F}_f(\bar{z} + \eta r_z^j)$$
  is piecewise-linear and concave on $\eta \ge 0$, and states that Algorithm 4 (`main_R0.tex:1535-1587`) employs the hybrid discrete Newton procedure to compute $\eta_j^*$ in a finite number of steps by iteratively identifying the active extreme point $\pi^j \in \mathrm{EPM}_f$ along each ray $j$, solving local linear exit equations, and returning the cut $\sum_{j \in J} \psi_j \varphi^j(x, \beta) \ge 1$.
- **Note**: Because the extended envelope $\overline{F}_f$ is *convex* (`convexOn_extendedEnvFn`), its hypograph $\{(y, z) : y \le \overline{F}_f(z)\} = \bigcup_{\pi \in \mathrm{EPM}_f} \mathcal{H}_\pi$ is a union of half-spaces rather than a convex set. Updating the active supporting vector $\pi^j \in \mathrm{EPM}_f$ independently along each ray $j$ computes ray exit distances from this non-convex hypograph instead of a single common convex $S$-free set $\mathcal{H}_{\bar{\pi}}$, violating the convexity hypothesis of Theorem 2.1 (`main_R0.tex:237-244`) and yielding a cutting plane that can cut off feasible integer solutions of Eq. (6) (`main_R0.tex:296-304`).
- **Compiling Lean counterexample**: `Papers.arxiv_2609_33946.exists_sepCutSA_invalid_cut_fin_three` (`SubmodularSeparation.lean`) constructs a `Fin 3` chance-constrained instance with `h = ![1, 1, 1]`, `p = ![1/3, 1/3, 1/3]`, `ε = 2/3`, `X = {x | 0 ≤ x 0}`, `A = 1`, fractional LP point `xbar = ![0]`, `βbar = ![1/2, 1/2, 1]`, and two simplex tableau rays `r 0 = (![1], ![-4/5, -1/5, 0])`, `r 1 = (![1], ![-1/5, -4/5, 0])` (along which $\zeta^0(\eta) = \zeta^1(\eta) = \frac{1}{5}\eta - \frac{1}{2}$ on $\eta \ge 0$, using distinct active extreme points $\pi^0 \neq \pi^1$ of $\mathrm{EPM}_f$). The integer solution `(x_feas, β_feas) = (![1], ![0, 0, 1])` lies in the tableau cone `P` and satisfies `IsDetEquivFeasible`, yet for every antitone tie-breaking permutation rule `chooseOrd` and every iteration count `n ≥ 2`, Algorithm 4 terminates at the exact roots `η₀^* = η₁^* = 5/2` and outputs `(2/5) * s 0 + (2/5) * s 1 ≥ 1`, which evaluates to `2/5 < 1` at `(x_feas, β_feas)`.
- **Sharp formulation**: Evaluating the cut against the single fixed supporting half-space `submodularHalfspace π` (`invStepLength_submodularHalfspace`, Theorem 4.1 `submodularIntersectionCut_valid_and_violated`) yields a valid cut (which evaluates to `1 ≥ 1` at `(x_feas, β_feas)` on the counterexample), while concavity of `submodularRayResidual` on `[0, ∞)` is proved unconditionally in `Papers.arxiv_2609_33946.concaveOn_submodularRayResidual`.

#### 4. Section 5, Equation (18) (`main_R0.tex:704-716`)

- **Compiled source statement**: After proving Proposition 5.1 (`main_R0.tex:679-684`, establishing that $u^\omega(\alpha) := \min\{\alpha^\top x \mid x \in P_\omega \cap \bar{X}\}$ is finite and valid for $\alpha \in C^*$), `main_R0.tex:704-716` set $y := \alpha^\top x$ and $h^\omega := u^\omega(\alpha)$ and state that
  $$F' = \bigl\{(y, \beta) \in \mathbb{R} \times \{0, 1\}^N \mid \beta_\omega = 0 \Rightarrow y \ge h^\omega,\ \forall \omega \in \Omega,\ \sum_{\omega \in \Omega} p_\omega \beta_\omega \le \epsilon\bigr\}$$
  has "exactly the same structure as the mixing set with a knapsack constraint in Eq. (8)" (`main_R0.tex:361-368`), directly invoking the submodular intersection cuts from Section 4.2.
- **Note**: In Eq. (8) (`main_R0.tex:361-368`), $y \in \mathbb{R}_+$ (`y ≥ 0`), and Proposition 4.1 / Lemma 4.1 / Theorem 4.1 rely on $h^\omega \ge 0$ (since $f(\mathbf{0}) = 0$). Even when $\bar{X} \subseteq \mathbb{R}_+^n$ and $\alpha \in C^*$, $u^\omega(\alpha)$ and $y = \alpha^\top x$ can be strictly negative when $P_\omega$ includes negative components of $\alpha$, violating $y \ge 0$ in Eq. (8) and falsifying submodularity of $f(S) = \max_{\omega \in S} u^\omega(\alpha)$ (with $f(\emptyset) = 0$).
- **Compiling Lean counterexample**: `Papers.arxiv_2609_33946.exists_recourseVal_neg_and_not_submodular_fin_two` (`RecourseCut.lean`) exhibits a `Fin 2` deterministic-matrix recourse CCP with $\bar{X} = \mathbb{R}_+^2$, $T = \begin{pmatrix} 1 & -1 \end{pmatrix}$, $W = (-1)$, $d^\omega = (-1)$, $p = ![1/2, 1/2]$, $\epsilon = 1/2$, common recession cone $C = \{r \mid r_0 - r_1 \ge 0\}$, and $\alpha = (1, -1) \in C^*$. All standing assumptions **A1**, **A2**, and Proposition 5.1 hold, yet `recourseVal T W (rhs ω) Xbar α = -1`, the feasible solution `(![0, 1], ![0, 0])` maps to `(-1, ![0, 0]) ∉ mixingKnapsackSet (fun ω ↦ recourseVal ...) p ε`, and `submodularReqFn (fun ω ↦ recourseVal ...)` fails `TauCeti.IsSubmodular`.
- **Sharp formulation**: Shifting every recourse objective bound by the minimum across scenarios,
  $$\tilde{h}^\omega(\alpha) := u^\omega(\alpha) - \min_{\omega' \in \Omega} u^{\omega'}(\alpha) \ge 0, \qquad \tilde{y}(x) := \alpha^\top x - \min_{\omega' \in \Omega} u^{\omega'}(\alpha) \ge 0,$$
  (`Papers.arxiv_2609_33946.shiftedRecourseVal`), restores nonnegativity (`shiftedRecourseVal_nonneg`), submodularity (`isSubmodular_submodularReqFn_shiftedRecourseVal`), exact inclusion in `mixingKnapsackSet` (`recourseChanceSet_mem_mixingKnapsackSet_shifted`), and valid violated submodular intersection cuts (`recourseShiftedSubmodularIntersectionCut_valid_and_violated`). (For the modular intersection cut `recourseModularIntersectionCut_valid_and_violated`, no shift is needed because `coverHalfspace K` depends only on $\beta$.)

#### 5. Section 6.2 & Appendix EC.1, Algorithm 5 (`main_R0.tex:778-781`, `1594-1619`)

- **Compiled source statement**: Section 6.2 (`main_R0.tex:778-781`) describes Algorithm 5 (`main_R0.tex:1594-1619`), which sorts scenarios in nonincreasing order of $\bar{\beta}_\omega$ and greedily adds scenarios to $K$ until $\sum_{\omega \in K} p_\omega > \epsilon$, claiming that:
  > "a minimal cover is constructed greedily ... This heuristic minimizes the violation depth $\Delta_K := (|K| - 1) - \sum_{\omega \in K} \bar{\beta}_\omega$, among all covers".
- **Note**: Under heterogeneous scenario probabilities $p_\omega$, both minimality (`IsMinimalProbCover`) and minimization of $\Delta_K$ fail: a first scenario with larger $\bar{\beta}_\omega$ and small $p_\omega$ can be selected, followed by heavier scenarios that already form a probability cover on their own, leaving the first scenario redundant and strictly inflating $|K| - 1$ by more than its contribution $\bar{\beta}_\omega$.
- **Compiling Lean counterexample**: `Papers.arxiv_2609_33946.exists_greedyMinimalCover_nonminimal_and_suboptimal_fin_four` (`ModularSeparation.lean`) constructs a `Fin 4` instance with $p = (1/10, 3/10, 3/10, 3/10)$, $\epsilon = 1/2$, and fractional point $\bar{\beta} = (4/5, 11/20, 11/20, 0)$ satisfying $0 < p_\omega \le \epsilon$, $\sum p_\omega = 1$, $0 \le \bar{\beta}_\omega \le 1$, and $\sum p_\omega \bar{\beta}_\omega = 0.41 \le \epsilon$. For every nonincreasing ordering $\vartheta$ of $\bar{\beta}$, Algorithm 5 outputs $K_g = \{0, 1, 2\}$, which strictly contains the minimal cover $K_{\mathrm{opt}} = \{1, 2\}$, is not minimal, and yields $\Delta_{K_g} = 1/10 \ge 0$ (missing a violated cut), whereas $\Delta_{K_{\mathrm{opt}}} = -1/10 < 0$.
- **Sharp formulation**: When all scenarios have equal probability $p_\omega = c$ (and $\bar{\beta}_\omega \le 1$, $\epsilon < \sum_\omega p_\omega$), `Papers.arxiv_2609_33946.isMinimalProbCover_and_min_violationDepth_of_uniform` (`ModularSeparation.lean`) proves that Algorithm 5 returns a minimal probability cover that minimizes both cardinality $|K|$ and violation depth $\Delta_K$ among all probability covers.

## Source & Attribution

- **Title**: *An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support*
- **Author(s)**: Soumya Ranjan Pathy and Hamed Rahimian
- **Copyright**: Copyright © 2026 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2609.33946> (`arXiv:2609.33946v1`, 2026-09-27; staged LaTeX source in `main_R0.tex`, lines 1–1695 with `\end{document}` at line 1693, metadata in `SOURCE_LICENSE.txt`; no DOI)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2609_33946/*.lean` and `README.md`) is an AI-generated adaptation translating and verifying the definitions, mathematical statements, separation algorithms, and problem formulations of the preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, theorems, remarks, separation routines, optimization formulations, performance-profile definitions, and data-generation bounds in the compiled body of `main_R0.tex` (`arXiv:2609.33946v1`):
  - **Covered**: Sections 2–6 (`main_R0.tex:204-827`), Sections 7.1 and 7.4 (`main_R0.tex:839-895`, `1144-1228`), and Appendices EC.1–EC.2 (`main_R0.tex:1501-1691`).
  - **Outside formalization scope**: The empirical Gurobi 11.0.0 branch-and-cut computational benchmark runs, runtime tables (Tables 1–2), and experimental curve plots in Sections 7.2–7.3 and Section 7.4 are empirical solver experiments rather than mathematical theorems and are not executed in Lean.
- **Statement discrepancies and repairs**: Five compiled-source statements exhibit mathematical discrepancies under the paper's standing assumptions (Proposition 4.2(3), Lemma 4.1 / Lemma 4.2, Algorithm 4 / Remark 4.1, Eq. (18), and Section 6.2 / Algorithm 5). Each is documented in `## Formalization Notes` with compiling finite-dimensional Lean counterexamples and amended theorems.

## Section-to-Module Mapping

| Compiled source location (`main_R0.tex`) | Mathematical content | Lean module / declaration |
|:--- |:--- |:--- |
| General $S$-free intersection cuts | Boundary exit distances (`stepLength`, `invStepLength`), Balas intersection cut theorem, half-space specialization | `PaperLib.Optimization.LatticeFree.IntersectionCut` |
| Extreme points of extended polymatroids | `greedyVec_mem_extremePoints_extendedPolymatroid`, `mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid`, `mem_extremePoints_extendedPolymatroid_iff_exists_greedyVec` | `PaperLib.Optimization.Combinatorial.PolymatroidExtreme` |
| Envelopes and Boolean-hypercube epigraphs | `extendedEnvelope_eq_lovaszExtension`, `continuous_lovaszExtension`, `mem_convexHull_hypercubeEpigraph_iff`, `lovaszExtension_finsetSum` | `PaperLib.Optimization.Combinatorial.ExtendedEnvelope` |
| Sec. 2 (Def. 2.1, Thm. 2.1, `main_R0.tex:204-244`) | `IsClosedConvexSFree`, `intersectionCut_valid_and_violated`, `intersectionCut_mixedInt_valid_and_violated` | [`ChanceProblem.lean`](Papers/arxiv_2609_33946/ChanceProblem.lean) |
| Sec. 3 (**A1**, **A2**, Eq. (3), Eq. (6), `main_R0.tex:247-304`) | `ccpFeasibleSet`, `IsCCPOptimal`, `nonRecourseScenarioSet`, `recourseScenarioSet`, `HasNonemptyScenarios`, `HasCommonRecessionCone`, Farkas dual-cone characterization, `IsDetEquivFeasible`, `isCCPOptimal_iff_exists_detEquivOptimal` | [`ChanceProblem.lean`](Papers/arxiv_2609_33946/ChanceProblem.lean) |
| Sec. 4.1 (Eq. (7), Eq. (8), `main_R0.tex:316-371`) | `IsNonRecourseMIPFeasible`, `chanceMultiRowSet`, `chanceRowSet`, row-wise convex hull inclusion, `mixingKnapsackSet` | [`ChanceProblem.lean`](Papers/arxiv_2609_33946/ChanceProblem.lean) |
| Sec. 4.2.1–4.2.2 (Prop. 4.1, Def. 4.1, Def. 4.2, Prop. 4.2, `main_R0.tex:381-452`) | `submodularReqFn`, `epmSet`, `extendedEnvFn`, `mem_convexHull_hypercubeEpigraph_submodularReqFn_iff`, Note 1 counterexample & repair | [`SubmodularEnvelope.lean`](Papers/arxiv_2609_33946/SubmodularEnvelope.lean) |
| Sec. 4.2.3 (Lem. 4.1, Lem. 4.2, Thm. 4.1, Eq. (12), Eq. (13), `main_R0.tex:455-516`) | `submodularHalfspace`, `isClosedConvexSFree_submodularBoxedHalfspace`, `submodularIntersectionCut_valid_and_violated`, `submodularIntersectionCut_of_lt_extendedEnvFn`, Note 2 counterexamples & unboxed repair | [`SubmodularCut.lean`](Papers/arxiv_2609_33946/SubmodularCut.lean) |
| Rem. 4.1, Sec. 6.1, App. EC.1.1 (Alg. 1, Alg. 3, Alg. 4, `main_R0.tex:519-535`, `729-770`, `1503-1587`) | `concaveOn_submodularRayResidual`, `lovaszGreedyPair`, `sepCutSAStepOfEquiv`, `not_sepCutSAIsCutFound_iff_extendedEnvFn_le`, Note 3 Newton counterexample | [`SubmodularSeparation.lean`](Papers/arxiv_2609_33946/SubmodularSeparation.lean) |
| Sec. 4.3 (Def. 4.3, Prop. 4.3, Rem. 6.1, Lem. 4.3, Lem. 4.4, Thm. 4.2, `main_R0.tex:538-632`, `821-827`) | `IsSupermodular`, `IsModularSetFn`, `IsProbCover`, `IsMinimalProbCover`, `modularCoverFn`, `coverHalfspace`, `coverProdHalfspace`, `modularIntersectionCut_valid_and_violated` | [`ModularCut.lean`](Papers/arxiv_2609_33946/ModularCut.lean) |
| Sec. 6.2 & App. EC.1.2 (Alg. 2, Alg. 5, Alg. 6, `main_R0.tex:775-816`, `1589-1646`) | `violationDepth`, `greedyMinimalCover`, `sepCutMA_valid_and_violated`, Note 5 counterexample & uniform-probability optimality | [`ModularSeparation.lean`](Papers/arxiv_2609_33946/ModularSeparation.lean) |
| Sec. 5 (Eq. (17), Prop. 5.1, Eq. (18), `main_R0.tex:634-716`) | `dualCone`, `recourseChanceSet`, `recourseVal`, `recourseSliceSet`, `recourseVal_feasible_bddBelow_attained`, slice transfer, `recourseModularIntersectionCut_valid_and_violated`, Note 4 counterexample & shifted-value repair (`shiftedRecourseVal`, `recourseShiftedSubmodularIntersectionCut_valid_and_violated`) | [`RecourseCut.lean`](Papers/arxiv_2609_33946/RecourseCut.lean) |
| Sec. 7.1, Sec. 7.4, App. EC.2 (Eq. (21), Eq. (22), `main_R0.tex:839-895`, `1144-1228`, `1649-1691`) | `nrConstraintMatrix`, `recourseSupplyScenarioSet`, `mem_ccpFeasibleSet_recourseSupply_iff`, reduction to deterministic `(T, W)` with **A1**/**A2**, `normalizedPerfScore`, `perfProfileCDF`, `clippedDeliveryRate`, `floor_seven_tenths_lt`, `ecCovMatrix`, `posSemidef_ecCovMatrix` | [`NumericalFormulations.lean`](Papers/arxiv_2609_33946/NumericalFormulations.lean) |
| Joint non-degenerate intended-domain witnesses | Explicit finite-dimensional joint witnesses for submodular, modular, and shifted-recourse intersection cuts | [`IntendedDomainWitnesses.lean`](Papers/arxiv_2609_33946/IntendedDomainWitnesses.lean) |

## Verification

From the repository root:

```bash
lake build --no-ansi -q
lake exe runLinter --no-build Papers.arxiv_2609_33946.ChanceProblem \
  Papers.arxiv_2609_33946.SubmodularEnvelope Papers.arxiv_2609_33946.SubmodularCut \
  Papers.arxiv_2609_33946.SubmodularSeparation Papers.arxiv_2609_33946.ModularCut \
  Papers.arxiv_2609_33946.ModularSeparation Papers.arxiv_2609_33946.RecourseCut \
  Papers.arxiv_2609_33946.NumericalFormulations Papers.arxiv_2609_33946.IntendedDomainWitnesses
lake exe axioms --module Papers.arxiv_2609_33946.IntendedDomainWitnesses \
  --module Papers.arxiv_2609_33946.SubmodularSeparation \
  --module Papers.arxiv_2609_33946.ModularSeparation \
  --module Papers.arxiv_2609_33946.NumericalFormulations
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```
