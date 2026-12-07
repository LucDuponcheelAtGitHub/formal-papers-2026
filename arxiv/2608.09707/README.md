# `arxiv-2608.09707`: Input Convex Neural Networks as Surrogates in Mathematical Optimisation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory and optimization models from:

> **Yu Liu, Jan Kronqvist, and Fabricio Oliveira**, *Input convex neural networks as surrogates in mathematical optimisation* (`arXiv:2608.09707`, staged source `main.tex`).

All public declarations reside in `namespace Optimization`.

---

## Formalization Notes

Staged source: `main.tex` (Yu Liu, Jan Kronqvist, and Fabricio Oliveira, *Input convex neural networks as surrogates in mathematical optimisation*, `arXiv:2608.09707`).

Two statement discrepancies identified in the compiled LaTeX source are documented below together with compiling nondegenerate `Fin 2` Lean counterexamples and sharp amended theorems, verified under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

### Note 1: Epigraph Embedding Validity Under Nondecreasing Objective and Constraints

1. **Source location (`main.tex`, Section 4.1, lines 412–425)**:
   - Definition 1 (`\label{def:validity}`, lines 413–417):
     > *"The epigraph embedding `\eqref{eq:icnn-full}` is valid with respect to the original problem `\eqref{eq:orig}` if (i) the two problems have the same optimal objective value, and (ii) the optimal solution $(x^*, y^*)$ of `\eqref{eq:icnn-full}` satisfies $y^* = \hat{f}(x^*)$, i.e., the ICNN constraint is active at optimality."*
   - Lines 424–425:
     > *"If the equality $y = \hat{f}(x)$ in `\eqref{eq:orig}` can be equivalently replaced by $y \geq \hat{f}(x)$, that is, if the replacement preserves both conditions (i) and (ii) of Definition `\ref{def:validity}`, then the epigraph embedding `\eqref{eq:icnn-full}` is valid. This holds, for instance, when $h$ and $g$ are non-decreasing in $y$, since any slack in $y \geq \hat{f}(x)$ can then be removed without worsening the objective or violating feasibility."*

2. **Mathematical explanation**:
   - When $h(x, y)$ and $g(x, y)$ are merely nondecreasing in $y$ (for instance, when $h$ is independent of $y$ and $g$ does not bind $y$ from above), optimal objective values match and any slack in $y^* \ge \hat{f}(x^*)$ can be removed by setting $y^* = \hat{f}(x^*)$ without worsening the objective or violating feasibility (`IsEpigraphValidWeak`).
   - However, strict condition (ii) — interpreted across every optimal solution $(x^*, y^*)$ of the epigraph embedding (`IsEpigraphValid`) — need not hold because slack points $(x^*, y^*)$ with $y^* > \hat{f}(x^*)$ remain optimal whenever $h(x^*, y^*) = h(x^*, \hat{f}(x^*))$ and $g(x^*, y^*) \le 0$. Strict validity (`IsEpigraphValid`) holds when $h(x, \cdot)$ is strictly increasing (`StrictMono`) and $g(x, \cdot)_j$ is nondecreasing (`Monotone`).

3. **Compiling Lean counterexample (`Papers/arxiv_2608_09707/EpigraphValidity.lean`)**:
   - `Optimization.exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2`: constructs the nonconstant ReLU ICNN $\hat{f}(x_0, x_1) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1)$ over $[0, 1]^2$ with $h(x, y) = x_0$ and $g(x, y) = -1$ (both nondecreasing in $y$), proving `IsEpigraphValidWeak h g l u net`, showing that $((0, 0), h_{\mathrm{fwd}}(0, 0), 1)$ is optimal for the epigraph embedding with $1 \ne 0 = \hat{f}(0, 0)$, and concluding `¬ IsEpigraphValid h g l u net`.

4. **Amended Lean theorems (`Papers/arxiv_2608_09707/EpigraphValidity.lean`)**:
   - `Optimization.isEpigraphValidWeak_of_monotone`: under `net.IsNonnegWeights`, nondecreasing `h x` and nondecreasing `g x · j` unconditionally imply `IsEpigraphValidWeak h g l u net`.
   - `Optimization.isEpigraphValid_of_strictMono`: under `net.IsNonnegWeights`, strictly increasing `h x` and nondecreasing `g x · j` unconditionally imply strict `IsEpigraphValid h g l u net`.

---

### Note 2: Unguarded Relative Optimality Gap at Zeros of $\hat{f}$ in Branch-and-Bound Termination

1. **Source location (`main.tex`, Section 4.3, lines 576–578, 599–603, and 635–637)**:
   - Lines 576–578:
     > *"If the relative gap $\epsilon$ is within a prescribed tolerance $\tau$, i.e., $\epsilon = \frac{|z_K^* - \hat{f}(x^*)|}{|\hat{f}(x^*)|} \le \tau$, the corresponding solution is accepted."*
   - Lines 635–637:
     > *"Since the ICNN is continuous and piecewise linear, the concave envelope converges uniformly to $\hat{f}$ as the subproblem domains shrink, ensuring that the relative gap $\epsilon$ eventually falls below any $\tau > 0$. Combined with the pruning rules, this guarantees finite termination."*

2. **Mathematical explanation**:
   - Uniform convergence of the concave envelope $\overline{z}$ to $\hat{f}$ drives the absolute gap $|z_K^* - \hat{f}(x^*)|$ uniformly to $0$, which implies $|z_K^* - \hat{f}(x^*)| / |\hat{f}(x^*)| \to 0$ when $|\hat{f}|$ is bounded away from zero on $\mathcal{X}$.
   - However, if a subproblem relaxation optimum $(x^*, z_K^*)$ occurs at a root $\hat{f}(x^*) = 0$ with positive envelope gap $z_K^* > 0$, then $|\hat{f}(x^*)| = 0$, so the relative gap ratio $|z_K^* - \hat{f}(x^*)| / |\hat{f}(x^*)|$ has a zero denominator and the multiplicative tolerance test $|z_K^* - \hat{f}(x^*)| \le \tau |\hat{f}(x^*)|$ fails for every $\tau \ge 0$. When a non-dyadic root such as $x_0 = 1/3 \in [0, 1]$ lies strictly in the interior of bisected intervals at every depth, this zero-denominator obstruction recurs at every finite depth of the branch-and-bound tree.

3. **Compiling Lean counterexample (`Papers/arxiv_2608_09707/BranchAndBound.lean`)**:
   - `Optimization.exists_bb_relGap_nontermination_at_zero_fin2`: constructs the nonconstant ReLU ICNN $\hat{f}(x_0, x_1) = \mathrm{relu}(x_0 - 1/3) + \mathrm{relu}(x_1)$ over $[0, 1]^2$ with $g(x, y) = (1/3 - x_0, y - 10)$ and $h(x, y) = 3 x_0 + 3 x_1 - 2 y$, proving that at every bisection depth $d + 1$ there exists a reachable sub-box straddling $x_0 = 1/3$ whose unique relaxation minimizer is $(x^*, y^*) = ((1/3, 0), \overline{z}(1/3, 0))$ with $\hat{f}(x^*) = 0 < y^*$, strictly smaller objective than the true optimum $1$ (preventing bound pruning), and failure of $|y^* - \hat{f}(x^*)| \le \tau |\hat{f}(x^*)|$ for every $\tau \in \mathbb{R}$.

4. **Amended Lean theorems (`Papers/arxiv_2608_09707/BranchAndBound.lean`)**:
   - `Optimization.bb_finite_termination_bbGapNorm`: finite termination for all $\tau > 0$ using the normalized gap `Optimization.bbGapNorm zK fVal = |zK - fVal| / max 1 |fVal|`.
   - `Optimization.bb_finite_termination_bbGapRel_of_pos`: finite termination for all $\tau > 0$ under the original relative gap `Optimization.bbGapRel` when `∃ c > 0, ∀ x ∈ boxSet l₀ u₀, c ≤ |net.evalScalar Real.relu x|`.
   - `Optimization.bb_multiSurrogate_finite_termination_bbGapNorm`: finite termination for stacked multi-surrogate problems under the worst-case normalized gap `Finset.univ.sup' ... bbGapNorm`.

## Source & Attribution

- **Title**: *Input convex neural networks as surrogates in mathematical optimisation*
- **Author(s)**: Yu Liu, Jan Kronqvist, Fabricio Oliveira
- **Copyright**: Copyright © 2026 Yu Liu, Jan Kronqvist, Fabricio Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09707 (`arXiv:2608.09707v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the mathematical formulations, structural theorems, and analytical arguments of Sections 2–4 (Big-$M$ MILP and LP relaxations for FNNs and ICNNs, epigraph equivalence and direct minimization exactness, epigraph embedding validity, lifted box concave envelopes, the convex-hull strongest continuous relaxation, multi-surrogate stacking, and branch-and-bound convergence and termination), together with the exact optimization formulations, nondegenerate instantiations, epigraph/relaxation analyses, and vertex-scaling theorems for all three Section 5 case studies (`FoodAidSpec`, `OilRoutingSpec`, `WineBlendingSpec`).
- **Outside formal scope**: Empirical neural-network training runs, solver wall-clock/node-count benchmarks (Section 5 Tables 1–7), and the numerical illustration plot (`fig_lp_gap`) are computational experiments and are not executed or verified inside Lean.
- **Formalization notes**: Two compiled-source statement discrepancies are documented in `## Formalization Notes`, each paired with a compiling nondegenerate `Fin 2` counterexample and sharp amended theorems.

---

## Module Architecture

| Module | Lines | Mathematical scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2608_09707.lean`](Papers/arxiv_2608_09707/) | 63 | Pure re-export umbrella for the package |
| [`Defs.lean`](Papers/arxiv_2608_09707/Defs.lean) | 1,006 | Coordinate boxes, vertices, widths, bisections, concave envelopes, embedded optimization and epigraph validity predicates, Big-$M$ MILP/LP formulations, augmented envelope relaxation, multi-surrogate stacking, BB nodes/gaps, and Section 5 case-study structures |
| [`ConcaveEnvelope.lean`](Papers/arxiv_2608_09707/ConcaveEnvelope.lean) | 714 | Box extreme-point characterizations (`2 ^ n` vertices), multilinear convex weights and LP attainment, concave envelope properties for convex functions and ReLU `Ficnn`s, convex-hull strongest continuous relaxation, and multi-surrogate stacking |
| [`MipRelaxation.lean`](Papers/arxiv_2608_09707/MipRelaxation.lean) | 956 | FNN and ICNN Big-$M$ MILP exactness, fixed-input zero-gap LP relaxation exactness, epigraph connection, unconditional direct-minimization infimum equality and attainment, and strict LP underestimation witnesses |
| [`EpigraphValidity.lean`](Papers/arxiv_2608_09707/EpigraphValidity.lean) | 1,256 | Epigraph embedding and Big-$M$ LP relaxation projections, weak and strict validity criteria under monotone and strictly monotone objectives, strongest continuous relaxation objective ordering, and `Fin 2` witnesses (including Note 1) |
| [`BranchAndBound.lean`](Papers/arxiv_2608_09707/BranchAndBound.lean) | 1,260 | Box bisection partitioning and vertex inheritance, `2 ^ (-m)` max-width contraction under `selectBranchVar`, uniform convergence of the concave envelope, pruning soundness, root-node termination, normalized and positive-bounded finite termination (including multi-surrogate), concrete `BBNode 2` / `BBNode 11` evaluations, and Note 2 counterexample |
| [`CaseStudies.lean`](Papers/arxiv_2608_09707/CaseStudies.lean) | 1,156 | Formulations, nondegenerate concrete instantiations, epigraph validity/invalidity witnesses, and vertex-scaling theorems for humanitarian food aid (`FoodAidSpec`), oil well routing (`OilRoutingSpec`), and wine blending (`WineBlendingSpec`) |
| **Total** | **6,411** | **7 Lean 4 modules (`0` `sorry`)** |

---

## Reused Mathematical Infrastructure

* **`Mathlib`**: Convexity and concavity (`ConvexOn`, `ConcaveOn`, `convexHull`, `Set.extremePoints`), compactness and uniform continuity (`IsCompact.uniformContinuousOn_of_continuous`), order extrema (`IsLeast`, `IsGreatest`, `IsMinOn`, `sInf`, `sSup`), and finite sums/products.
* **`TauCeti`**: `TauCeti.Neuromanifold.MLPSpec` (`Parameters`, `evalPrefix`, `realize`) from `TauCeti.Geometry.Neuromanifold.MLP.Basic`.
* **`PaperLib`**:
  - `Optimization.Ficnn` (`evalHidden`, `preAct`, `eval`, `evalScalar`, `totalHiddenNeurons`, `IsNonnegWeights`, `convexOn_evalScalar_relu`) and `Optimization.IsReluBigMNeuron` / `Optimization.IsMlpBigMFeasible` from `PaperLib.Optimization.InputConvexNetwork.Basic`.
  - `Optimization.Ficnn.HiddenState`, `Optimization.Ficnn.epigraphOutput`, `Optimization.Ficnn.IsEpigraphHidden`, and `Optimization.Ficnn.eval_le_of_isEpigraphFeasible` from `PaperLib.Optimization.InputConvexNetwork.Epigraph`.
  - `Convex.IsConvexMinorantOn` and `Convex.IsConvexEnvelopeOn` from `PaperLib.Analysis.Convex.ConvexEnvelope`.

---

## Source Correspondence (`main.tex`)

| Source item | Lean module | Key declaration(s) (`Optimization.*`) |
|:--- |:--- |:--- |
| Section 2.1, Eq. `\label{eq:nn_mip}` | `Defs`, `MipRelaxation` | `IsFnnMipFeasible`, `IsFnnLpRelaxFeasible`, `evalPrefix_eq_of_isFnnMipFeasible`, `realize_eq_of_isFnnMipFeasible`, `exists_isFnnMipFeasible_of_bounds`, `exists_isFnnMipFeasible_iff`, `isFnnMipFeasible_subset_isFnnLpRelaxFeasible` |
| Section 2.2, Eqs. `\label{eq:fcicnn}`, `\label{icnn_lp}` | `MipRelaxation` | `Ficnn.isLeast_epigraphOutput`, `Ficnn.isLeast_epigraphFeasible` (building on `PaperLib.Optimization.InputConvexNetwork`) |
| Section 2.3, Eq. `\label{eq:orig}` | `Defs` | `boxSet`, `origFeasible` |
| Section 3.1, Eq. `\label{eq:icnn_mip}` | `Defs`, `MipRelaxation` | `Ficnn.IsMipFeasible`, `Ficnn.IsLpRelaxFeasible`, `Ficnn.PreActInBounds`, `Ficnn.evalHidden_eq_of_isMipFeasible`, `Ficnn.evalScalar_eq_of_isMipFeasible`, `Ficnn.exists_isMipFeasible_of_preActInBounds`, `Ficnn.exists_isMipFeasible_iff_evalScalar` |
| Section 3.2, Proposition 1 | `MipRelaxation` | `Ficnn.isLpRelaxFeasible_to_isEpigraphHidden`, `Ficnn.evalHidden_le_of_isLpRelaxFeasible`, `Ficnn.evalScalar_le_of_isLpRelaxFeasible`, `isLeast_lpRelaxOutput_of_preActInBounds`, `isLeast_mipOutput_of_preActInBounds`, `lpRelaxValue_eq_evalScalar`, `lpRelaxValue_eq_sInf_mip_eq_evalScalar`, `icnn_mip_lp_zero_gap_fixedInput` |
| Section 3.2, Corollary 1 | `MipRelaxation` | `lpRelaxValue_eq_epigraphMin_eq_evalScalar`, `epigraph_from_lpRelaxValue_eq` |
| Section 3.2, Corollary 2 | `MipRelaxation` | `Ficnn.continuous_evalScalar_relu`, `directMin_weighted_sInf_eq`, `directMin_sInf_eq`, `directMin_exists_isLeast` |
| Section 3.3, `\label{sec:icnn_fnn_mip_comparison}` | `MipRelaxation` | `bddBelow_fnnLpRelax_outputs`, `fnn_lpRelax_sInf_le_mip_sInf`, `fnn_lpRelax_sInf_le_mip_sInf_fixedInput`, `exists_fnn_lpRelax_strict_underestimation`, `exists_ficnn_negWeight_lpRelax_underestimation` |
| Section 4.1, Eq. `\label{eq:icnn-full}` & Definition 1 | `Defs`, `EpigraphValidity` | `epigraphEmbFeasible`, `IsEpigraphValid`, `IsEpigraphValidWeak`, `epigraphEmbFeasible_proj_iff`, `isLpRelaxFeasible_to_epigraphEmbFeasible`, `lpRelax_embedded_exact_of_isEpigraphValid`, `IsEpigraphValid.to_weak`, `isEpigraphValidWeak_of_monotone`, `isEpigraphValid_of_strictMono`, `isEpigraphValid_iff_replace_le`, `isEpigraphValidWeak_iff_replace_le`, `orig_isMinOn_of_epigraph_isMinOn`, `exists_isEpigraphValid_fin2`, `exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2` (Note 1), `exists_epigraph_invalid_negObj_fin2`, `exists_epigraph_invalid_lowerBound_fin2` |
| Section 4.2, Definition 2 | `Defs`, `ConcaveEnvelope` | `boxVertex`, `range_boxVertex_eq_extremePoints`, `boxVertex_injective_of_lt`, `ncard_extremePoints_boxSet_of_lt`, `convexHull_range_boxVertex_eq_boxSet` |
| Section 4.2, Proposition 2 (`\label{prop:concave_env}`, `\eqref{eq:concave_env}`) | `Defs`, `ConcaveEnvelope` | `IsConcaveMajorantOn`, `IsConcaveEnvelopeOn`, `concaveEnvAlpha`, `concaveEnvVal`, `concaveEnvLp`, `boxAlpha_mem_concaveEnvAlpha`, `exists_isGreatest_concaveEnvVal`, `le_concaveEnvLp_of_convexOn`, `concaveOn_concaveEnvLp`, `isConcaveEnvelopeOn_concaveEnvLp`, `isConcaveEnvelopeOn_concaveEnvLp_ficnn`, `isConvexEnvelopeOn_neg_concaveEnvLp`, `concaveEnvLp_boxVertex` |
| Section 4.2, Eq. `\label{eq:envelope_relax}` & Theorem 1 | `ConcaveEnvelope`, `EpigraphValidity` | `IsEnvelopeRelaxFeasible`, `projectedEnvelopeSet`, `sandwichGraphRegion`, `graphOnBox`, `exists_concaveEnvAlpha_le_iff_le_concaveEnvLp`, `Ficnn.exists_isEpigraphHidden_le_iff`, `projectedEnvelopeSet_eq_sandwichGraphRegion`, `sandwichGraphRegion_eq_convexHull_graphOnBox`, `projectedEnvelopeSet_eq_convexHull_graphOnBox`, `projectedEnvelopeSet_subset_of_graphOnBox_subset`, `projectedEnvelopeSet_mono`, `outerFeasible`, `sInf_outerFeasible_convex_le_envelope_le_orig`, `exists_strict_sandwich_separation_fin2` |
| Section 4.3, Algorithm 1 & multi-surrogate stacking | `Defs`, `ConcaveEnvelope`, `BranchAndBound` | `selectBranchVar`, `BBNode`, `bbGapRel`, `bbGapNorm`, `bbNodeRelaxFeasible`, `bbChildLeft`, `bbChildRight`, `IsBisectChild`, `IsBisectBoxAt`, `isBisectBoxAt_width_decay`, `Ficnn.uniformContinuousOn_evalScalar_relu`, `tendsto_uniform_concaveEnvLp_evalScalar`, `origFeasible_inter_box_subset_bbNodeRelax`, `prune_infeasible_sound`, `prune_bound_sound`, `prune_exact_feasible`, `bb_partition_global_min`, `root_termination_of_isEpigraphValid`, `bb_finite_termination_bbGapNorm`, `bb_finite_termination_bbGapRel_of_pos`, `bb_multiSurrogate_finite_termination_bbGapNorm`, `multiBoxSet`, `MultiEnvelopeRelaxFeasible`, `card_multiSurrogate_vertices_eq`, `card_multiSurrogate_product_vertices_eq`, `exists_bb_relGap_nontermination_at_zero_fin2` (Note 2), `concreteBBNode2_branch_eval`, `concreteBBNode11_branch_eval` |
| Section 5.2, Food Aid | `Defs`, `CaseStudies` | `FoodAidSpec`, `FoodAidSpec.objective`, `FoodAidSpec.IsFeasible`, `FoodAidSpec.IsEpigraphFeasible`, `FoodAidSpec.epigraph_proj_eq`, `FoodAidSpec.epigraph_sInf_eq`, `FoodAidSpec.epigraph_tight_at_opt`, `FoodAidSpec.epigraph_le_mip_vars`, `exists_foodAidSpec_nondegenerate` |
| Section 5.3, Oil Well Routing | `Defs`, `CaseStudies` | `OilRoutingSpec`, `OilRoutingSpec.objective`, `OilRoutingSpec.IsFeasible`, `OilRoutingSpec.IsEpigraphFeasible`, `OilRoutingSpec.isFeasible_subset_epigraph`, `OilRoutingSpec.exists_epigraph_invalid_witness`, `OilRoutingSpec.vertex_count_scaling` |
| Section 5.4, Wine Blending | `Defs`, `CaseStudies` | `WineBlendingSpec`, `WineBlendingSpec.objective`, `WineBlendingSpec.IsFeasible`, `WineBlendingSpec.IsEpigraphFeasible`, `WineBlendingSpec.blendFeatures_mem_box`, `WineBlendingSpec.epigraph_drops_quality_iff`, `WineBlendingSpec.epigraph_proj_eq_linear`, `WineBlendingSpec.exists_epigraph_invalid_witness`, `WineBlendingSpec.vertex_count_scaling` |
