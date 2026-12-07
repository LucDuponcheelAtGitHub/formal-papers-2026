# Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Keiya Sakabe, *"Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

1. **Missing `x_0 = 0` hypothesis in inline geometric-programming dual estimation bounds (`main.tex`, Section 5.3, lines 1324–1328)**
   - **Compiled statement**: Immediately after `\label{prop:geometric}`, lines 1324–1328 state:
     > From `\cref{cor:NAG-detection}`, $p^\star$ can be estimated by
     > $$\left\|p^{(k)} - p^\star\right\|^2 \le B_k(f(x_0) - \log c_{\mathrm{min}}), \qquad \left\|q^{(k)} - p^\star\right\|^2 \le \tilde B_k(f(x_0) - \log c_{\mathrm{min}}).$$
   - **Note**: `\cref{cor:NAG-detection}` (lines 1260–1268) assumes the zero initialization $x_0 = 0$, whereas `prop:geometric` and lines 1324–1328 write $f(x_0)$ for an arbitrary $x_0 \in \mathbb{R}^n$ without specifying $x_0 = 0$ and omit the boundary term $\|x_0\|\|\nabla f(x_0)\|$ from `\cref{prop:boundeddual}`. Because $f$ can be lower-unbounded, $f(x_0) - \log c_{\mathrm{min}}$ can be strictly negative when $x_0 \neq 0$ while $\|p^{(k)} - p^\star\|^2 \ge 0$, $\|q^{(k)} - p^\star\|^2 \ge 0$, and $B_k, \tilde B_k > 0$.
   - **Formalized counterexample**: `Papers.arxiv_2602_08618.exists_geomProg_nonzero_init_counterexample` in [`GeometricConvergence.lean`](Papers/arxiv_2602_08618/GeometricConvergence.lean) exhibits $f(x) = \log(\mathrm{e}^x + \mathrm{e}^{2x})$ on $\mathbb{R}^1$ ($c = (1, 1)$, $\Omega = \{1, 2\}$, $c_{\min} = 1$, $L_\Omega = 4$, $A_k = k(k+1)/L_\Omega$, $x_0 = -2$) satisfying all standing assumptions, for which $f(x_0) - \log c_{\min} = \log(\mathrm{e}^{-2} + \mathrm{e}^{-4}) < 0$ and both literal inequalities fail at $k = 1$.
   - **Formalized repairs**:
     - With $x_0 = 0$: `geomProg_nagPSeq_sub_minNormPoint_sq_le_zero` and `geomProg_nagQSeq_sub_minNormPoint_sq_le_zero`.
     - For general $x_0 \in E$ (adding $\|x_0\|\|\nabla f(x_0)\|$ from `\cref{prop:boundeddual}`): `geomProg_nagPSeq_sub_minNormPoint_sq_le` and `geomProg_nagQSeq_sub_minNormPoint_sq_le`.

## Source & Attribution

- **Title**: *Nesterov's accelerated gradient for unbounded convex functions finds the minimum-norm point in the dual space*
- **Author(s)**: Keiya Sakabe
- **Copyright**: Copyright © 2026 Keiya Sakabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.08618 (`arXiv:2602.08618v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers Sections 2–5, Appendix A, and the analytical problem setups and 2D examples of Section 6 (`main.tex` of `arXiv:2602.08618v1`) in `namespace Papers.arxiv_2602_08618` over canonical Hilbert / Euclidean carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.HasLipschitzGrad`, `TauCeti.fenchelConjugate`, `TauCeti.logLaplace`, `Convex.affineDim`, `Convex.IsFacet`, `bregmanDivergence`). The plotted C++/gnuplot empirical trajectories in Section 6 (Figs. 1–2) are outside deductive scope.
- **Discrepancies**: See `## Formalization Notes` for one minor initialization-hypothesis discrepancy in the inline geometric-programming dual-estimation bounds of Section 5.3 (`main.tex:1326–1327`) and its verified repair.

## Module Map

| Module | Source Coverage | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2602_08618.Defs`](Papers/arxiv_2602_08618/Defs.lean) | Core definitions (§2–§5) | `IsSmoothConvex`, `dualDomain`, `dualDiv`, `minNormPoint`, `shiftedObj`, `HasDualUpperBound`, `gdSeq`, `gdAvgDisp`, `IsAmdSol`, `IsNagSol`, `IsNagStepSize`, `IsNagMethod`, `IsNagMethodTwo`, `nagPSeq`, `nagQSeq`, and coefficients |
| [`Papers.arxiv_2602_08618.Preliminaries`](Papers/arxiv_2602_08618/Preliminaries.lean) | §2 | Tangent convexity, smoothness equivalences, gradient norm bound, dual divergence, `closure (dom f^\ast) = closure (range \nabla f)`, and minimum-norm properties (`prop:pg` (a)–(f)) |
| [`Papers.arxiv_2602_08618.GradientDescent`](Papers/arxiv_2602_08618/GradientDescent.lean) | §3 | Mirror-descent proximal equivalence, `O(k^{-1})` mirror descent rate, gradient descent / displacement norm minimization (`thm:gradientdescent`, `cor:gradientdescent`, `q_k` theorem), bounded-dual detection (`cor:gd-detection`) |
| [`Papers.arxiv_2602_08618.AmdOde`](Papers/arxiv_2602_08618/AmdOde.lean) | §4.1 & §4.2 setup | Global `C^1([0, \infty))` existence/uniqueness of the AMD ODE, Lyapunov energy monotonicity, `O(t^{-2})` value convergence (`prop:AMF_value`), and specialization to the NAG ODE |
| [`Papers.arxiv_2602_08618.ContinuousAMD`](Papers/arxiv_2602_08618/ContinuousAMD.lean) | §4.2 | Primal–dual ODE equivalence (`thm:correspondence`), `O(t^{-2})` velocity and displacement rates (`thm:correspondence-p`, `thm:correspondence-q`), 1D tightness example (`eg:tight`) |
| [`Papers.arxiv_2602_08618.ContinuousPrimal`](Papers/arxiv_2602_08618/ContinuousPrimal.lean) | §4.3 | Continuous primal Lyapunov energy (`lem:energy_continuous`), `O(t^{-2})` shifted objective convergence (`prop:NAG_value_continuous`), weak `p(t)` bounds (`prop:weak`), improved `q(t)` constant (`thm:NAG_continuous-q`) |
| [`Papers.arxiv_2602_08618.DiscreteNAG`](Papers/arxiv_2602_08618/DiscreteNAG.lean) | §5.1, §5.2 (part 1), §5.4.1–5.4.2, App. A | Nesterov and quadratic step schedules, equivalence of 3-sequence and 2-sequence NAG, discrete energy monotonicity, shifted objective convergence (`thm:NAG_value_discrete`), and `p^{(k)}` rates (`thm:NAG_discrete`) |
| [`Papers.arxiv_2602_08618.DiscreteDisplacement`](Papers/arxiv_2602_08618/DiscreteDisplacement.lean) | §5.2 (part 2), §5.4.3, App. A | Displacement `q^{(k)}` convergence (`thm:NAG_discrete-q`), `O(k^{-2})` and `O(k^{-2} \log k)` rates, unboundedness detection (`cor:NAG-detection`), two-stage gradient norm bound, explicit `quadASeq` coefficient bounds |
| [`Papers.arxiv_2602_08618.GeometricProgramming`](Papers/arxiv_2602_08618/GeometricProgramming.lean) | §5.3 (`prop:geometric`, `prop:geometric-diameter`) | Unconstrained geometric programming smoothness, Newton polytope dual domain, `f^\star \le -\log c_{\min}`, facet-gap positivity, and suboptimality–diameter trade-off |
| [`Papers.arxiv_2602_08618.GeometricConvergence`](Papers/arxiv_2602_08618/GeometricConvergence.lean) | §5.3 (`thm:geometric-g`, L1324–L1328), §6 | `O(k^{-2} \log^2 k)` shifted-objective convergence, `m = 0` degenerate companion, inline dual estimation counterexample/repair for `x_0 \ne 0`, and 2D GP witness |
| [`Papers.arxiv_2602_08618.EllipsoidObjective`](Papers/arxiv_2602_08618/EllipsoidObjective.lean) | §6 (`\label{eqn:ellipsoid}`, Footnote 4) | Ellipsoid projection objective smoothness, convexity, Fenchel conjugate, ellipsoid dual domain, `f^\star \le 0`, and concrete 2D diagonal ellipsoid witness |

## Verification

- Umbrella target: `Papers.arxiv_2602_08618` (`lake build`, `lake exe runLinter`, `lake exe module-system`, `lake exe axioms --module 'Papers.arxiv_2602_08618'`).
