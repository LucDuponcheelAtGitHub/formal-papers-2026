# A Cubic Underestimator for Deterministic Global Optimization (`arXiv:2610.33836`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krishan Kumar and Ishan Bajaj,
*A Cubic Underestimator for Deterministic Global Optimization* (`arXiv:2610.33836v1`, 2026-10-24;
source in `Main_format.tex`).

## Formalization Notes

Reference source: Krishan Kumar and Ishan Bajaj, *A Cubic Underestimator for Deterministic Global
Optimization* (`arXiv:2610.33836v1`, 2026-10-24; compiled LaTeX in
`Main_format.tex`).

### 1. Sufficient Condition for Edge-Concavity (Section 3, Theorem 2)

- **Source location**: `Main_format.tex`, Section 3, Theorem 2 (eq. (3.7)).
- **Note**: Theorem 2 asserts that for any fixed $x \in P$, selecting
  $$\Theta \ge \max\left\{L,\; \frac{3}{5} \frac{\max_{1 \le i \le n} \frac{\partial^2 f}{\partial x_i^2}(x)}{\omega(P)}\right\}$$
  guarantees that the cubic underestimator
  $m_x(y) = f(x) + \langle \nabla f(x), y - x \rangle + \frac{1}{2}\langle \nabla^2 f(x)(y - x), y - x \rangle - \frac{\Theta}{6}\|y - x\|^3$
  is edge-concave on the box $P$. This implication does not hold whenever $P$ is strict and at least
  one diagonal Hessian entry $\frac{\partial^2 f}{\partial x_i^2}(x)$ is strictly positive. Along
  the $i$-th coordinate segment $t \mapsto m_x(x + (t - x_i)e_i)$ passing through $x \in P$, the
  cubic term $-\frac{\Theta}{6}|t - x_i|^3$ vanishes to third order at $t = x_i$, so the quadratic
  term $\frac{1}{2}\frac{\partial^2 f}{\partial x_i^2}(x)(t - x_i)^2$ dominates sufficiently close
  to $x_i$ and makes the slice locally strictly convex for every $\Theta \ge 0$. In the paper's proof,
  passing from the concavity inequality (3.9) to (3.11) bounds $-\frac{\Theta}{6}\|y + t_2 e_i - x\|^3$
  and $-\frac{\Theta}{2}\|y + t_2 e_i - x\|(y_i + t_2 - x_i)(t_1 - t_2)$ above by positive diameter
  powers rather than bounding them below, which checks a weaker necessary inequality instead of
  concavity.
- **Verified Lean counterexample** (`Optimization.not_thm_edgeconcavity_counterexample` and
  `Optimization.not_thm_edgeconcavity_forall` in
  [`CubicUnderestimator.lean`](Papers/arxiv_2610_33836/CubicUnderestimator.lean)): Take $n = 2$, the strict box
  $P = [-1, 1]^2$, the smooth function $f(y_0, y_1) = y_0^2 + y_0^3 / 6$, Lipschitz-Hessian
  constant $L = 1 > 0$ (`TauCeti.HasLipschitzHessianOn 1 f P`), and expansion point
  $x = (0, 0) = x^M \in P$. Here $\frac{\partial^2 f}{\partial x_0^2}(0) = 2$,
  $\frac{\partial^2 f}{\partial x_1^2}(0) = 0$, and $\omega(P) = \sqrt{8}$, so
  `Optimization.paperEdgeConcaveThetaThreshold 1 f P 0 = 1`, yet `Optimization.cubicUnderestimator f P Θ 0`
  fails edge-concavity on $P$ for every $\Theta \ge 1$. More generally,
  `Optimization.not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag` shows failure on any strict box
  $P$ whenever $\Theta \ge 0$, $x \in P$, and some diagonal entry
  $\frac{\partial^2 f}{\partial x_i^2}(x) > 0$.
- **Amended characterization**: For any strict box $P$, $x \in P$, and $\Theta \ge 0$,
  `Optimization.cubicUnderestimator f P Θ x` is edge-concave on $P$ if and only if
  $\frac{\partial^2 f}{\partial x_i^2}(x) \le 0$ for all $i \in \{1, \dots, n\}$
  (`Optimization.cubicUnderestimator_isEdgeConcaveOn_iff`). As noted in Remark 4, the
  order-three pointwise and Hausdorff convergence theorems in Section 4 do not require
  edge-concavity and remain unaffected.

### 2. Unconditional Lower-Bound Validity of Algorithm 2 (Section 5, Algorithm 2)

- **Source location**: `Main_format.tex`, Section 5, Algorithm 2.
- **Note**: Algorithm 2 sets $\Theta$ using Theorem 2's threshold (eq. (3.7))
  at the box midpoint $x^M$ and returns
  $LB(P) = \min_{v \in V(P)} m_{x^M}(v)$ as a valid lower bound on $\min_{y \in P} f(y)$. Because
  $m_{x^M}$ fails edge-concavity on $P$ whenever some $\frac{\partial^2 f}{\partial x_i^2}(x^M) > 0$,
  its minimum over $V(P)$ need not lower-bound $m_{x^M}$ on $P$ or $\min_{y \in P} f(y)$.
- **Verified Lean counterexample** (`Optimization.not_cecuVertexLowerBound_valid` and
  `Optimization.not_cecuVertexLowerBound_valid_forall` in
  [`BranchAndBound.lean`](Papers/arxiv_2610_33836/BranchAndBound.lean)): Take $n = 2$, $P = [-1, 1]^2$, and
  $f(y_0, y_1) = 10 y_0^2 + y_0^3 / 6$. Section 5.1's third-derivative Frobenius estimate yields
  $L_P = 1 > 0$ (`TauCeti.HasLipschitzHessianOn 1 f P`), and Algorithm 2 computes
  $\Theta = 12 / \sqrt{8}$ and evaluates $m_{(0,0)}(v) = 8$ at each of the four vertices
  $v \in \{(\pm 1, \pm 1)\}$, returning `Optimization.cecuVertexLowerBound f P 1 = 8 > 0 = f P.midpoint`.
  Thus `sInf (f '' P) < cecuVertexLowerBound f P 1`.
- **Verified resolutions**:
  1. When all diagonal Hessian entries at the midpoint satisfy
     $\frac{\partial^2 f}{\partial x_i^2}(x^M) \le 0$ (for example, in Example 1 where
     $\nabla^2 f(0) = 0$), Algorithm 2 yields a valid lower bound
     (`Optimization.cecuVertexLowerBound_le_sInf_of_diag_nonpos`).
  2. For general $C^2$ objectives with Lipschitz Hessians, two unconditional repairs are proved
     valid and integrated into Algorithm 1 (`Optimization.BranchBoundInvariant`): the exact cubic
     infimum `Optimization.exactCubicLowerBound` (with relaxation gap
     `((L + Θ) / 48) * diam(P) ^ 3`, proved in `Optimization.sInf_sub_exactCubicLowerBound_le`) and
     the diagonally truncated vertex minimum `Optimization.repairedVertexLowerBound`
     (`Optimization.repairedVertexLowerBound_le_sInf`), which replaces each positive diagonal
     quadratic term using `Optimization.diagTruncCubicUnderestimator` and agrees with Algorithm 2
     whenever $\forall i, \frac{\partial^2 f}{\partial x_i^2}(x^M) \le 0$.

## Source & Attribution

- **Title**: *A Cubic Underestimator for Deterministic Global Optimization*
- **Author(s)**: Krishan Kumar, Ishan Bajaj
- **Copyright**: Copyright © 2026 Krishan Kumar, Ishan Bajaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33836 (`arXiv:2610.33836v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical theorems in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or open
conjecture assumptions:

- **Included**: Sections 2–5 (notation and Taylor remainder bounds, cubic underestimator and
  overestimator validity, edge-concavity characterization and vertex minimization, pointwise and
  Hausdorff order-three convergence, maximum-separation bounds, spatial branch-and-bound soundness
  and termination gap, Frobenius third-derivative Hessian Lipschitz estimation, and Example 1) and
  Section 6's data-profile definition and analytical properties (eq. (6.1)).
- **Source discrepancies**: Section 3 Theorem 2 and Section 5 Algorithm 2 contain mathematical
  statement discrepancies; both are documented with compiling Lean counterexamples on strict boxes
  satisfying every standing assumption of the paper, alongside sharp necessary-and-sufficient
  characterizations and unconditional repairs in `## Formalization Notes`.
- **Outside formal scope**: The empirical software benchmarks in Sections 6.1–6.3 (`MATLAB R2024a`,
  `C++/GiNaC`, and `GAMS/CONOPT` runtimes and node counts over 130 external test problems) are not
  reproduced in Lean.

## Module Structure

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Umbrella export | [`Papers.arxiv_2610_33836`](Papers/arxiv_2610_33836/) | Re-exports all three modules below |
| Sections 2–3 | [`CubicUnderestimator.lean`](Papers/arxiv_2610_33836/CubicUnderestimator.lean) | Taylor remainder bounds (Lemma 1), cubic estimators (Definition 1, Theorem 1), edge-concavity refutation and iff characterization (Theorem 2), vertex minimization (Remark 1) |
| Section 4 | [`ConvergenceAnalysis.lean`](Papers/arxiv_2610_33836/ConvergenceAnalysis.lean) | Pointwise and `O(‖y - x‖ ^ 3)` bounds (Lemma 2), pointwise and Hausdorff order-three convergence (Theorems 3–4), midpoint constants (`(L + Θ) / 48`, Remarks 2–3), maximum separation (Proposition 1), `Θ = L` specialization (Remark 4) |
| Sections 5–6 | [`BranchAndBound.lean`](Papers/arxiv_2610_33836/BranchAndBound.lean) | Frobenius $D^3 f$ bound (Section 5.1, eq. (5.1)), Algorithm 2 counterexample and unconditional repairs, Algorithm 1 invariance/bisection/gap soundness, Example 1, data profiles (Section 6.2, eq. (6.1)) |
