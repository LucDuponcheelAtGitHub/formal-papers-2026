module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Mariela C. Olguin, Domingo
   A. Tarzia, "Explicit Discrete Solution for Some Optimization Problems and Estimations with
   Respect to the Exact Solution", arXiv:2603.11313 (v1), https://arxiv.org/abs/2603.11313, DOI:
   https://doi.org/10.3390/axioms15030190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11313.Defs
public import Papers.arxiv_2603_11313.MeshIntegrals
public import Papers.arxiv_2603_11313.StateSystems
public import Papers.arxiv_2603_11313.ImprovedSchemes
public import Papers.arxiv_2603_11313.DistributedControl
public import Papers.arxiv_2603_11313.DistributedControlRobin
public import Papers.arxiv_2603_11313.FluxControl
public import Papers.arxiv_2603_11313.FluxControlRobin
public import Papers.arxiv_2603_11313.TemperatureControl
public import Papers.arxiv_2603_11313.TemperatureControlRobin

/-!
# Explicit Discrete Solution for Some Optimization Problems and Estimations (`arXiv:2603.11313v1`)

Lean 4 formalization, under standard Lean axioms, of:

* Julieta Bollati, Mariela C. Olguín, and Domingo A. Tarzia, *"Explicit Discrete Solution for Some
  Optimization Problems and Estimations with Respect to the Exact Solution"*, `arXiv:2603.11313v1`
  (DOI: `https://doi.org/10.3390/axioms15030190`, *Axioms* 15 (2026), 190).

## Scope and module layout

All mathematical sections of `arXiv:2603.11313v1` (Sections 1–5 and 7; Section 6 consists of
numerical plots and tables illustrating Sections 2–5) are formalized under standard Lean axioms on
the rectangular domain $\Omega = (0, x_0) \times (0, y_0) \subset \mathbb{R}^2$, using the
$L^2(\Omega)$ norm `MeasureTheory.lpNorm · 2`, the $L^2(\Gamma_2)$ norm, the $H^{1/2}(\Gamma_1)$
Gagliardo–Slobodeckij norm (`PaperLib.Analysis.Sobolev.FractionalInterval.Basic`), real calculus
derivatives (`deriv`), and finite-difference tridiagonal matrices (`Matrix`):

* `Papers.arxiv_2603_11313.Defs`: rectangular domain and boundary portions, differential
  operators, $H = L^2(\Omega)$, $Q = L^2(\Gamma_2)$, and $B = H^{1/2}(\Gamma_1)$ norms, exact and
  piecewise-linear discrete states, finite-difference matrices and right-hand sides, and continuous
  and discrete quadratic cost functionals.
* `Papers.arxiv_2603_11313.MeshIntegrals`: cellwise affine evaluations, open-cell partial
  derivatives, reductions of $\|u\|_H^2$ to 1D mesh interval integrals, shifted-quadratic
  integration, finite power sums, and unique global minimization for strictly convex quadratics.
* `Papers.arxiv_2603_11313.StateSystems`: Section 1 & Section 2 — verification of PDE systems
  $(S)$ and $(S_\alpha)$, matrix inverses and unique nodal solutions for $(S^h)$ and $(S_\alpha^h)$,
  grid-node comparisons, first-order $L^2(\Omega)$ state and $\partial_x$-error bounds, and
  $\alpha \to \infty$ limits.
* `Papers.arxiv_2603_11313.ImprovedSchemes`: Section 7 — three-point backward Neumann and forward
  Robin boundary discretizations $(\widetilde{S}^h)$ and $(\widetilde{S}_\alpha^h)$, ghost-point
  equivalence, and second-order $O(h^2)$ $L^2(\Omega)$ state error identities and bounds.
* `Papers.arxiv_2603_11313.DistributedControl` and `DistributedControlRobin`: Section 3 —
  distributed internal-energy optimal control problems $(P_1)$, $(P_1^h)$, $(P_{1\alpha})$, and
  $(P_{1\alpha}^h)$, explicit optimal controls and $O(h)$ asymptotic rates, $\alpha \to \infty$
  limits, and joint $(n, \alpha) \to (\infty, +\infty)$ double convergence.
* `Papers.arxiv_2603_11313.FluxControl` and `FluxControlRobin`: Section 4 — boundary heat-flux
  optimal control problems $(P_2)$, $(P_2^h)$, $(P_{2\alpha})$, and $(P_{2\alpha}^h)$, explicit
  optimal controls and finite-$h$ / asymptotic error formulas, $\alpha \to \infty$ limits, and
  joint $(n, \alpha) \to (\infty, +\infty)$ double convergence.
* `Papers.arxiv_2603_11313.TemperatureControl` and `TemperatureControlRobin`: Section 5 —
  boundary environmental-temperature optimal control problems $(P_3)$, $(P_3^h)$, $(P_{3\alpha})$,
  and $(P_{3\alpha}^h)$ on $B = H^{1/2}(\Gamma_1)$, explicit optimal controls, $O(h)$ asymptotic
  rates, $\alpha \to \infty$ limits, and joint $(n, \alpha) \to (\infty, +\infty)$ double
  convergence.

## Formalization notes

See `README.md#formalization-notes` for statement and constant discrepancies documented with
compiling counterexamples and repaired statements.
-/

public section

namespace Papers.arxiv_2603_11313

/-- Concrete joint instantiation of the continuous and discrete PDE state estimates, improved
second-order schemes, and all three distributed and boundary optimal control problems on the
unit-square benchmark domain $\Omega = (0, 1) \times (0, 1)$ with $g = 10$, $q = 12$, $b = 30$,
$z_d = 40$, $\alpha = 50$, $M_1 = M_2 = M_3 = 1$, and mesh subdivision $n = 10$. -/
theorem section6_benchmark_instantiation :
    hNorm 1 1 (fun p ↦ exactState 1 10 12 30 p - discreteState 1 10 10 12 30 p) ≤
      c1 1 1 10 * meshStep 1 10 ∧
    hNorm 1 1 (fun p ↦ exactRobinState 1 50 10 12 30 p -
        discreteRobinState 1 10 50 10 12 30 p) ≤
      c1Robin 1 1 50 10 * meshStep 1 10 ∧
    hNorm 1 1 (fun p ↦ exactState 1 10 12 30 p - improvedState 1 10 10 12 30 p) =
      d1Corr 1 1 10 * meshStep 1 10 ^ 2 ∧
    IsLeast (Set.range (discreteCostJ1Robin 1 1 10 50 12 30 40 1))
      (discreteCostJ1Robin 1 1 10 50 12 30 40 1 (gRobinHop 1 10 50 12 30 40 1)) ∧
    IsLeast (Set.range (discreteCostJ2Robin 1 1 10 50 10 30 40 1))
      (discreteCostJ2Robin 1 1 10 50 10 30 40 1 (qRobinHopCorr 1 10 50 10 30 40 1)) ∧
    IsLeast (Set.range (discreteCostJ3Robin 1 1 10 50 10 12 40 1))
      (discreteCostJ3Robin 1 1 10 50 10 12 40 1 (bRobinHop 1 10 50 10 12 40 1)) :=
  ⟨hNorm_exactState_sub_discreteState_le zero_lt_one zero_le_one (by decide) 10 12 30,
   (hNorm_exactRobinState_sub_discreteRobinState_le zero_lt_one zero_le_one
     (show (0 : ℝ) < 50 by norm_num) (show 0 < 10 by decide) 10 12 30).1,
   (hNorm_exactState_sub_improvedState_eq zero_lt_one zero_le_one (by decide) 10 12 30).1,
   (discreteCostJ1Robin_gRobinHop_isLeast zero_lt_one zero_lt_one (by norm_num)
     (by norm_num) (by decide) 12 30 40).1,
   (discreteCostJ2Robin_unique_minimizer zero_lt_one zero_lt_one (by norm_num)
     (by norm_num) (by decide) 10 30 40).1,
   (discreteCostJ3Robin_unique_minimizer zero_lt_one zero_lt_one (by norm_num)
     (by norm_num) (by decide) 10 12 40).1⟩

end Papers.arxiv_2603_11313
