# Formalization of `arXiv:2610.00939v2` — *Counterexamples to $R$-Superlinear Convergence of Cyclic Steepest Descent*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counterexamples to $R$-Superlinear Convergence of Cyclic Steepest Descent*
- **Authors**: Yu Li and Qihang Wang
- **Copyright**: Copyright © 2026 Yu Li and Qihang Wang (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [https://arxiv.org/abs/2610.00939](https://arxiv.org/abs/2610.00939) (`arXiv:2610.00939v2`, 2026-10-15; local LaTeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_00939.lean` and `Papers/arxiv_2610_00939/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2610.00939v1`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Umbrella module**: `Papers.arxiv_2610_00939` (`Papers/arxiv_2610_00939.lean`)
- **Foundations & axioms**: Complete, unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only — zero `sorry`s, zero custom axioms, zero `megatheorem` imports, and zero open-conjecture assumptions).
- **Carriers**: All finite-dimensional optimization problems and trajectories are formalized on genuine Euclidean $\ell_2$ spaces `EuclideanSpace ℝ (Fin n)` equipped with the standard inner product and Euclidean norm `‖·‖`, with symmetric positive-definite Hessians `Matrix.PosDef`.
- **Formalization notes**: None (`## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module(s) | Mathematical Content |
|:--- |:--- |:--- |
| Sec. 1 (Introduction, lines 72–155) | `Papers/arxiv_2610_00939/BalancedZigzag.lean` | Equivalence of threshold cycle-length conditions $m \ge \lceil (n + 1)/2 \rceil \iff m \ge (n + 1)/2 \iff n < 2m$, one-step termination for $n = 1$, and the universal threshold $R$-superlinear convergence assertion (`UniversalCSDThresholdRSuperlinear`). |
| Sec. 2 (, lines 156–202) | `PaperLib/Optimization/SteepestDescent/Quadratic.lean`, `PaperLib/Optimization/SteepestDescent/RootConvergence.lean` | Strictly convex Euclidean quadratics `\eqref{eq:quadratic}`, calculus gradient $g_k = A x_k - c$, unique minimizer $x_* = A^{-1} c$, error $e_k = x_k - x_*$ `\eqref{eq:error-gradient}`, exact steepest-descent stepsize `\eqref{eq:sd-step}` and exact line-search optimality, cyclic steepest descent `\eqref{eq:csd}`, gradient/error recurrences `\eqref{eq:gradient-update}`, Ortega–Rheinboldt root-convergence factor $\limsup_k \|e_k\|_2^{1/k}$ in `ℝ≥0∞`, $R$-superlinear and $R$-linear convergence, $Q$-superlinear majorant equivalence, and fixed-stride geometric lower-bound obstructions. |
| Sec. 3.1 (, , lines 206–322) | `Papers/arxiv_2610_00939/BalancedZigzag.lean` | Exact $n = m = 2$ threshold counterexample (`thm_p5640`, $A = \mathrm{diag}(1, 3)$, $x_0 = (1, 1/3)^\top$, constant stepsize $1/2$, error ratio $1/2$, root factor $1/2$, disproving `UniversalCSDThresholdRSuperlinear`) and the general two-eigendirection invariant family (`prop_invariant_orbit`) with contraction factor $\rho = (b - a)/(b + a) \in (0, 1)$ for all $m \ge 1$. |
| Sec. 3.2 ( & Higher-dimensional embedding remark, lines 324–430) | `Papers/arxiv_2610_00939/ThreeSpectrum.lean`, `Papers/arxiv_2610_00939/BalancedZigzag.lean` | Full-support nonresonant $n = 3, m = 2$ counterexample (`thm_three_spectrum`, $A = \mathrm{diag}(1, 2, 3)$, projective period two between interior simplex weights $w^\mp$, stepsize pattern $\alpha_-, \alpha_-, \alpha_+, \alpha_+$, exact four-step contraction by $1/49$, $R$-linear root factor $49^{-1/4} = 1/\sqrt{7}$, failure of $R$-superlinear convergence, and non-balanced-zigzag proofs), plus the higher-dimensional diagonal embedding obstruction for all $n \ge 2$ and $m \ge 1$ (`higher_dim_embedding_obstruction`, `csdThresholdRSuperlinear_iff_eq_one`). |

## Detailed Source Correspondence

| Source Item | Location in `main.tex` | Key Lean Declarations |
|:--- |:--- |:--- |
| Threshold ceiling equivalence & $n = 1$ termination | Sec. 1, lines 80–92 | `Optimization.csd_threshold_ceil_iff`, `Optimization.csd_threshold_lt_two_mul_iff`, `Optimization.csd_fin1_terminates_one_step`, `Optimization.csdThresholdRSuperlinear_one` |
| Quadratic CSD & exact stepsize `\eqref{eq:quadratic}`–`\eqref{eq:gradient-update}` | Sec. 2, lines 159–190 | `Optimization.quadSteepestObj`, `Optimization.quadGrad`, `Optimization.hasGradientAt_quadSteepestObj`, `Optimization.quadMinimizer`, `Optimization.quadError`, `Optimization.quadExactStepsize`, `Optimization.isExactLineSearchStep_quadExactStepsize`, `Optimization.cyclicSteepestDescent`, `Optimization.cyclicSteepestDescent_cycle_step`, `Optimization.csdGrad_succ`, `Optimization.csdError_succ` |
| Root-convergence factor, $R$-superlinear / $R$-linear rates & stride lower bound | Sec. 2, lines 192–201 | `Optimization.rootConvergenceFactor`, `Optimization.ConvergesRSuperlinearlyTo`, `Optimization.ConvergesRLinearlyWithFactor`, `Optimization.convergesRSuperlinearlyTo_iff_tendsto_root_zero`, `Optimization.convergesRSuperlinearlyTo_iff_exists_qSuperlinear_majorant`, `Optimization.not_convergesRSuperlinearlyTo_of_subseq_geom_lower`, `Optimization.convergesRLinearlyWithFactor_zero_of_periodic_smul` |
| Theorem | Sec. 3.1, lines 208–252 | `Optimization.p5640Matrix`, `Optimization.p5640Init`, `Optimization.p5640_cycle_stepsize`, `Optimization.p5640_csdGrad`, `Optimization.p5640_csdError`, `Optimization.p5640_error_ratio`, `Optimization.p5640_convergesRLinearlyWithFactor`, `Optimization.p5640_not_convergesRSuperlinearlyTo`, `Optimization.not_universalCSDThresholdRSuperlinear`, `Optimization.thm_p5640` |
| Proposition | Sec. 3.1, lines 257–322 | `Optimization.invariantOrbitFactor`, `Optimization.invariant_orbit_cycle_stepsize`, `Optimization.invariant_orbit_csdGrad`, `Optimization.invariant_orbit_csdError`, `Optimization.invariant_orbit_ratios`, `Optimization.prop_invariant_orbit`, `Optimization.quadGrad_quadMinimizer_add_eigenvectors` |
| Theorem | Sec. 3.2, lines 326–419 | `Optimization.threeSpecMatrix`, `Optimization.threeSpecGradInit`, `Optimization.threeSpecInit`, `Optimization.threeSpecWeightMap_minus`, `Optimization.threeSpecWeightMap_plus`, `Optimization.threeSpec_gradWeight_four_mul`, `Optimization.threeSpec_gradWeight_four_mul_add_two`, `Optimization.threeSpec_full_support`, `Optimization.threeSpec_nonresonant_cycle`, `Optimization.threeSpec_csdGrad_add_four`, `Optimization.threeSpec_csdError_add_four`, `Optimization.threeSpec_root_factor_eq`, `Optimization.threeSpec_convergesRLinearlyWithFactor_inv_sqrt_seven`, `Optimization.threeSpec_not_convergesRSuperlinearlyTo`, `Optimization.threeSpecGradInit_not_in_two_eigenvector_span`, `Optimization.thm_three_spectrum` |
| Remark (Higher-dimensional embedding) | Sec. 3.2, lines 421–430 | `Optimization.higher_dim_embedding_obstruction`, `Optimization.not_csdThresholdRSuperlinear_of_two_le`, `Optimization.csdThresholdRSuperlinear_iff_eq_one`, `Optimization.threeSpec_disproves_threshold_three_two` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Optimization.SteepestDescent 'Papers.arxiv_2610_00939'
lake exe runLinter --no-build PaperLib.Optimization.SteepestDescent.RootConvergence PaperLib.Optimization.SteepestDescent.Quadratic PaperLib.Optimization.SteepestDescent.Benchmarks PaperLib.Optimization.SteepestDescent 'Papers.arxiv_2610_00939'
lake exe module-system PaperLib
lake exe axioms --module PaperLib.Optimization.SteepestDescent
lake exe axioms --module 'Papers.arxiv_2610_00939'
```
