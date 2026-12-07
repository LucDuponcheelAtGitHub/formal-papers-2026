# The Entry-Exit Function and Nilpotent Corrections in Multidimensional Slow-Fast Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jacopo Borsotti's paper on delayed loss of stability, algebraic nilpotent amplification, and lexicographic mode switching in multidimensional slow-fast systems.

## Formalization Notes

See `## Formalization Notes`: `None.`

## Source & Attribution

- **Title**: *The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*
- **Author(s)**: Jacopo Borsotti
- **Copyright**: Copyright © 2026 Jacopo Borsotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15670 (`arXiv:2610.15670v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Methodology

- **Axioms**: Every theorem in this development is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Source version & graphics disclosure**: Formalized from the `CC BY 4.0` LaTeX source bundle `main.tex` (publication date `2026-10-11`; no explicit `vN` version suffix or `.eps` figure files `entry-exit.eps`, `figure_a.eps`, `figure_b.eps` are included in the staged bundle). Every analytical claim stated in the text, equations, remarks, and Figure 1–2 captions is formalized rigorously; the floating-point numerical simulation plot at $\varepsilon = 0.015$ in Figure 2 is outside formal scope.
- **Mathematical modeling**: Slow-fast ODEs on $[0, T]$ are formalized via `HasDerivWithinAt` on `EuclideanSpace ℝ (Fin n)` and `PiLp 2 (fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)))`, using `Matrix.toEuclideanCLM`, `NormedSpace.exp`, `IsNilpotent`, `ContDiffOn ℝ 1`, `intervalIntegral`, and `Asymptotics.IsBigO`. `CompetingNilpotentSystem` slightly generalizes Section 3 by not requiring a nonzero nilpotent block, treating semisimple ($d_j = 0$) and non-semisimple ($d_j > 0$) branches uniformly.

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers.arxiv_2610_15670`](Papers/arxiv_2610_15670/) | Public re-export of all nine submodules |
| Sections 1–2 (`\eqref{eq:system_nilpotent}`, `\eqref{eq:x(y)}`, `\eqref{eq:expansion}`, `\eqref{eq:d}`) | [`Defs.lean`](Papers/arxiv_2610_15670/Defs.lean) | `phiInt`, `psiInt`, `nilpotentOrder`, `nilpotentExpAction`, `nilpotentFastProfile`, `IsSlowFastNilpotentODESol`, `SingleNilpotentSystem` |
| Regularity & asymptotic toolkit (Sections 2–3) | [`UniformC1.lean`](Papers/arxiv_2610_15670/UniformC1.lean) | `exists_pos_Icc_prod_subset_open`, `contDiffOn_uncurry_div`, `exists_integral_taylor_order_two`, `existsUnique_zero_of_continuousOn_strictMonoOn`, `isBigO_sub_of_linear_plus_err` |
| Uniform asymptotic estimates (`\eqref{eq:expansion_O}`, `\eqref{eq:equality}`, `\eqref{eq:F}`, `\eqref{eq:norm_as}`) | [`Asymptotics.lean`](Papers/arxiv_2610_15670/Asymptotics.lean) | `exists_nilpotentExpAction_norm_sub_bound`, `logNormRatio`, `logNormRatio_eq_phiZero_add`, `hasDerivWithinAt_logNormRatio`, `asympNormCoeff`, `tendsto_norm_nilpotentFastProfile_div_asymp` |
| Section 2 (`\eqref{eq:exit-point}`, `\eqref{eq:real_exit}`, Remark, transient crossings) | [`MainResult.lean`](Papers/arxiv_2610_15670/MainResult.lean) | `SingleNilpotentSystem.exitPoint`, `trueExitPoint`, `existsUnique_trueExitPoint_ode`, `trueExitPoint_asymptotic`, `remark_dim_one`, `remark_ne_zero_dichotomy`, `exists_multiple_transient_crossings_near_y₀` |
| Section 3 (`\eqref{eq:system_nilpotent_general}`, `\eqref{eq:norm_as}`, `\eqref{eq:exit_point_multiple}`) | [`CompetingODE.lean`](Papers/arxiv_2610_15670/CompetingODE.lean) | `blockDiagFastCLM`, `IsCompetingSlowFastODESol`, `CompetingNilpotentSystem`, `phiMax`, `blockNorm_asymptotic`, `tendsto_asympNormCoeff_zero`, `totalNormSq_asymptotic`, `exitPoint`, `dominantBlocks`, `exitShiftCoeff` |
| Section 3 (multibranch exit point `y_E^ε`, `\eqref{eq:real_exit}`) | [`CompetingExit.lean`](Papers/arxiv_2610_15670/CompetingExit.lean) | `CompetingNilpotentSystem.trueExitPoint`, `existsUnique_trueExitPoint_ode`, `trueExitPoint_asymptotic`, `O(\varepsilon)` vs. $\varepsilon |\log \varepsilon|$ dichotomies |
| Section 3 (`\eqref{eq:ratio}`, lexicographic order, `y_c^ε`, `y_{sw}^ε`, `\eqref{eq:sw_domination}`) | [`Competing.lean`](Papers/arxiv_2610_15670/Competing.lean) | `norm_ratio_asymptotic`, lexicographic dominance lemmas, `realCrossingPoint`, `switchingPoint`, `switchingPoint_asymptotic`, `switchingPoint_asymptotic_realCrossingPoint` |
| Section 3 final remark (transient switching points near `y₀`) | [`CompetingTransient.lean`](Papers/arxiv_2610_15670/CompetingTransient.lean) | `transientCompSystem`, `exists_multiple_transient_switchingPoints_near_y₀` |
| Section 4.1 (`\eqref{eq:example_1}`) & Section 4.2 (`\eqref{eq:example_2}`, Figure 2) | [`Examples.lean`](Papers/arxiv_2610_15670/Examples.lean) | `ex1System1`, `ex1System2`, `ex1System1_trueExitPoint_eq_of_lt`, `ex1System2_trueExitPoint_isLittleO`, `ex2System`, `ex2Default`, `ex2System_exitPoint`, `ex2System_trueExitPoint_asymptotic`, `ex2System_switchingPoint_asymptotic`, `ex2System_dominance_reversal_near_half`, `ex2System_ratio_at_half`, `ex2System_no_switching_on_Ioc_half` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_15670'
```
