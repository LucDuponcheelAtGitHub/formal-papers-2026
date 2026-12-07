# Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samir Adly and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization* (`arXiv:2608.06692`, 2026-08-07), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source: Samir Adly and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization*, `arXiv:2608.06692` (`Adly_Le_2026.tex`, compiled lines 1–903).

None.

## Source & Attribution

- **Title**: *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization*
- **Author(s)**: Samir Adly, Ba Khiet Le
- **Copyright**: Copyright © 2026 Samir Adly, Ba Khiet Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06692 (`arXiv:2608.06692v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2608_06692` and are built on real Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`, specializing to `EuclideanSpace ℝ (Fin d)` in finite dimensions) using `TauCeti.HasLipschitzGrad` (`PaperLib.Analysis.Optimization.SecondOrderStationarity`):

- **Perturbed smooth descent & sharpness measure (Section 2)**:
  - `perturbed_descent` and `perturbed_descent_radius` (`lem:perturbed-descent`, `eq:perturbed-descent`, `eq:radius-descent`) establish the perturbed descent bounds for $x_{k+1} = x_k - h\nabla f(y_k)$ with $0 < h \le 1/L$.
  - `localRobustIncrease` (`eq:robust-increase`) defines $\mathcal{S}_r(x) = \sup_{\|u\| \le r}(f(x+u) - f(x))$, `localRobustIncrease_eq_max` proves supremum attainment on proper spaces, and `localRobustIncrease_le` / `localRobustIncrease_samAlpha_radius_le` (`prop:robust-bound`) prove the upper sharpness bounds.
- **Constant-$\rho$ $\mathrm{SAM}_\alpha$ and stationarity floors (Section 3)**:
  - `samAlphaPerturb`, `samAlphaStep`, and `samAlphaIter` (`eq:samalpha`) formalize constant-$\rho$ $\mathrm{SAM}_\alpha$ with stationary fixed-point stopping when $\nabla f(x_k) = 0$.
  - `samFloor` ($\varepsilon_\alpha = (L\rho)^{1/\alpha}$), `epsilon_complexity` (`thm:epsilon-complexity`), `best_gradient_bound` (`cor:best-gradient`), and `samFloor_mono_alpha` / `samBestGradConst_inv_antitone_alpha` (`rem:alpha-comparison`) establish the finite-time complexity and best-iterate bounds above the stationarity floor for $0 < \alpha \le 1$.
  - `usam_minGradNorm_le`, `usam_tendsto_gradient_zero`, and `usam_convergence` (`thm:usam`) prove the $O(T^{-1/2})$ rate and $\|\nabla f(x_k)\| \to 0$ at the unnormalized endpoint $\alpha = 0$ when $L\rho < 1$.
  - `quadratic_samAlpha_recursion`, `quadratic_samAlpha_limit`, and `quadratic_usam_trichotomy` (`thm:quadratic`) prove that on $f(x) = Lx^2/2$ with $h = 1/L$ and $x_0 \neq 0$, gradient norms converge exactly to $(L\rho)^{1/\alpha}$ for $0 < \alpha \le 1$ and satisfy the trichotomy $s_{k+1} = L\rho s_k$ for $\alpha = 0$.
- **Clipped $\mathrm{SAM}^{\mathrm{clip}}_\alpha$ with exact stationarity (Section 4 & Remark 10)**:
  - `clippedSamRho`, `clippedSamPerturb`, `clippedSamStep`, and `clippedSamIter` (`eq:clipped-rho`, `eq:clipped-sam`) formalize the clipped perturbation rule $\rho_k = \min\{\rho, \frac{\theta}{L}\|\nabla f(x_k)\|^\alpha\}$.
  - `norm_gradient_clippedSamPerturb_sub_le` (`eq:relative-error`), `clippedSam_fixed_region_iff` (`eq:fixed-region`), `clippedSam_convergence` (`thm:clipped`), and `clippedSam_robust_sharpness` (`cor:clipped-sharpness`) prove the relative gradient-error bound, two-regime equivalence, $O(T^{-1/2})$ best-iterate bound, $\|\nabla f(x_k)\| \to 0$, and $\mathcal{S}_{r_k}(x_k) \to 0$, together with `*_of_le` generalizations for any upper Lipschitz bound $\widehat{L} \ge L$.
- **Numerical examples & domain instantiations (Section 5)**:
  - Analytical properties of the Section 5 test functions are formalized in `Examples.lean` and `QuadraticExample.lean` (exact floors and clipped geometric decay $s_{k+1} = \theta s_k$ on $f(x) = x^2/2$; global minimum and failure of global gradient Lipschitz continuity for the 2D Rosenbrock function; exact gradient, global $14$-Lipschitzness, lower bound, and joint theorem instantiation for the 5D trigonometric-quadratic objective). Empirical floating-point iteration counts and figure plots in Section 5 (`tab:results`, `fig:quadratic`, `fig:rosenbrock`, `fig:five-dimensional`) are numerical illustrations and are not formalized as theorem claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_06692.lean` | Root umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2608_06692/Basic.lean` | Section 2 perturbed descent (`lem:perturbed-descent`), local robust increase (`prop:robust-bound`), and $\mathrm{SAM}_\alpha$ / $\mathrm{SAM}^{\mathrm{clip}}_\alpha$ definitions |
| `Papers/arxiv_2608_06692/ConstantAlpha.lean` | Section 3 complexity above the floor (`thm:epsilon-complexity`), best-gradient bound (`cor:best-gradient`), and unnormalized SAM (`thm:usam`) |
| `Papers/arxiv_2608_06692/QuadraticExample.lean` | Section 3.2 tight quadratic example (`thm:quadratic`) and Section 5.1 clipped quadratic recursion |
| `Papers/arxiv_2608_06692/ClippedSam.lean` | Section 4 clipped $\mathrm{SAM}^{\mathrm{clip}}_\alpha$ convergence (`thm:clipped`), robust increase (`cor:clipped-sharpness`), and $\widehat{L} \ge L$ extensions |
| `Papers/arxiv_2608_06692/Examples.lean` | Section 5 test functions (1D quadratic, 2D Rosenbrock, 5D nonconvex problem) and joint theorem instantiations |
