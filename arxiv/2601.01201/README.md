# Lean 4 Formalization of `arXiv:2601.01201` (v1)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Sign in numerator of $(V f_t)(z)$ (`Remark.tex`, line 160)**:
   - Equation (unnumbered, line 160) writes
     $$(V f_t)(z) = \frac{2(p-1)}{p}\frac{-i\gamma t - z}{(-it - z)^2}, \qquad \gamma = \gamma(p) = \frac{2-p}{2(p-1)}.$$
   - Direct algebraic simplification from $(C f_t)(z) = (-it - z)^{-1}$ and $V = \frac{2(p-1)}{p} C - I$ gives
     $$(V f_t)(z) = \frac{2(p-1)}{p}\frac{1}{-it - z} - \frac{-it}{(-it - z)^2} = \frac{2(p-1)(-it - z) + i p t}{p(-it - z)^2} = \frac{2(p-1)}{p}\frac{+i\gamma(p) t - z}{(-it - z)^2},$$
     with $+i\gamma(p) t - z$ rather than $-i\gamma(p) t - z$.
   - This sign typo does not affect any subsequent identity or the proof of Theorem 1, since on the boundary $z = x \in \mathbb{R}$ we have $|x \pm i\gamma(p) t|^2 = x^2 + \gamma(p)^2 t^2$, so Eq. (6) (line 164) holds verbatim. In `Papers/arxiv_2601_01201/MainTheorem.lean` (`shiftedCesaroOp_cesaroTestVec_apply`), we formalize the exact algebraic identity with `+i\gamma(p) t - z`.

### Minor Clarifications in Formalization

1. **Boundary integral representation for $\|V f_t\|_p^p$ (`Remark.tex`, lines 163–171)**:
   - Eq. (6) states $\|V f_t\|_p^p = t^{1-p} [2(p-1)/p]^p \int_{-\infty}^{\infty} (x^2 + \gamma^2)^{p/2} (x^2 + 1)^{-p}\,dx$, which holds because $V f_t$ is analytic in $\mathbb{C}_+$ and continuous up to $\mathbb{R}$, so by standard $H^p(\mathbb{C}_+)$ boundary-value theory its $H^p$ norm equals the $L^p(\mathbb{R})$ norm of its boundary trace.
   - In `Papers/arxiv_2601_01201/MainTheorem.lean` (`norm_shiftedCesaroOp_cesaroTestVec_rpow_ge`), we establish the lower bound
     $$t^{1-p} \left[\frac{2(p-1)}{p}\right]^p \int_{-\infty}^{\infty} \frac{(x^2 + \gamma(p)^2)^{p/2}}{(x^2 + 1)^p}\,dx \le \|V f_t\|_{H^p}^p$$
     directly from the definition of $\|g\|_{H^p}^p = \sup_{y > 0} \int_{-\infty}^{\infty} |g(x + iy)|^p\,dx$ via Lebesgue's dominated convergence theorem as $y \downarrow 0$ (`Complex.integral_boundary_le_upperHalfPlaneHardyNormPow`), without invoking Fatou/Poisson boundary representation theorems or needing horizontal-slice monotonicity when $4/3 < p < 2$ (where $0 < \gamma(p) < 1/2$).
2. **Global strict monotonicity of $\Phi(p)$ on $(1, 2)$ and $(2, \infty)$ (`Remark.tex`, line 201)**:
   - The paper notes $\Phi'(2) = 0$, $\Phi'(p) \to -\infty$ as $p \to 1^+$, $\Phi''(2) > 0$, and "Further analysis indicates that the function $\Phi$ monotonically increases for $p > 2$."
   - In `Papers/arxiv_2601_01201/PhiAnalysis.lean` (`deriv_cesaroPhi_lt_zero_of_lt_two`, `deriv_cesaroPhi_pos_of_two_lt`, `strictAntiOn_cesaroPhi_Ioc`, `strictMonoOn_cesaroPhi_Ici`), we give a complete elementary proof of $\Phi'(p) < 0$ for all $1 < p < 2$ and $\Phi'(p) > 0$ for all $p > 2$ using a unified telescoping unit-interval integral representation (`hasSum_cesaroPhi_log_telescope`) and the midpoint inequality (`one_div_mul_lt_integral_cesaroPhi`), yielding `deriv cesaroPhi p / cesaroPhi p = ((p - 2) / 2) * D` with `D > 0` for all $p > 1$.

## Source & Attribution

- **Title**: *Remark Concerning Cesàro Operator on the Hardy Space $H^p(\mathbb{C}_+)$ in the Upper Half-Plane*
- **Author(s)**: Valentin V. Andreev, Miron B. Bekker, Joseph A. Cima
- **Copyright**: Copyright (c) 2026 Valentin V. Andreev, Miron B. Bekker, Joseph A. Cima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01201 (`arXiv:2601.01201v1`, `Remark.tex`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes Theorem 1 of `arXiv:2601.01201v1` and every supporting analytic, integral, and operator-norm step in the proof, together with reusable upper half-plane Hardy space $H^p(\mathbb{C}_+)$ infrastructure.

## Mathematical Summary

For $1 < p < \infty$, the Cesàro integral operator $C$ on the upper half-plane Hardy space $H^p(\mathbb{C}_+)$ is defined by

$$(C f)(z) = \frac{1}{z} \int_0^z f(\zeta)\,d\zeta = \int_0^1 f(s z)\,ds \qquad (z \in \mathbb{C}_+),$$

and the shifted operator is $V = \frac{2(p-1)}{p} C - I$. While $V$ is unitary on $H^2(\mathbb{C}_+)$ and has spectrum $\sigma(V) = \mathbb{T}$ (hence $\|V\|_p \ge 1$) for all $1 < p < \infty$, Andreev, Bekker, and Cima prove that $\|V\|_p > 1$ for every $1 < p < \infty$ with $p \ne 2$.

The proof evaluates $C$ and $V$ explicitly on the rational test family $f_t(z) = \frac{-it}{(-it - z)^2}$ ($t > 0$):

1. $(C f_t)(z) = \frac{1}{-it - z}$ and $(V f_t)(z) = \frac{2(p-1)}{p} \frac{i\gamma(p) t - z}{(-it - z)^2}$ where $\gamma(p) = \frac{2-p}{2(p-1)}$ (see `## Formalization Notes` for the sign discrepancy in `Remark.tex`, line 160).
2. $\|f_t\|_{H^p}^p = t^{1-p} \frac{\sqrt{\pi}\,\Gamma(p - 1/2)}{\Gamma(p)}$ and $\|V f_t\|_{H^p}^p \ge \Phi(p) \|f_t\|_{H^p}^p$, where
   $$\Phi(p) = 2 \left(\frac{p-1}{p}\right)^{p-1} \frac{\Gamma\!\left(\frac{p+1}{2}\right)\Gamma(p)}{\Gamma\!\left(\frac{p}{2}+1\right)\Gamma\!\left(p - \frac{1}{2}\right)}.$$
3. Using the Gauss digamma series representation of $\Phi'(p)/\Phi(p)$ and the second derivative test $\Phi''(2) = \frac{1}{2}\left(5 - \frac{\pi^2}{2}\right) > 0$, $\Phi$ strictly decreases on $(1, 2]$ and strictly increases on $[2, \infty)$ with unique global minimum $\Phi(2) = 1$, giving $\Phi(p) > 1$ and $\|V\|_p > 1$ for all $p \in (1, \infty) \setminus \{2\}$.

## Module & Theorem Map

### Reusable Hardy Space Infrastructure (`PaperLib/`)

- [`PaperLib/Analysis/Complex/HardySpace/UpperHalfPlane.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/UpperHalfPlane.lean):
  - `Complex.InUpperHalfPlaneHardy`, `Complex.upperHalfPlaneHardyNormPow`, `Complex.upperHalfPlaneHardyNorm`
  - `Complex.UpperHalfPlaneHardySpace` (`NormedAddCommGroup`, `NormedSpace ℂ`)
  - `Complex.InUpperHalfPlaneHardy.norm_le_const_mul_im_rpow`, `Complex.InUpperHalfPlaneHardy.norm_deriv_le_const_mul_im_rpow`
  - `Complex.inUpperHalfPlaneHardy_inv_sub`, `Complex.inUpperHalfPlaneHardy_inv_sub_sq`, `Complex.inUpperHalfPlaneHardy_linear_div_sub_sq`
  - `Complex.integral_boundary_le_upperHalfPlaneHardyNormPow`, `Complex.upperHalfPlaneHardyNormPow_eq_integral_boundary`

### Paper Formalization (`Papers/arxiv_2601_01201/`)

- [`Papers/arxiv_2601_01201/PhiAnalysis.lean`](Papers/arxiv_2601_01201/PhiAnalysis.lean):
  - `Papers.arxiv_2601_01201.cesaroGammaParam`, `Papers.arxiv_2601_01201.cesaroPhi`
  - `Papers.arxiv_2601_01201.integral_one_div_sq_add_one_rpow`, `Papers.arxiv_2601_01201.mul_integral_rpow_div_sq_add_one_rpow_Ioi_eq_cesaroPhi_mul`, `Papers.arxiv_2601_01201.integral_sq_add_gamma_rpow_ge`
  - `Papers.arxiv_2601_01201.deriv_cesaroPhi_div_cesaroPhi_eq_digamma`, `Papers.arxiv_2601_01201.deriv_cesaroPhi_div_cesaroPhi_eq_tsum`, `Papers.arxiv_2601_01201.iteratedDeriv_two_cesaroPhi_div_two`, `Papers.arxiv_2601_01201.iteratedDeriv_two_cesaroPhi_pos`
  - `Papers.arxiv_2601_01201.strictAntiOn_cesaroPhi_Ioc`, `Papers.arxiv_2601_01201.strictMonoOn_cesaroPhi_Ici`, `Papers.arxiv_2601_01201.one_lt_cesaroPhi_of_ne_two`
- [`Papers/arxiv_2601_01201/CesaroOperator.lean`](Papers/arxiv_2601_01201/CesaroOperator.lean):
  - `Papers.arxiv_2601_01201.cesaroRaw`, `Papers.arxiv_2601_01201.differentiableOn_cesaroRaw`, `Papers.arxiv_2601_01201.inUpperHalfPlaneHardy_cesaroRaw_and_norm_le`
  - `Papers.arxiv_2601_01201.cesaroOp`, `Papers.arxiv_2601_01201.norm_cesaroOp_le`, `Papers.arxiv_2601_01201.shiftedCesaroOp`, `Papers.arxiv_2601_01201.norm_shiftedCesaroOp_le`
- [`Papers/arxiv_2601_01201/MainTheorem.lean`](Papers/arxiv_2601_01201/MainTheorem.lean):
  - `Papers.arxiv_2601_01201.cesaroTestFunRaw`, `Papers.arxiv_2601_01201.cesaroTestVec`, `Papers.arxiv_2601_01201.upperHalfPlaneHardyNormPow_cesaroTestFunRaw`, `Papers.arxiv_2601_01201.norm_cesaroTestVec_rpow`
  - `Papers.arxiv_2601_01201.cesaroRaw_cesaroTestFunRaw`, `Papers.arxiv_2601_01201.shiftedCesaroOp_cesaroTestVec_apply`, `Papers.arxiv_2601_01201.norm_shiftedCesaroOp_cesaroTestVec_rpow_ge`
  - `Papers.arxiv_2601_01201.norm_shiftedCesaroOp_gt_one` (Main Theorem)
- [`Papers/arxiv_2601_01201.lean`](Papers/arxiv_2601_01201/): top-level export module.
