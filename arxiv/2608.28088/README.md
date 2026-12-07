# A Refined Parameter Condition in the Lyapunov Analysis of IGAHD

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samir Adly, *A Refined Parameter Condition in the Lyapunov Analysis of
IGAHD* (`arXiv:2608.28088`).

## Source & Attribution

- **Title**: *A Refined Parameter Condition in the Lyapunov Analysis of IGAHD*
- **Author(s)**: Samir Adly
- **Copyright**: Copyright © 2026 Samir Adly (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28088 (`arXiv:2608.28088v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, corollary, mathematical remark, parameter-region comparison,
and boundary case in `arXiv:2608.28088` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses:

1. **Refined local gradient-step estimate and discrete Lyapunov analysis on real Hilbert spaces**
   (Sections 2–5, Section 6.1, and Section 7): for any real Hilbert space $H$ and any convex
   Fréchet-differentiable objective $f : H \to \mathbb{R}$ with $L$-Lipschitz gradient ($L > 0$) and
   nonempty minimizer set $X^\star = \arg\min_H f$, retaining the exact descent coefficient
   $a = s(1 - sL/2)$ and smooth convex interpolation coefficient $b = 1/(2L)$ extends the discrete
   Lyapunov analysis of the Inertial Gradient Algorithm with Hessian-Driven Damping (IGAHD) for
   $\alpha \ge 3$, $0 < s \le 1/L$, and $\beta > 0$ from $0 < \beta < 2\sqrt{s}$ to
   $$0 < \beta L\sqrt{s} < 1 + \sqrt{1 + sL(1 - sL)},$$
   including the simpler sufficient condition $0 < \beta L\sqrt{s} < 2$. Under this refined
   condition, the discrete Lyapunov energy $\mathcal{E}_k$ is eventually nonincreasing,
   $f(x_k) - f^\star = O(k^{-2})$, both $\sum_{k=1}^\infty k^2 \lVert \nabla f(x_k) \rVert^2$ and
   $\sum_{k=1}^\infty k^2 \lVert \nabla f(y_k) \rVert^2$ converge, $\lVert \nabla f(x_k) \rVert =
   o(k^{-1})$, $\lVert \nabla f(y_k) \rVert = o(k^{-1})$, and the best-iterate squared gradients
   decay at rate $O(k^{-3})$.
2. **Velocity estimates, strengthened little-$o$ rates, and Opial weak convergence for $\alpha > 3$**
   (Section 5, Remark 5.3): when $\alpha > 3$ under the refined parameter condition, the weighted
   objective series $\sum_{k=1}^\infty k(f(x_k) - f^\star)$ and weighted velocity series
   $\sum_{k=1}^\infty k \lVert x_k - x_{k-1} \rVert^2$ converge, the strengthened rates
   $f(x_k) - f^\star = o(k^{-2})$ and $\lVert x_{k+1} - x_k \rVert = o(k^{-1})$ hold, the anchor
   distances $\lVert x_k - x^\star \rVert$ converge for every $x^\star \in X^\star$, and $(x_k)$
   converges weakly in `WeakSpace ℝ H` to a global minimizer $\bar{x} \in X^\star$.
3. **Modal and spectral analysis for finite-dimensional convex quadratics** (Section 6.2 and
   Section 7): on `EuclideanSpace ℝ (Fin n)` for $f_Q(x) = \frac{1}{2}\langle Q(x - x^\star),
   x - x^\star \rangle + f^\star$ with symmetric positive semidefinite $Q$ satisfying
   $\lVert Q \rVert \le L$, orthonormal eigendecomposition decouples IGAHD into scalar modal
   recurrences whose limiting $2 \times 2$ companion matrices $A_{\infty,j}$ are analyzed via the
   degree-two Jury criterion. Necessary and sufficient Schur-stability conditions are established
   both for a fixed matrix $Q$ (`fixedQuadThreshold` in `EReal`) and uniformly over the class
   $Q \succeq 0$, $\lVert Q \rVert \le L$ (`spectralThreshold`), proving geometric decay of
   $f_Q(x_k) - f^\star$ and $\lVert \nabla f_Q(x_k) \rVert + \lVert \nabla f_Q(y_k) \rVert$, strong
   iterate convergence to a minimizer (including at the critical inertial parameter $\alpha = 3$),
   and the strict four-condition hierarchy
   $$2 \le \frac{2}{q} \le \Psi(q) < T(q), \qquad 0 < q \le 1.$$

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2608_28088` and are re-exported by the top-level
umbrella `Papers/arxiv_2608_28088.lean`:

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 3 | `Papers/arxiv_2608_28088/Defs.lean` | `argminSet`, `minVal`, `igahdX`, `igahdY`, `IsIgahdTrajectory`, `igahdEnergy`, `smooth_convex_interpolation`, `gradient_step_refined_le`, `gradient_step_weakened_le`, `gradient_step_sub_minVal_le` |
| Section 2, Section 4, Section 5, Section 6.1, & Section 7 | `Papers/arxiv_2608_28088/LyapunovAnalysis.lean` | `igahdAnchor_succ_sub`, `igahdEnergy_succ_sub_le`, `dissipationMat`, `limitDissipationMat`, `posSemidef_dissipationMat_iff`, `exists_coercive_igahdDissipation`, `igahd_refined_convergence`, `summable_mul_sub_minVal`, `igahd_simple_condition_convergence`, `igahdTauPos`, `parameter_threshold_lt`, `exists_small_step_refined_condition`, `igahd_zero_beta_strict_step_convergence`, `not_posSemidef_dissipationMat_upper_boundary`, `tendsto_limitDissipationMat_atZero`, `halfNormSq_refined_nonvacuous_witness` |
| Section 5 (: velocity bounds, little-$o$ rates, & Opial weak convergence) | `Papers/arxiv_2608_28088/WeakConvergence.lean` | `igahdX_isBounded_range`, `igahdX_succ_sub_isBigO`, `summable_mul_norm_igahdX_sub_sq`, `igahd_objective_isLittleO_of_gt_three`, `igahdX_succ_sub_isLittleO_of_gt_three`, `exists_tendsto_norm_igahdX_sub_of_mem_argminSet`, `igahd_weak_convergence`, `halfNormSq_weak_convergence_witness` |
| Section 6.2 (: modal decomposition & Jury stability) | `Papers/arxiv_2608_28088/QuadraticModal.lean` | `quadObj`, `quadModeXi`, `quadModeEta`, `quadObj_sub_eq_sum_modes`, `quadModeXi_succ_eq`, `modalStepMat`, `modalLimitMat`, `quadModeState_succ_eq`, `tendsto_modalStepMat`, `charpoly_modalLimitMat`, `isSchurStable_companionMatTwo_iff`, `isSchurStable_modalLimitMat_iff`, `isSchurStable_modalLimitMat_one` |
| Section 6.2 & Section 7 | `Papers/arxiv_2608_28088/QuadraticSpectral.lean` | `modalPhi`, `fixedQuadThreshold`, `fixed_quadratic_schurStable_iff`, `fixed_quadratic_convergence`, `spectralThreshold`, `uniform_quadratic_schurStable_iff`, `uniform_quadratic_convergence`, `igahdPsi`, `two_le_inv_le_psi_lt_spectralThreshold`, `exists_unit_eigenvalue_at_spectralThreshold`, `quadratic_beyond_lyapunov_witness` |

## Intended-Domain Non-Vacuity Witnesses

- **`halfNormSq_refined_nonvacuous_witness` & `real_halfNormSq_strict_refined_witness`**
  (`LyapunovAnalysis.lean`): instantiate `igahd_refined_convergence` and `summable_mul_sub_minVal`
  on $f(x) = \frac{1}{2}\lVert x \rVert^2$ ($L = 1$, $s = 1/4$) with $\beta = 2$ (violating the
  unrefined bound $\beta < 2\sqrt{s} = 1$) and $\beta = 4$ (violating both $\beta < 2\sqrt{s}$ and
  the simpler bound $\delta < 2$ while satisfying $\delta < 1 + \sqrt{C_q} = 1 + \sqrt{19}/4$).
- **`halfNormSq_weak_convergence_witness`** (`WeakConvergence.lean`): instantiates
  `summable_mul_norm_igahdX_sub_sq`, `igahd_objective_isLittleO_of_gt_three`,
  `igahdX_succ_sub_isLittleO_of_gt_three`, and `igahd_weak_convergence` on any real Hilbert space
  for $\alpha = 4 > 3$, $s = 1/4$, $\beta = 2$.
- **`quadratic_beyond_lyapunov_witness`** (`QuadraticSpectral.lean`): instantiates
  `fixed_quadratic_convergence` and `uniform_quadratic_convergence` on `EuclideanSpace ℝ (Fin 2)`
  with degenerate rank-one Hessian $Q = \mathrm{diag}(1, 0)$ (having both a positive mode
  $\lambda_1 = 1$ and a nontrivial nullspace mode $\lambda_2 = 0$), critical inertial parameter
  $\alpha = 3$, $L = 1$, $s = 2/3$, and $\beta = 4\sqrt{2/3}$, where
  $\Psi(2/3) = (3 + \sqrt{11})/2 < 4 = \beta/\sqrt{s} < 9/2 = T(2/3)$ lies strictly outside the
  refined Lyapunov region.
