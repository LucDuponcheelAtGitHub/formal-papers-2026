module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2604_26819.SimplexKearnsSaul
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2604_26819.DimensionMonotonicity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# High-Dimensional Regular-Simplex Lower Bound and Dimension Dependence of `cmgfDim`

This module formalizes the high-dimensional sub-Gaussian convex-order comparison lower bound, its
two-dimensional strict separation from `cmgf`, and its large-dimension asymptotics from Section 2
and Appendix B of Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order*
(`arXiv:2604.26819v2`):

1. **Piecewise-linear simplex support maximum and expectations**: defining
   $f(x) = \max_{i \in \mathrm{Fin}(d + 1)} \langle u_i, x \rangle$ (`simplexMaxFun`), proving its
   convexity, positive homogeneity, Lipschitz continuity, and Gaussian integrability, evaluating
   $\mathbb{E}[f(X)] = d / \sigma_d$ under `simplexUniformLaw u`, proving the centered Gaussian
   projection law identity
   $(\langle G, u_1 \rangle, \dots, \langle G, u_{d + 1} \rangle) \stackrel{d}{=}
   \sqrt{d + 1}(Z_1 - Z_0, \dots, Z_{d + 1} - Z_0)$, and computing
   $\mathbb{E}[f(c G)] = c \sqrt{d + 1}\, m_{d + 1}$ for $c \ge 0$.
2. **High-dimensional regular-simplex lower bound**: defining
   $\underline{c}(d) = d / (\sqrt{d + 1}\, \sigma_d\, m_{d + 1})$ (`simplexLowerBound`) and proving
   $\underline{c}(d) \le c_{\mathrm{mgf}}(d)$ for every $d \ge 2$ (`simplexLowerBound_le_cmgfDim`,
   `div_mul_simplexSigma_mul_gaussianMaxMean_le_cmgfDim`).
3. **Dimension-$2$ evaluation and genuine dimension dependence**: proving
   $\underline{c}(2) = \frac{8}{9}\sqrt{\pi \log 2}$,
   $1 < c_{\mathrm{mgf}} < \underline{c}(2) \le c_{\mathrm{mgf}}(2)$, and
   $c_{\mathrm{mgf}} < c_{\mathrm{mgf}}(d)$ for every $d \ge 2$.
4. **Large-$d$ asymptotics, non-monotonicity, and non-sharpness of $\underline{c}(d)$**: proving the
   factored identity
   $\underline{c}(d) = \frac{d}{d + 1}\sqrt{\frac{d}{d - 1}}\frac{\sqrt{2 \log d}}{m_{d + 1}}$,
   the limit $\underline{c}(d) \to 1$ as $d \to \infty$, non-monotonicity of $\underline{c}(d)$ on
   $d \ge 2$, and strict slack $\underline{c}(d) < c_{\mathrm{mgf}}(d)$ for all sufficiently large
   $d$.

## Main declarations

- `Papers.arxiv_2604_26819.simplexMaxFun`, `Papers.arxiv_2604_26819.convexOn_simplexMaxFun`,
  `Papers.arxiv_2604_26819.simplexMaxFun_smul_of_nonneg`,
  `Papers.arxiv_2604_26819.lipschitzWith_simplexMaxFun`,
  `Papers.arxiv_2604_26819.integrable_simplexMaxFun_multivariateGaussian`,
  `Papers.arxiv_2604_26819.integrable_simplexMaxFun_map_smul_multivariateGaussian`,
  `Papers.arxiv_2604_26819.integral_simplexMaxFun_simplexUniformLaw`,
  `Papers.arxiv_2604_26819.map_inner_multivariateGaussian_eq_centeredGaussian`,
  `Papers.arxiv_2604_26819.integral_simplexMaxFun_stdMultivariateGaussian`,
  `Papers.arxiv_2604_26819.integral_simplexMaxFun_map_smul_multivariateGaussian`.
- `Papers.arxiv_2604_26819.simplexLowerBound`, `Papers.arxiv_2604_26819.simplexLowerBound_pos`,
  `Papers.arxiv_2604_26819.simplexLowerBound_le_of_mem_subgaussianComparisonSet`,
  `Papers.arxiv_2604_26819.simplexLowerBound_le_cmgfDim`,
  `Papers.arxiv_2604_26819.div_mul_simplexSigma_mul_gaussianMaxMean_le_cmgfDim`.
- `Papers.arxiv_2604_26819.simplexLowerBound_two`,
  `Papers.arxiv_2604_26819.eight_div_nine_mul_sqrt_pi_mul_log_two_le_cmgfDim_two`,
  `Papers.arxiv_2604_26819.one_lt_cmgf`, `Papers.arxiv_2604_26819.cmgf_lt_simplexLowerBound_two`,
  `Papers.arxiv_2604_26819.one_lt_simplexLowerBound_two`,
  `Papers.arxiv_2604_26819.cmgfDim_one_lt_cmgfDim_two`,
  `Papers.arxiv_2604_26819.cmgf_lt_cmgfDim_of_two_le`.
- `Papers.arxiv_2604_26819.simplexLowerBound_eq_mul_factors`,
  `Papers.arxiv_2604_26819.tendsto_simplexLowerBound_atTop`,
  `Papers.arxiv_2604_26819.not_monotoneOn_simplexLowerBound`,
  `Papers.arxiv_2604_26819.exists_simplexLowerBound_succ_lt`,
  `Papers.arxiv_2604_26819.eventually_simplexLowerBound_lt_cmgfDim`,
  `Papers.arxiv_2604_26819.exists_forall_ge_simplexLowerBound_lt_cmgfDim`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - `\label{thm:highd}` (lines 185–188, 1477–1486): `Papers.arxiv_2604_26819.simplexLowerBound`,
    `Papers.arxiv_2604_26819.simplexLowerBound_pos`,
    `Papers.arxiv_2604_26819.simplexLowerBound_le_of_mem_subgaussianComparisonSet`,
    `Papers.arxiv_2604_26819.simplexLowerBound_le_cmgfDim`,
    `Papers.arxiv_2604_26819.div_mul_simplexSigma_mul_gaussianMaxMean_le_cmgfDim`.
  - `\label{rk:2d}` and dimension dependence (lines 160–162, 194–202):
    `Papers.arxiv_2604_26819.simplexLowerBound_two`,
    `Papers.arxiv_2604_26819.eight_div_nine_mul_sqrt_pi_mul_log_two_le_cmgfDim_two`,
    `Papers.arxiv_2604_26819.one_lt_cmgf`,
    `Papers.arxiv_2604_26819.cmgf_lt_simplexLowerBound_two`,
    `Papers.arxiv_2604_26819.one_lt_simplexLowerBound_two`,
    `Papers.arxiv_2604_26819.cmgfDim_one_lt_cmgfDim_two`,
    `Papers.arxiv_2604_26819.cmgf_lt_cmgfDim_of_two_le`.
  - `\label{rk:highd}` (lines 204–220): `Papers.arxiv_2604_26819.simplexLowerBound_eq_mul_factors`,
    `Papers.arxiv_2604_26819.tendsto_simplexLowerBound_atTop`,
    `Papers.arxiv_2604_26819.not_monotoneOn_simplexLowerBound`,
    `Papers.arxiv_2604_26819.exists_simplexLowerBound_succ_lt`,
    `Papers.arxiv_2604_26819.eventually_simplexLowerBound_lt_cmgfDim`,
    `Papers.arxiv_2604_26819.exists_forall_ge_simplexLowerBound_lt_cmgfDim`.
  - Appendix B `\label{app:highd}`, `\label{eqn:fd}`, `\label{eqn:fXd}`, `\label{eqn:law}`,
    `\label{eqn:fGd}` (lines 1443–1476): `Papers.arxiv_2604_26819.simplexMaxFun`,
    `Papers.arxiv_2604_26819.convexOn_simplexMaxFun`,
    `Papers.arxiv_2604_26819.simplexMaxFun_smul_of_nonneg`,
    `Papers.arxiv_2604_26819.lipschitzWith_simplexMaxFun`,
    `Papers.arxiv_2604_26819.continuous_simplexMaxFun`,
    `Papers.arxiv_2604_26819.integrable_simplexMaxFun_multivariateGaussian`,
    `Papers.arxiv_2604_26819.integrable_simplexMaxFun_map_smul_multivariateGaussian`,
    `Papers.arxiv_2604_26819.IsRegularSimplexFrame.simplexMaxFun_vertex`,
    `Papers.arxiv_2604_26819.integral_simplexMaxFun_simplexUniformLaw`,
    `Papers.arxiv_2604_26819.map_inner_multivariateGaussian_eq_centeredGaussian`,
    `Papers.arxiv_2604_26819.integral_simplexMaxFun_stdMultivariateGaussian`,
    `Papers.arxiv_2604_26819.integral_simplexMaxFun_map_smul_multivariateGaussian`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_26819

/-! ### 1. Piecewise-linear simplex support maximum and expectations -/

section SimplexMaxFun

/-- Pointwise maximum `f(x) = max_{i ∈ Fin (d + 1)} ⟪u i, x⟫` of inner products against a
`(d + 1)`-tuple of vectors `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexMaxFun {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ inner ℝ (u i) x)

theorem simplexMaxFun_def {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexMaxFun u =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ inner ℝ (u i) x) := by rfl

@[simp, grind =]
theorem simplexMaxFun_apply {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexMaxFun u x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ inner ℝ (u i) x) := by rfl

/-- For every `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, `simplexMaxFun u` is convex on
`Set.univ`. -/
theorem convexOn_simplexMaxFun {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (simplexMaxFun u) := by
  simpa only [simplexMaxFun_def, zero_add, innerSL_apply_apply] using
    convexOn_finset_sup'_affine Finset.univ Finset.univ_nonempty
      (fun _ : Fin (d + 1) ↦ (0 : ℝ)) (fun i ↦ innerSL ℝ (u i))

/-- Positive homogeneity of `simplexMaxFun u`: for `0 ≤ c`,
`simplexMaxFun u (c • x) = c * simplexMaxFun u x`. -/
theorem simplexMaxFun_smul_of_nonneg {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMaxFun u (c • x) = c * simplexMaxFun u x := by
  rw [simplexMaxFun_apply, simplexMaxFun_apply]
  refine le_antisymm ?_ ?_
  · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i hi ↦ ?_
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ inner ℝ (u j) x) hi) hc
  · obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ inner ℝ (u j) x)
    rw [hsup, ← real_inner_smul_right]
    exact Finset.le_sup' (fun j ↦ inner ℝ (u j) (c • x)) hi

/-- `simplexMaxFun u` is Lipschitz with constant `max_i ‖u i‖₊`. -/
theorem lipschitzWith_simplexMaxFun {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖u i‖₊) (simplexMaxFun u) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  rw [simplexMaxFun_apply]
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i hi ↦ ?_
  have hsub : inner ℝ (u i) x = inner ℝ (u i) y + inner ℝ (u i) (x - y) := by
    rw [inner_sub_right]; ring
  have hK : (‖u i‖₊ : ℝ) ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖u j‖₊ : ℝ≥0) := by
    exact_mod_cast Finset.le_sup' (fun j ↦ ‖u j‖₊) hi
  have hdiff : inner ℝ (u i) (x - y) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖u j‖₊ : ℝ≥0) * dist x y :=
    (real_inner_le_norm (u i) (x - y)).trans <| by
      rw [← coe_nnNorm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right hK dist_nonneg
  rw [hsub]
  exact add_le_add (Finset.le_sup' (fun j ↦ inner ℝ (u j) y) hi) hdiff

/-- `simplexMaxFun u` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_simplexMaxFun {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Continuous (simplexMaxFun u) :=
  (lipschitzWith_simplexMaxFun u).continuous

/-- `simplexMaxFun u` is Bochner integrable under any multivariate Gaussian measure
`multivariateGaussian m S` on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_simplexMaxFun_multivariateGaussian {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (simplexMaxFun u) (multivariateGaussian m S) :=
  integrable_of_lipschitzWith_of_integrable_id IsGaussian.integrable_id
    (lipschitzWith_simplexMaxFun u)

/-- For every scalar `c : ℝ`, `simplexMaxFun u` is Bochner integrable under the scaled standard
Gaussian pushforward `(multivariateGaussian 0 1).map (c • ·)`. -/
theorem integrable_simplexMaxFun_map_smul_multivariateGaussian {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Integrable (simplexMaxFun u)
      ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun g ↦ c • g)) := by
  have heq : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun g ↦ c • g) =
      multivariateGaussian 0 (c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 c
  rw [heq]
  exact integrable_simplexMaxFun_multivariateGaussian u 0 _

/-- At any vertex `u i` of a regular simplex frame `u`, `simplexMaxFun u (u i) = d`. -/
theorem IsRegularSimplexFrame.simplexMaxFun_vertex {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u)
    (i : Fin (d + 1)) :
    simplexMaxFun u (u i) = (d : ℝ) := by
  rw [simplexMaxFun_apply]
  refine le_antisymm ?_ ?_
  · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
    rw [hu.inner_apply j i]
    split_ifs
    · exact le_rfl
    · linarith [Nat.cast_nonneg (α := ℝ) d]
  · simpa only [hu.inner_apply i i, ↓reduceIte] using
      Finset.le_sup' (fun j ↦ inner ℝ (u j) (u i)) (Finset.mem_univ i)

/-- Expectation of `simplexMaxFun u` under the rescaled regular-simplex uniform law
`simplexUniformLaw u` for `d ≥ 2`:
`∫ x, simplexMaxFun u x ∂simplexUniformLaw u = d / simplexSigma d`. -/
theorem integral_simplexMaxFun_simplexUniformLaw {d : ℕ} (hd : 2 ≤ d)
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u) :
    ∫ x, simplexMaxFun u x ∂simplexUniformLaw u = (d : ℝ) / simplexSigma d := by
  have hσ : 0 < simplexSigma d := simplexSigma_pos hd
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [integral_simplexUniformLaw]
  simp only [simplexMaxFun_smul_of_nonneg u (inv_nonneg.mpr hσ.le), hu.simplexMaxFun_vertex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp [hd1, hσ.ne']

/-- Centered Gaussian projection law identity: for any regular simplex frame
`u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` and standard Gaussian `G ∼ N(0, I_d)`, the inner
product vector `(⟪G, u_1⟫, …, ⟪G, u_{d+1}⟫)` in `EuclideanSpace ℝ (Fin (d + 1))` has the same law
as `√(d + 1) * (Z_1 - Z_0, …, Z_{d+1} - Z_0)` where `Z_1, …, Z_{d+1} ∼ i.i.d. N(0, 1)` and
`Z_0 = (d + 1)⁻¹ * ∑ j, Z_j`. -/
theorem map_inner_multivariateGaussian_eq_centeredGaussian {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u) :
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
        (fun g ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ inner ℝ g (u i)) =
      (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1).map
        (fun z ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
          √((d : ℝ) + 1) * (z i - (((d : ℝ) + 1)⁻¹) * ∑ j : Fin (d + 1), z j)) := by
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  let L : Matrix (Fin (d + 1)) (Fin d) ℝ := Matrix.of fun i k ↦ u i k
  let J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := ((d : ℝ) + 1)⁻¹ • J
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := √((d : ℝ) + 1) • (1 - P)
  have hL_fun : (fun g : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun i : Fin (d + 1) ↦ inner ℝ g (u i)) =
      fun g ↦ L.toEuclideanLin g + 0 := by
    ext g i
    change inner ℝ g (u i) = (L.mulVec g.ofLp) i + 0
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, Matrix.mulVec, dotProduct,
      Matrix.of_apply, add_zero]
  have hM_fun : (fun z : Fin (d + 1) → ℝ ↦
      WithLp.toLp 2 fun i : Fin (d + 1) ↦
        √((d : ℝ) + 1) * (z i - ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), z j)) =
      (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ M.toEuclideanLin w + 0) ∘ WithLp.toLp 2 := by
    ext z i
    change √((d : ℝ) + 1) * (z i - ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), z j) =
      (M.mulVec z) i + 0
    simp only [M, P, J, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, add_zero]
    simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp
  have hlhs : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
      (fun g ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ inner ℝ g (u i)) =
      multivariateGaussian 0 (L * (1 : Matrix (Fin d) (Fin d) ℝ) * L.transpose) := by
    rw [hL_fun, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
      map_zero, add_zero]
  have hrhs : (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1).map
      (fun z ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        √((d : ℝ) + 1) * (z i - ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), z j)) =
      multivariateGaussian 0 (M * 1 * M.transpose) := by
    have hpi := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin (d + 1)))
    simp only [PiLp.zero_apply] at hpi
    have hM_meas : Measurable (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ M.toEuclideanLin w + 0) :=
      (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
    rw [hM_fun, ← Measure.map_map hM_meas (PiLp.continuous_toLp 2 _).measurable, ← hpi,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one M 0,
      map_zero, add_zero]
  rw [hlhs, hrhs]
  congr 1
  have hJJ : J * J = ((d : ℝ) + 1) • J := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hPP : P * P = P := by
    dsimp [P]; rw [smul_mul_smul_comm, hJJ, smul_smul, mul_assoc, inv_mul_cancel₀ hd1.ne', mul_one]
  have hM_symm : M.transpose = M := by ext i j; simp [M, P, J, Matrix.one_apply, eq_comm]
  have hMM : M * 1 * M.transpose = ((d : ℝ) + 1) • (1 - P) := by
    rw [Matrix.mul_one, hM_symm]; dsimp [M]
    rw [smul_mul_smul_comm, ← sq, Real.sq_sqrt hd1.le]; congr 1
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  rw [hMM, Matrix.mul_one]; ext i j
  have hL_entry : (L * L.transpose) i j = inner ℝ (u i) (u j) := by
    simp [L, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hL_entry, hu.inner_apply i j]
  simp only [P, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  split_ifs <;> [field_simp [hd1.ne']; field_simp [hd1.ne']] <;> ring

private lemma hasSubgaussianMGF_pi_stdGaussian_coord {n : ℕ} (j : Fin n) :
    HasSubgaussianMGF (fun z : Fin n → ℝ ↦ z j) 1
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have hstd : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by
      simpa [mgf] using (TauCeti.Probability.gaussian_exp_integral t).le⟩
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j
  exact (HasSubgaussianMGF.id_map_iff (measurable_pi_apply j).aemeasurable).mp
    (hmp.map_eq.symm ▸ hstd)

/-- Unscaled standard Gaussian expectation of `simplexMaxFun u` for a regular simplex frame `u`:
`∫ g, simplexMaxFun u g ∂multivariateGaussian 0 1 = √(d + 1) * gaussianMaxMean (d + 1)`. -/
theorem integral_simplexMaxFun_stdMultivariateGaussian {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u) :
    ∫ g, simplexMaxFun u g ∂multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) =
      √((d : ℝ) + 1) * gaussianMaxMean (d + 1) := by
  let γ := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let μ := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1
  let maxVec : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun w ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i)
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun g ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ inner ℝ g (u i)
  let Ψ : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
      √((d : ℝ) + 1) * (z i - ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), z j)
  have hmaxVec_cont : Continuous maxVec :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ PiLp.continuous_apply 2 _ i
  have hΦ_meas : Measurable Φ :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_id.inner continuous_const)).measurable
  have hΨ_meas : Measurable Ψ := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
    fun_prop
  have hcomp_Φ : simplexMaxFun u = maxVec ∘ Φ := by
    ext g
    simp [simplexMaxFun_apply, maxVec, Φ, real_inner_comm]
  have hpull1 : ∫ g, simplexMaxFun u g ∂γ = ∫ w, maxVec w ∂(γ.map Φ) := by
    rw [integral_map hΦ_meas.aemeasurable hmaxVec_cont.aestronglyMeasurable, hcomp_Φ]
    rfl
  have hpull2 : ∫ w, maxVec w ∂(μ.map Ψ) = ∫ z, maxVec (Ψ z) ∂μ :=
    integral_map hΨ_meas.aemeasurable hmaxVec_cont.aestronglyMeasurable
  rw [hpull1, map_inner_multivariateGaussian_eq_centeredGaussian hu, hpull2]
  let Mz : (Fin (d + 1) → ℝ) → ℝ :=
    fun z ↦ Finset.univ.sup' ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _⟩ (fun i ↦ z i)
  let Z0 : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), z j
  have hpt : ∀ z : Fin (d + 1) → ℝ, maxVec (Ψ z) = √((d : ℝ) + 1) * (Mz z - Z0 z) := fun z ↦ by
    have hsq_nn : 0 ≤ √((d : ℝ) + 1) := Real.sqrt_nonneg _
    change (Finset.univ.sup' Finset.univ_nonempty fun i ↦ √((d : ℝ) + 1) * (z i - Z0 z)) =
      √((d : ℝ) + 1) * (Mz z - Z0 z)
    refine le_antisymm ?_ ?_
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Finset.le_sup' (fun k ↦ z k) hi) _) hsq_nn
    · obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup'
        ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _⟩ (fun k ↦ z k)
      change √((d : ℝ) + 1) * ((Finset.univ.sup' _ fun k ↦ z k) - Z0 z) ≤ _
      rw [hsup]
      exact Finset.le_sup' (fun k ↦ √((d : ℝ) + 1) * (z k - Z0 z)) hi
  simp_rw [hpt]
  have hMz_int : Integrable Mz μ :=
    integrable_sup'_of_hasSubgaussianMGF _ fun j _ ↦ hasSubgaussianMGF_pi_stdGaussian_coord j
  have hZ0_int : Integrable Z0 μ :=
    (integrable_finsetSum _ fun j _ ↦
      (hasSubgaussianMGF_pi_stdGaussian_coord j).integrable).const_mul _
  have hZ0_zero : ∫ z, Z0 z ∂μ = 0 := by
    dsimp [Z0]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      (hasSubgaussianMGF_pi_stdGaussian_coord j).integrable]
    simp [(hasSubgaussianMGF_pi_stdGaussian_coord _).integral_eq_zero]
  rw [integral_const_mul, integral_sub hMz_int hZ0_int, hZ0_zero, sub_zero,
    ← gaussianMaxMean_of_pos (Nat.succ_pos d)]

/-- Scaled Gaussian expectation of `simplexMaxFun u`: for any regular simplex frame `u` and scalar
`c ≥ 0`, `∫ y, simplexMaxFun u y ∂((multivariateGaussian 0 1).map (c • ·)) =
c * √(d + 1) * gaussianMaxMean (d + 1)`. -/
theorem integral_simplexMaxFun_map_smul_multivariateGaussian {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ y, simplexMaxFun u y
        ∂((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun g ↦ c • g)) =
      c * √((d : ℝ) + 1) * gaussianMaxMean (d + 1) := by
  rw [integral_map (continuous_const_smul c).measurable.aemeasurable
    (continuous_simplexMaxFun u).aestronglyMeasurable]
  simp_rw [simplexMaxFun_smul_of_nonneg u hc]
  rw [integral_const_mul, integral_simplexMaxFun_stdMultivariateGaussian hu, mul_assoc]

end SimplexMaxFun

/-! ### 2. High-dimensional regular-simplex lower bound on `cmgfDim` -/

section HighDimLowerBound

/-- High-dimensional regular-simplex lower-bound sequence
`simplexLowerBound d = d / (√(d + 1) * simplexSigma d * gaussianMaxMean (d + 1))` for the
$d$-dimensional sub-Gaussian convex-order comparison constant `cmgfDim d`. -/
noncomputable def simplexLowerBound (d : ℕ) : ℝ :=
  (d : ℝ) / (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1))

theorem simplexLowerBound_def (d : ℕ) :
    simplexLowerBound d =
      (d : ℝ) / (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1)) := by rfl

/-- For every dimension `d ≥ 2`, `simplexLowerBound d` is strictly positive. -/
theorem simplexLowerBound_pos {d : ℕ} (hd : 2 ≤ d) : 0 < simplexLowerBound d := by
  have hd_pos : 0 < (d : ℝ) := by positivity
  have hd1_pos : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hσ_pos : 0 < simplexSigma d := simplexSigma_pos hd
  have hm_pos : 0 < gaussianMaxMean (d + 1) := gaussianMaxMean_pos (by omega)
  rw [simplexLowerBound_def]
  exact div_pos hd_pos (mul_pos (mul_pos hd1_pos hσ_pos) hm_pos)

/-- Every admissible $d$-dimensional sub-Gaussian comparison constant
`c ∈ subgaussianComparisonSet d` (`d ≥ 2`) satisfies `simplexLowerBound d ≤ c`. -/
theorem simplexLowerBound_le_of_mem_subgaussianComparisonSet {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ} (hc : c ∈ subgaussianComparisonSet d) : simplexLowerBound d ≤ c := by
  obtain ⟨hc_pos, hc_dom⟩ := mem_subgaussianComparisonSet_iff.mp hc
  let u := regularSimplexFrame d
  have hu : IsRegularSimplexFrame u := isRegularSimplexFrame_regularSimplexFrame d
  have hcx := hc_dom (simplexUniformLaw u) inferInstance
    (isSubgaussianVec_one_simplexUniformLaw hd hu)
  have hle := hcx.integral_le (convexOn_simplexMaxFun u) (integrable_simplexUniformLaw u _)
    (integrable_simplexMaxFun_map_smul_multivariateGaussian u c)
  rw [integral_simplexMaxFun_simplexUniformLaw hd hu,
    integral_simplexMaxFun_map_smul_multivariateGaussian hu hc_pos.le] at hle
  have hσ_pos : 0 < simplexSigma d := simplexSigma_pos hd
  have hd1_pos : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : 0 < gaussianMaxMean (d + 1) := gaussianMaxMean_pos (by omega)
  have hden_pos : 0 < √((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1) :=
    mul_pos (mul_pos hd1_pos hσ_pos) hm_pos
  rw [simplexLowerBound_def, div_le_iff₀ hden_pos]
  have hmul : (d : ℝ) ≤ c * (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1)) := by
    have h1 := (div_le_iff₀ hσ_pos).mp hle
    linarith [show c * √((d : ℝ) + 1) * gaussianMaxMean (d + 1) * simplexSigma d =
      c * (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1)) by ring]
  exact hmul

/-- High-dimensional regular-simplex lower bound: for every `d ≥ 2`,
`simplexLowerBound d ≤ cmgfDim d`. -/
theorem simplexLowerBound_le_cmgfDim {d : ℕ} (hd : 2 ≤ d) :
    simplexLowerBound d ≤ cmgfDim d := by
  rw [cmgfDim_def]
  exact le_csInf (subgaussianComparisonSet_nonempty d) fun _ hc ↦
    simplexLowerBound_le_of_mem_subgaussianComparisonSet hd hc

/-- Explicit formula version of the high-dimensional regular-simplex lower bound: for every `d ≥ 2`,
`d / (√(d + 1) * simplexSigma d * gaussianMaxMean (d + 1)) ≤ cmgfDim d`. -/
theorem div_mul_simplexSigma_mul_gaussianMaxMean_le_cmgfDim {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) / (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1)) ≤ cmgfDim d :=
  simplexLowerBound_def d ▸ simplexLowerBound_le_cmgfDim hd

end HighDimLowerBound

/-! ### 3. Two-dimensional evaluation and genuine dimension dependence -/

section TwoDimAndDimensionDependence

/-- In dimension `2`, `simplexLowerBound 2` evaluates to `(8 / 9) * √(π * log 2)`. -/
theorem simplexLowerBound_two :
    simplexLowerBound 2 = (8 / 9 : ℝ) * √(Real.pi * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_log2 : √(Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hlog2).ne'
  have hsq_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [simplexLowerBound_def, simplexSigma_two, gaussianMaxMean_three]
  have hnum : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [hnum]
  have hprod_sigma : √3 * √(3 / (4 * Real.log 2)) = 3 / (2 * √(Real.log 2)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) * (3 / (4 * Real.log 2)) = (3 / 2) ^ 2 / Real.log 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    field_simp [hsq_log2]
  rw [hprod_sigma, Real.sqrt_mul hpi.le]
  push_cast
  field_simp [hsq_log2, hsq_pi]
  ring

/-- In dimension `2`, `(8 / 9) * √(π * log 2) ≤ cmgfDim 2`. -/
theorem eight_div_nine_mul_sqrt_pi_mul_log_two_le_cmgfDim_two :
    (8 / 9 : ℝ) * √(Real.pi * Real.log 2) ≤ cmgfDim 2 :=
  simplexLowerBound_two ▸ simplexLowerBound_le_cmgfDim le_rfl

/-- The one-dimensional comparison constant satisfies `1 < cmgf`. -/
theorem one_lt_cmgf : 1 < cmgf := by
  rw [cmgf_eq_sqrt_pi_div_two]
  have hpi_ne : Real.pi ≠ 2 := fun h ↦
    (Real.sin_lt one_pos).ne (by simpa [h] using Real.sin_pi_div_two)
  have hpi : 2 < Real.pi := lt_of_le_of_ne Real.two_le_pi hpi_ne.symm
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Strict separation `cmgf < simplexLowerBound 2` between the sharp 1D constant `√(π / 2)` and the
2D regular-simplex lower bound `(8 / 9) * √(π * log 2)`. -/
theorem cmgf_lt_simplexLowerBound_two : cmgf < simplexLowerBound 2 := by
  rw [cmgf_eq_sqrt_pi_div_two, simplexLowerBound_two]
  have h89 : (8 / 9 : ℝ) = √((8 / 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h89, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hlog : (81 / 128 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_lt_mul_of_pos_left hlog Real.pi_pos
  linarith

/-- Strict lower bound `1 < simplexLowerBound 2`. -/
theorem one_lt_simplexLowerBound_two : 1 < simplexLowerBound 2 :=
  one_lt_cmgf.trans cmgf_lt_simplexLowerBound_two

/-- Strict dimension jump `cmgfDim 1 < cmgfDim 2` from dimension `1` to dimension `2`. -/
theorem cmgfDim_one_lt_cmgfDim_two : cmgfDim 1 < cmgfDim 2 := by
  rw [cmgfDim_one]
  exact cmgf_lt_simplexLowerBound_two.trans_le (simplexLowerBound_le_cmgfDim le_rfl)

/-- Genuine dimension dependence of `cmgfDim`: for every `d ≥ 2`, `cmgf < cmgfDim d`. -/
theorem cmgf_lt_cmgfDim_of_two_le {d : ℕ} (hd : 2 ≤ d) : cmgf < cmgfDim d :=
  (cmgfDim_one ▸ cmgfDim_one_lt_cmgfDim_two).trans_le (cmgfDim_monotone hd)

end TwoDimAndDimensionDependence

/-! ### 4. Large-`d` asymptotics, non-monotonicity, and non-sharpness of `simplexLowerBound` -/

section LargeDimAsymptotics

/-- Factored algebraic identity for `simplexLowerBound d` (`d ≥ 2`):
`simplexLowerBound d = (d / (d + 1)) * √(d / (d - 1)) * (√(2 * log d) / gaussianMaxMean (d + 1))`.
-/
theorem simplexLowerBound_eq_mul_factors {d : ℕ} (hd : 2 ≤ d) :
    simplexLowerBound d =
      ((d : ℝ) / ((d : ℝ) + 1)) * √((d : ℝ) / ((d : ℝ) - 1)) *
        (√(2 * Real.log (d : ℝ)) / gaussianMaxMean (d + 1)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hσ_pos : 0 < simplexSigma d := simplexSigma_pos hd
  have hm_pos : 0 < gaussianMaxMean (d + 1) := gaussianMaxMean_pos (by omega)
  have hsq_d1_pos : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1_pos
  have hprod :
      √((d : ℝ) + 1) * simplexSigma d * √((d : ℝ) / ((d : ℝ) - 1)) * √(2 * Real.log (d : ℝ)) =
        (d : ℝ) + 1 := by
    rw [simplexSigma_def]
    have hnn1 : 0 ≤ ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) * Real.log (d : ℝ)) :=
      div_nonneg (by nlinarith) (by positivity)
    have hnn2 : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) := div_nonneg hd_pos.le hdm1_pos.le
    rw [← Real.sqrt_mul hd1_pos.le, ← Real.sqrt_mul (mul_nonneg hd1_pos.le hnn1),
      ← Real.sqrt_mul (mul_nonneg (mul_nonneg hd1_pos.le hnn1) hnn2)]
    have hinside : ((d : ℝ) + 1) * (((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) * Real.log (d : ℝ))) *
        ((d : ℝ) / ((d : ℝ) - 1)) * (2 * Real.log (d : ℝ)) = ((d : ℝ) + 1) ^ 2 := by
      field_simp [hd_pos.ne', hdm1_pos.ne', hlog_pos.ne']
      ring
    rw [hinside, Real.sqrt_sq hd1_pos.le]
  rw [simplexLowerBound_def]
  have h1 : √((d : ℝ) / ((d : ℝ) - 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : √(2 * Real.log (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (d : ℝ) / (√((d : ℝ) + 1) * simplexSigma d * gaussianMaxMean (d + 1))
      = (d : ℝ) * √((d : ℝ) / ((d : ℝ) - 1)) * √(2 * Real.log (d : ℝ)) /
          ((√((d : ℝ) + 1) * simplexSigma d * √((d : ℝ) / ((d : ℝ) - 1)) *
            √(2 * Real.log (d : ℝ))) * gaussianMaxMean (d + 1)) := by
        field_simp [hsq_d1_pos.ne', hσ_pos.ne', hm_pos.ne', h1, h2]
    _ = ((d : ℝ) / ((d : ℝ) + 1)) * √((d : ℝ) / ((d : ℝ) - 1)) *
          (√(2 * Real.log (d : ℝ)) / gaussianMaxMean (d + 1)) := by
        rw [hprod]; field_simp [hd1_pos.ne', hm_pos.ne']

private lemma tendsto_log_natCast_div_log_add_one :
    Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / Real.log (((d + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hlow : Tendsto (fun d : ℕ ↦ 1 - (d : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
    have hlog4 : 1 ≤ Real.log ((d : ℝ) + 1) := by
      have h4 : (4 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have hlog4_ge : 1 ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_two_gt_d9]
      exact hlog4_ge.trans (Real.log_le_log (by norm_num) h4)
    have hlog_pos : 0 < Real.log ((d : ℝ) + 1) := zero_lt_one.trans_le hlog4
    have hdiff : Real.log ((d : ℝ) + 1) - Real.log (d : ℝ) ≤ (d : ℝ)⁻¹ := by
      rw [← Real.log_div hd1_pos.ne' hd_pos.ne',
        show ((d : ℝ) + 1) / (d : ℝ) = (d : ℝ)⁻¹ + 1 by field_simp [hd_pos.ne']; ring]
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (Real.add_one_le_exp _)
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
    rw [hcast, le_div_iff₀ hlog_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlog4 (inv_nonneg.mpr hd_pos.le)]
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have hlog_pos : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos (by linarith)
    exact (div_le_one hlog_pos).mpr (Real.log_le_log hd_pos (by linarith))

/-- Large-dimension limit `simplexLowerBound d → 1` as `d → ∞`. -/
theorem tendsto_simplexLowerBound_atTop : Tendsto simplexLowerBound atTop (𝓝 1) := by
  have hf1 : Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun d : ℕ ↦ 1 - ((d : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d _
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]; ring
  have hf2 : Tendsto (fun d : ℕ ↦ √((d : ℝ) / ((d : ℝ) - 1))) atTop (𝓝 1) := by
    have hinner : Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun d : ℕ ↦ 1 + ((d : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
        simpa only [Function.comp_def, add_zero, sub_eq_add_neg] using
          (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hdm1]; ring
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hinner
  have hf3a : Tendsto (fun d : ℕ ↦ √(Real.log (d : ℝ) / Real.log (((d + 1 : ℕ) : ℝ))))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp tendsto_log_natCast_div_log_add_one
  have hf3b : Tendsto
      (fun d : ℕ ↦ (gaussianMaxMean (d + 1) / √(2 * Real.log (((d + 1 : ℕ) : ℝ))))⁻¹)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (tendsto_gaussianMaxMean_div_sqrt_two_mul_log.comp (tendsto_add_atTop_nat 1)).inv₀
        one_ne_zero
  have hprod : Tendsto (fun d : ℕ ↦
      ((d : ℝ) / ((d : ℝ) + 1)) * √((d : ℝ) / ((d : ℝ) - 1)) *
        (√(Real.log (d : ℝ) / Real.log (((d + 1 : ℕ) : ℝ))) *
          (gaussianMaxMean (d + 1) / √(2 * Real.log (((d + 1 : ℕ) : ℝ))))⁻¹))
      atTop (𝓝 1) := by
    simpa only [mul_one] using (hf1.mul hf2).mul (hf3a.mul hf3b)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [simplexLowerBound_eq_mul_factors hd]
  congr 1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_d : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlog_d1 : 0 < Real.log (((d + 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < d + 1))
  have hm_pos : 0 < gaussianMaxMean (d + 1) := gaussianMaxMean_pos (by omega)
  have hsq_d1_ne : √(Real.log (((d + 1 : ℕ) : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hlog_d1).ne'
  have hsq_2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [Real.sqrt_div hlog_d.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, inv_div]
  field_simp [hm_pos.ne', hsq_d1_ne, hsq_2_ne]

/-- The regular-simplex lower-bound sequence `simplexLowerBound` is not monotone on `{d | 2 ≤ d}`.
-/
theorem not_monotoneOn_simplexLowerBound : ¬ MonotoneOn simplexLowerBound (Set.Ici 2) := by
  intro hmono
  have hev : ∀ᶠ d in atTop, simplexLowerBound 2 ≤ simplexLowerBound d := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    exact hmono (Set.mem_Ici.mpr le_rfl) hd hd
  have hle : simplexLowerBound 2 ≤ 1 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_simplexLowerBound_atTop hev
  exact not_lt_of_ge hle one_lt_simplexLowerBound_two

/-- As `d ≥ 2` increases, `simplexLowerBound` strictly decreases at some step
`simplexLowerBound (d + 1) < simplexLowerBound d`. -/
theorem exists_simplexLowerBound_succ_lt :
    ∃ d ≥ 2, simplexLowerBound (d + 1) < simplexLowerBound d := by
  by_contra! hle
  refine not_monotoneOn_simplexLowerBound ?_
  rintro a ha b - hab
  induction hab with
  | refl => exact le_rfl
  | step hk ih => exact ih.trans (hle _ (le_trans ha hk))

/-- For all sufficiently large dimensions `d`, `simplexLowerBound d` is strictly smaller than
`cmgfDim d` (hence non-sharp). -/
theorem eventually_simplexLowerBound_lt_cmgfDim :
    ∀ᶠ d in atTop, simplexLowerBound d < cmgfDim d := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_simplexLowerBound_atTop.eventually (gt_mem_nhds one_lt_simplexLowerBound_two)]
    with d hd hlt
  exact hlt.trans_le ((simplexLowerBound_le_cmgfDim le_rfl).trans (cmgfDim_monotone hd))

/-- Explicit threshold formulation of non-sharpness: there exists `N ≥ 2` such that
`simplexLowerBound d < cmgfDim d` for every `d ≥ N`. -/
theorem exists_forall_ge_simplexLowerBound_lt_cmgfDim :
    ∃ N ≥ 2, ∀ d ≥ N, simplexLowerBound d < cmgfDim d := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp eventually_simplexLowerBound_lt_cmgfDim
  exact ⟨max M 2, le_max_right M 2, fun d hd ↦ hM d (le_of_max_le_left hd)⟩

end LargeDimAsymptotics

end Papers.arxiv_2604_26819
