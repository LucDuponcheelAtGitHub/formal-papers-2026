module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Probability.ConvexOrder.Coupling
public import Papers.arxiv_2604_26819.HighDimComparison

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Sharpness of the Planar Regular-Simplex Sub-Gaussian Comparison Constant

This module formalizes the explicit two-dimensional martingale coupling and sharpness proof for the
planar regular-simplex sub-Gaussian law from Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian
Comparison in Convex Order* (`arXiv:2604.26819v2`):

1. **Planar equilateral-triangle vertices and regular simplex frame**: defining the centered unit
   triangle vertices $v_j = (\cos(2\pi j / 3), \sin(2\pi j / 3)) \in \mathbb{R}^2$
   (`planarTriangleUnitVertex`), their explicit coordinates $(1, 0)$, $(-1/2, \sqrt{3}/2)$, and
   $(-1/2, -\sqrt{3}/2)$, the scaled regular simplex frame $u_j = \sqrt{2}\, v_j$
   (`planarSimplexFrame`), and the rescaled vertex radius $\tau = \sqrt{8 \log 2 / 3}$
   (`planarSimplexScale`) realizing `simplexUniformLaw planarSimplexFrame` as
   $\frac{1}{3} \sum_{j = 0}^2 \delta_{\tau v_j}$.
2. **Equal-angle three-cone partition and Gaussian martingale coupling**: defining the closed
   maximal-inner-product cones $C_j = \{x \in \mathbb{R}^2 : \forall k,\; \langle v_k, x \rangle
   \le \langle v_j, x \rangle\}$ (`planarClosedCone`) and their disjoint Borel tie-breaking
   modification (`planarCone`), proving $\gamma_2(C_j) = 1 / 3$ and the set-integral identity
   $\int_{C_j} Z\, d\gamma_2 = \frac{1}{3} \tau v_j$ for
   $Z = \frac{8}{9}\sqrt{\pi \log 2}\, G$ (`planarScaledGaussianRV`) under
   $\gamma_2 = \mathcal{N}(0_2, I_2)$ via three-fold rotational invariance, coordinate reflection
   symmetry, and the Gaussian simplex-maximum expectation, and establishing the one-step martingale
   coupling $\mathbb{E}[Z \mid Y] = Y$ (`isMartingaleCoupling_planarConeCouplingRV`) for
   $Y = \sum_{j = 0}^2 \tau v_j \mathbf{1}_{G \in C_j}$ (`planarConeCouplingRV`).
3. **Convex-order domination and sharpness for planar regular-simplex laws**: deducing convex-order
   domination of `simplexUniformLaw u` by $c\, G$ ($G \sim \mathcal{N}(0_2, I_2)$)
   at $c = \frac{8}{9}\sqrt{\pi \log 2}$ for `planarSimplexFrame` and, by orthogonal invariance,
   for every planar regular simplex frame `u` (`isConvexOrderLe_simplexUniformLaw_two`,
   `isRVConvexOrderLe_simplexUniformLaw_two`), and proving that $\frac{8}{9}\sqrt{\pi \log 2}$ is
   the least positive Gaussian comparison constant dominating `simplexUniformLaw u` in convex order
   (`isLeast_planar_simplex_comparison`).

## Main declarations

- `Papers.arxiv_2604_26819.planarTriangleUnitVertex`,
  `Papers.arxiv_2604_26819.planarTriangleUnitVertex_zero`,
  `Papers.arxiv_2604_26819.planarTriangleUnitVertex_one`,
  `Papers.arxiv_2604_26819.planarTriangleUnitVertex_two`,
  `Papers.arxiv_2604_26819.planarSimplexFrame`,
  `Papers.arxiv_2604_26819.isRegularSimplexFrame_planarSimplexFrame`,
  `Papers.arxiv_2604_26819.planarSimplexScale`,
  `Papers.arxiv_2604_26819.inv_simplexSigma_two_smul_planarSimplexFrame`,
  `Papers.arxiv_2604_26819.simplexUniformLaw_planarSimplexFrame`.
- `Papers.arxiv_2604_26819.planarClosedCone`, `Papers.arxiv_2604_26819.measure_planarClosedCone`,
  `Papers.arxiv_2604_26819.planarCone`,
  `Papers.arxiv_2604_26819.planarCone_ae_eq_planarClosedCone`,
  `Papers.arxiv_2604_26819.planarConeCouplingRV`,
  `Papers.arxiv_2604_26819.planarConeCouplingRV_ae_eq_sum_planarClosedCone`,
  `Papers.arxiv_2604_26819.hasLaw_planarConeCouplingRV`,
  `Papers.arxiv_2604_26819.planarScaledGaussianRV`,
  `Papers.arxiv_2604_26819.setIntegral_planarScaledGaussianRV_planarClosedCone`,
  `Papers.arxiv_2604_26819.condMean_planarScaledGaussianRV_planarClosedCone`,
  `Papers.arxiv_2604_26819.isMartingaleCoupling_planarConeCouplingRV`,
  `Papers.arxiv_2604_26819.condExp_planarScaledGaussianRV_ae_eq`.
- `Papers.arxiv_2604_26819.isConvexOrderLe_planarSimplexFrame`,
  `Papers.arxiv_2604_26819.isConvexOrderLe_simplexUniformLaw_two`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_simplexUniformLaw_two`,
  `Papers.arxiv_2604_26819.integral_simplexMaxFun_eq_planar_comparison`,
  `Papers.arxiv_2604_26819.isLeast_planar_simplex_comparison`,
  `Papers.arxiv_2604_26819.sInf_planar_simplex_comparison`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - `\label{rk:2d}` (lines 194–202): `Papers.arxiv_2604_26819.isLeast_planar_simplex_comparison`,
    `Papers.arxiv_2604_26819.sInf_planar_simplex_comparison`,
    `Papers.arxiv_2604_26819.integral_simplexMaxFun_eq_planar_comparison`.
  - Appendix C `\label{app:sharp2}`, `\label{lem:X}`, `\label{eqn:EZY}` (lines 1488–1560):
    `planarTriangleUnitVertex`, `planarSimplexFrame`,
    `Papers.arxiv_2604_26819.isRegularSimplexFrame_planarSimplexFrame`,
    `Papers.arxiv_2604_26819.planarSimplexScale`,
    `Papers.arxiv_2604_26819.simplexUniformLaw_planarSimplexFrame`,
    `Papers.arxiv_2604_26819.planarClosedCone`, `Papers.arxiv_2604_26819.planarCone`,
    `Papers.arxiv_2604_26819.planarConeCouplingRV`,
    `Papers.arxiv_2604_26819.planarScaledGaussianRV`,
    `Papers.arxiv_2604_26819.measure_planarClosedCone`,
    `Papers.arxiv_2604_26819.setIntegral_planarScaledGaussianRV_planarClosedCone`,
    `Papers.arxiv_2604_26819.condMean_planarScaledGaussianRV_planarClosedCone`,
    `Papers.arxiv_2604_26819.isMartingaleCoupling_planarConeCouplingRV`,
    `Papers.arxiv_2604_26819.condExp_planarScaledGaussianRV_ae_eq`,
    `Papers.arxiv_2604_26819.isConvexOrderLe_planarSimplexFrame`,
    `Papers.arxiv_2604_26819.isConvexOrderLe_simplexUniformLaw_two`,
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_simplexUniformLaw_two`.
-/

public section

open Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_26819

/-! ### 1. Planar equilateral-triangle vertices, simplex frame, and uniform law -/

section PlanarSimplexFrame

/-- Unit-circle vertices `v_j = (cos (2π j / 3), sin (2π j / 3))` (`j : Fin 3`) of a centered
equilateral triangle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarTriangleUnitVertex (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (j : ℝ) / 3), Real.sin (2 * Real.pi * (j : ℝ) / 3)]

theorem planarTriangleUnitVertex_def (j : Fin 3) :
    planarTriangleUnitVertex j = WithLp.toLp 2
      ![Real.cos (2 * Real.pi * (j : ℝ) / 3), Real.sin (2 * Real.pi * (j : ℝ) / 3)] := by rfl

@[simp, grind =]
theorem planarTriangleUnitVertex_apply_zero (j : Fin 3) :
    planarTriangleUnitVertex j 0 = Real.cos (2 * Real.pi * (j : ℝ) / 3) := by rfl

@[simp, grind =]
theorem planarTriangleUnitVertex_apply_one (j : Fin 3) :
    planarTriangleUnitVertex j 1 = Real.sin (2 * Real.pi * (j : ℝ) / 3) := by rfl

/-- Explicit coordinates `v_0 = (1, 0)` of `planarTriangleUnitVertex 0`. -/
theorem planarTriangleUnitVertex_zero : planarTriangleUnitVertex 0 = WithLp.toLp 2 ![1, 0] := by
  ext k; fin_cases k <;> simp

/-- Explicit coordinates `v_1 = (-1 / 2, √3 / 2)` of `planarTriangleUnitVertex 1`. -/
theorem planarTriangleUnitVertex_one :
    planarTriangleUnitVertex 1 = WithLp.toLp 2 ![-1 / 2, √3 / 2] := by
  have hang : 2 * Real.pi * ((1 : Fin 3) : ℝ) / 3 = Real.pi - Real.pi / 3 := by norm_num; ring
  ext k; fin_cases k
  · simp only [Fin.zero_eta, planarTriangleUnitVertex_apply_zero, hang, Real.cos_pi_sub,
      Real.cos_pi_div_three, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, planarTriangleUnitVertex_apply_one, hang, Real.sin_pi_sub,
      Real.sin_pi_div_three, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Explicit coordinates `v_2 = (-1 / 2, -√3 / 2)` of `planarTriangleUnitVertex 2`. -/
theorem planarTriangleUnitVertex_two :
    planarTriangleUnitVertex 2 = WithLp.toLp 2 ![-1 / 2, -√3 / 2] := by
  have hang : 2 * Real.pi * ((2 : Fin 3) : ℝ) / 3 = Real.pi / 3 + Real.pi := by norm_num; ring
  ext k; fin_cases k
  · simp only [Fin.zero_eta, planarTriangleUnitVertex_apply_zero, hang, Real.cos_add_pi,
      Real.cos_pi_div_three, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, planarTriangleUnitVertex_apply_one, hang, Real.sin_add_pi,
      Real.sin_pi_div_three, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Pairwise inner products `⟪v_i, v_j⟫ = if i = j then 1 else -1 / 2` of the planar unit triangle
vertices. -/
theorem inner_planarTriangleUnitVertex (i j : Fin 3) :
    inner ℝ (planarTriangleUnitVertex i) (planarTriangleUnitVertex j) =
      if i = j then 1 else -1 / 2 := by
  have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      planarTriangleUnitVertex_zero, planarTriangleUnitVertex_one, planarTriangleUnitVertex_two,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial] <;> nlinarith [hsq3]

/-- Every vertex `planarTriangleUnitVertex j` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_planarTriangleUnitVertex (j : Fin 3) : ‖planarTriangleUnitVertex j‖ = 1 := by
  have hsq : ‖planarTriangleUnitVertex j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_planarTriangleUnitVertex, ite_eq_left rfl]
  nlinarith [norm_nonneg (planarTriangleUnitVertex j)]

/-- Distinct vertices `planarTriangleUnitVertex i` and `planarTriangleUnitVertex j` are unequal. -/
theorem planarTriangleUnitVertex_injective : Function.Injective planarTriangleUnitVertex := by
  intro i j hij; by_contra hne
  have h1 := inner_planarTriangleUnitVertex i j
  rw [ite_eq_right hne, hij, real_inner_self_eq_norm_sq, norm_planarTriangleUnitVertex] at h1
  norm_num at h1

/-- Explicit planar regular simplex frame `u_i = √2 • v_i` (`i : Fin 3`) in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSimplexFrame (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  √2 • planarTriangleUnitVertex i

theorem planarSimplexFrame_def : planarSimplexFrame = fun i ↦ √2 • planarTriangleUnitVertex i :=
  by rfl

@[simp, grind =]
theorem planarSimplexFrame_apply (i : Fin 3) :
    planarSimplexFrame i = √2 • planarTriangleUnitVertex i := by rfl

/-- `planarSimplexFrame` is a regular simplex frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRegularSimplexFrame_planarSimplexFrame : IsRegularSimplexFrame planarSimplexFrame := by
  rw [isRegularSimplexFrame_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [planarSimplexFrame_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      norm_planarTriangleUnitVertex, mul_one, Real.sq_sqrt zero_le_two]
    norm_num
  · rw [planarSimplexFrame_apply, planarSimplexFrame_apply, real_inner_smul_left,
      real_inner_smul_right, inner_planarTriangleUnitVertex, ite_eq_right hij, ← mul_assoc,
      Real.mul_self_sqrt zero_le_two]
    norm_num

/-- Rescaled vertex radius `τ = √(8 * log 2 / 3)` of the planar $1$-sub-Gaussian triangle law. -/
noncomputable def planarSimplexScale : ℝ := √(8 * Real.log 2 / 3)

theorem planarSimplexScale_def : planarSimplexScale = √(8 * Real.log 2 / 3) := by rfl

/-- `planarSimplexScale` is strictly positive. -/
theorem planarSimplexScale_pos : 0 < planarSimplexScale := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact planarSimplexScale_def ▸ Real.sqrt_pos.mpr (by positivity)

/-- Scalar identity `(simplexSigma 2)⁻¹ * √2 = planarSimplexScale`. -/
theorem inv_simplexSigma_two_mul_sqrt_two : (simplexSigma 2)⁻¹ * √2 = planarSimplexScale := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [simplexSigma_two, planarSimplexScale_def, ← Real.sqrt_inv, inv_div,
    ← Real.sqrt_mul (by positivity)]
  congr 1; ring

/-- Each rescaled frame vertex `(simplexSigma 2)⁻¹ • planarSimplexFrame j` equals
`planarSimplexScale • planarTriangleUnitVertex j`. -/
theorem inv_simplexSigma_two_smul_planarSimplexFrame (j : Fin 3) :
    (simplexSigma 2)⁻¹ • planarSimplexFrame j =
      planarSimplexScale • planarTriangleUnitVertex j := by
  rw [planarSimplexFrame_apply, smul_smul, inv_simplexSigma_two_mul_sqrt_two]

/-- Explicit three-atom representation
`simplexUniformLaw planarSimplexFrame = (1 / 3) • ∑ j, δ_{τ • v_j}` in dimension `2`. -/
theorem simplexUniformLaw_planarSimplexFrame :
    simplexUniformLaw planarSimplexFrame = ENNReal.ofReal (1 / 3 : ℝ) •
      ∑ j : Fin 3, Measure.dirac (planarSimplexScale • planarTriangleUnitVertex j) := by
  rw [simplexUniformLaw_def]; simp_rw [inv_simplexSigma_two_smul_planarSimplexFrame]
  congr 2; norm_num

end PlanarSimplexFrame

/-! ### 2. Equal-angle three-cone partition and explicit Gaussian martingale coupling -/

section PlanarConeMartingaleCoupling

private noncomputable def planarRotLin (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp <;> ring

private lemma planarRotLin_comp_apply (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotLin α (planarRotLin β x) = planarRotLin (α + β) x := by
  ext k
  fin_cases k <;>
    simp [planarRotLin, Real.cos_add, Real.sin_add] <;> ring

private lemma planarRotLin_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotLin 0 x = x := by
  ext k; fin_cases k <;> simp [planarRotLin]

private noncomputable def planarRotation (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := LinearEquiv.ofLinearMap (planarRotLin θ) (planarRotLin (-θ))
    (LinearMap.ext fun x ↦ by simp [planarRotLin_comp_apply, planarRotLin_zero_apply])
    (LinearMap.ext fun x ↦ by simp [planarRotLin_comp_apply, planarRotLin_zero_apply])
  norm_map' x := by
    change ‖planarRotLin θ x‖ = ‖x‖
    have hsq : ‖planarRotLin θ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [planarRotLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (planarRotLin θ x), norm_nonneg x]

private lemma planarRotLin_unitZero (θ : ℝ) :
    planarRotLin θ (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext m; fin_cases m <;> simp [planarRotLin]

private lemma planarRotation_planarTriangleUnitVertex (j k : Fin 3) :
    planarRotation (2 * Real.pi * (j : ℝ) / 3) (planarTriangleUnitVertex k) =
      planarTriangleUnitVertex (j + k) := by
  change planarRotLin (2 * Real.pi * (j : ℝ) / 3) (planarTriangleUnitVertex k) = _
  rw [planarTriangleUnitVertex_def k, ← planarRotLin_unitZero, planarRotLin_comp_apply,
    planarTriangleUnitVertex_def, planarRotLin_unitZero]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.add_def,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMod, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, zero_add, add_zero]
  · rw [show 2 * Real.pi * 1 / 3 + 2 * Real.pi * 1 / 3 = 2 * Real.pi * 2 / 3 by ring]
  · rw [show 2 * Real.pi * 1 / 3 + 2 * Real.pi * 2 / 3 = 0 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [show 2 * Real.pi * 2 / 3 + 2 * Real.pi * 1 / 3 = 0 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [show 2 * Real.pi * 2 / 3 + 2 * Real.pi * 2 / 3 =
        2 * Real.pi * 1 / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]

private noncomputable def planarReflectYLin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by ext k; fin_cases k <;> simp [add_comm]
  map_smul' r x := by ext k; fin_cases k <;> simp

private noncomputable def planarReflectY :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := LinearEquiv.ofInvolutive planarReflectYLin fun x ↦ by
    ext k; fin_cases k <;> simp [planarReflectYLin]
  norm_map' x := by
    change ‖planarReflectYLin x‖ = ‖x‖
    have hsq : ‖planarReflectYLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [planarReflectYLin]
    nlinarith [norm_nonneg (planarReflectYLin x), norm_nonneg x]

private lemma planarReflectY_apply_planarReflectY (y : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY y) = y := by
  ext m; fin_cases m <;> simp [planarReflectY, planarReflectYLin]

private lemma planarReflectY_planarTriangleUnitVertex (k : Fin 3) :
    planarReflectY (planarTriangleUnitVertex k) = planarTriangleUnitVertex (-k) := by
  fin_cases k
  · change planarReflectY (planarTriangleUnitVertex 0) = planarTriangleUnitVertex 0
    rw [planarTriangleUnitVertex_zero]; ext m; fin_cases m <;>
      simp [planarReflectY, planarReflectYLin]
  · change planarReflectY (planarTriangleUnitVertex 1) = planarTriangleUnitVertex 2
    rw [planarTriangleUnitVertex_one, planarTriangleUnitVertex_two]; ext m; fin_cases m
    · simp [planarReflectY, planarReflectYLin]
    · simp [planarReflectY, planarReflectYLin]; ring
  · change planarReflectY (planarTriangleUnitVertex 2) = planarTriangleUnitVertex 1
    rw [planarTriangleUnitVertex_two, planarTriangleUnitVertex_one]; ext m; fin_cases m
    · simp [planarReflectY, planarReflectYLin]
    · simp [planarReflectY, planarReflectYLin]; ring

private lemma measurePreserving_linearIsometryEquiv_stdMultivariateGaussian {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) where
  measurable := U.continuous.measurable
  map_eq := by simp [stdGaussian_map U]

/-- Closed equal-angle cone
`C_j = {x ∈ ℝ^2 | ∀ k, ⟪v_k, x⟫ ≤ ⟪v_j, x⟫}` (`j : Fin 3`) where `v_j` maximizes inner product
among the three triangle vertices. -/
def planarClosedCone (j : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ k : Fin 3,
    inner ℝ (planarTriangleUnitVertex k) x ≤ inner ℝ (planarTriangleUnitVertex j) x}

theorem planarClosedCone_def (j : Fin 3) :
    planarClosedCone j = {x | ∀ k : Fin 3,
      inner ℝ (planarTriangleUnitVertex k) x ≤ inner ℝ (planarTriangleUnitVertex j) x} := by rfl

@[simp, grind =]
theorem mem_planarClosedCone_iff {j : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarClosedCone j ↔ ∀ k : Fin 3,
      inner ℝ (planarTriangleUnitVertex k) x ≤ inner ℝ (planarTriangleUnitVertex j) x := by rfl

/-- Characterization of `planarClosedCone j` via the finite supremum `max_{k} ⟪v_k, x⟫ ≤ ⟪v_j, x⟫`.
-/
theorem mem_planarClosedCone_iff_sup'_le {j : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarClosedCone j ↔ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 3 ↦ inner ℝ (planarTriangleUnitVertex k) x) ≤
      inner ℝ (planarTriangleUnitVertex j) x := by
  rw [mem_planarClosedCone_iff, Finset.sup'_le_iff]
  exact ⟨fun h k _ ↦ h k, fun h k ↦ h k (Finset.mem_univ k)⟩

/-- Each `planarClosedCone j` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarClosedCone (j : Fin 3) : IsClosed (planarClosedCone j) := by
  rw [show planarClosedCone j = ⋂ k : Fin 3,
      {x | inner ℝ (planarTriangleUnitVertex k) x ≤ inner ℝ (planarTriangleUnitVertex j) x} by
      ext x; simp]
  exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)

/-- Each `planarClosedCone j` is Borel measurable. -/
theorem measurableSet_planarClosedCone (j : Fin 3) : MeasurableSet (planarClosedCone j) :=
  (isClosed_planarClosedCone j).measurableSet

/-- The three closed cones `planarClosedCone 0`, `planarClosedCone 1`, `planarClosedCone 2` cover
`EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_planarClosedCone : (⋃ j : Fin 3, planarClosedCone j) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin 3 ↦ inner ℝ (planarTriangleUnitVertex k) x)
  exact ⟨j, mem_planarClosedCone_iff_sup'_le.mpr hj.le⟩

private lemma planarRotation_mem_planarClosedCone_iff (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotation (2 * Real.pi * (j : ℝ) / 3) x ∈ planarClosedCone j ↔ x ∈ planarClosedCone 0 := by
  let R := planarRotation (2 * Real.pi * (j : ℝ) / 3)
  have hvj : planarTriangleUnitVertex j = R (planarTriangleUnitVertex 0) := by
    simpa [R] using (planarRotation_planarTriangleUnitVertex j 0).symm
  rw [mem_planarClosedCone_iff, mem_planarClosedCone_iff]
  refine ⟨fun h m ↦ ?_, fun h k ↦ ?_⟩
  · have hm := h (j + m)
    rwa [← planarRotation_planarTriangleUnitVertex j m, hvj, R.inner_map_map, R.inner_map_map] at hm
  · rw [show planarTriangleUnitVertex k = R (planarTriangleUnitVertex (-j + k)) by
        simpa [R] using (planarRotation_planarTriangleUnitVertex j (-j + k)).symm,
      hvj, R.inner_map_map, R.inner_map_map]
    exact h (-j + k)

private lemma preimage_planarRotation_planarClosedCone (j : Fin 3) :
    planarRotation (2 * Real.pi * (j : ℝ) / 3) ⁻¹' planarClosedCone j = planarClosedCone 0 := by
  ext x; exact planarRotation_mem_planarClosedCone_iff j x

private lemma preimage_planarReflectY_planarClosedCone_zero :
    planarReflectY ⁻¹' planarClosedCone 0 = planarClosedCone 0 := by
  ext x
  change planarReflectY x ∈ planarClosedCone 0 ↔ x ∈ planarClosedCone 0
  rw [mem_planarClosedCone_iff, mem_planarClosedCone_iff]
  have hinner : ∀ k : Fin 3,
      inner ℝ (planarTriangleUnitVertex k) (planarReflectY x) =
        inner ℝ (planarTriangleUnitVertex (-k)) x := fun k ↦ by
    rw [← planarReflectY_apply_planarReflectY (planarTriangleUnitVertex k),
      planarReflectY.inner_map_map, planarReflectY_planarTriangleUnitVertex]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simpa [hinner] using h (-k)
  · simpa [hinner] using h (-k)

private lemma measure_hyperplane_eq_zero {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) {x | inner ℝ w x = 0} = 0 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ w
  have hset : {x : EuclideanSpace ℝ (Fin 2) | inner ℝ w x = 0} = L ⁻¹' {(0 : ℝ)} := by rfl
  rw [hset, multivariateGaussian_zero_one,
    ← Measure.map_apply L.measurable (measurableSet_singleton 0), IsGaussian.map_eq_gaussianReal L,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hnorm_pos : 0 < ‖L‖ ^ 2 := by
    rw [show ‖L‖ = ‖w‖ from innerSL_apply_norm ℝ w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hv_ne : (‖L‖ ^ 2).toNNReal ≠ 0 := mt Real.toNNReal_eq_zero.mp (not_le.mpr hnorm_pos)
  have : NullSingletonClass (gaussianReal 0 (‖L‖ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  exact measure_singleton 0

/-- Distinct closed cones `planarClosedCone i` and `planarClosedCone j` (`i ≠ j`) intersect in a
`multivariateGaussian 0 1`-null ray. -/
theorem measure_planarClosedCone_inter_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (planarClosedCone i ∩ planarClosedCone j) = 0 := by
  have hw : planarTriangleUnitVertex i - planarTriangleUnitVertex j ≠ 0 :=
    sub_ne_zero.mpr (planarTriangleUnitVertex_injective.ne hij)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_hyperplane_eq_zero hw)
  have h1 := hx.1 j; have h2 := hx.2 i
  change inner ℝ (planarTriangleUnitVertex i - planarTriangleUnitVertex j) x = 0
  rw [inner_sub_left]; linarith

private lemma ae_existsUnique_mem_planarClosedCone :
    ∀ᵐ g ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ),
      ∃! j : Fin 3, g ∈ planarClosedCone j := by
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hN : γ₂ (⋃ i : Fin 3, ⋃ j : Fin 3, ⋃ (_ : i ≠ j),
      planarClosedCone i ∩ planarClosedCone j) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ measure_planarClosedCone_inter_eq_zero hij
  rw [ae_iff]
  refine measure_mono_null (fun g hg ↦ ?_) hN
  obtain ⟨j, hj⟩ := mem_iUnion.mp (iUnion_planarClosedCone ▸ mem_univ g)
  have hnot_unique : ¬ ∀ k : Fin 3, g ∈ planarClosedCone k → k = j := fun hu ↦ hg ⟨j, hj, hu⟩
  push Not at hnot_unique
  obtain ⟨k, hk, hkj⟩ := hnot_unique
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hkj, hk, hj⟩⟩⟩

private lemma sum_indicator_of_existsUnique {α β : Type*} [AddCommMonoid β]
    {s : Fin 3 → Set α} {f : Fin 3 → α → β} {x : α} {j : Fin 3} (hj : x ∈ s j)
    (huniq : ∀ k, x ∈ s k → k = j) :
    (∑ k : Fin 3, (s k).indicator (f k) x) = f j x := by
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hj _
  · exact fun k _ hkj ↦ indicator_of_notMem (fun hk ↦ hkj (huniq k hk)) _
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ j))

/-- Real Gaussian probability `γ₂.real (planarClosedCone j) = 1 / 3` of each equal-angle cone. -/
theorem measureReal_planarClosedCone (j : Fin 3) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real (planarClosedCone j) = 1 / 3 := by
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hrot_eq : ∀ k : Fin 3, γ₂.real (planarClosedCone k) = γ₂.real (planarClosedCone 0) :=
    fun k ↦ by
      have hmp := measurePreserving_linearIsometryEquiv_stdMultivariateGaussian
        (planarRotation (2 * Real.pi * (k : ℝ) / 3))
      rw [measureReal_def, measureReal_def, ← preimage_planarRotation_planarClosedCone k,
        hmp.measure_preimage (measurableSet_planarClosedCone k).nullMeasurableSet]
  have hae : (fun g ↦ ∑ k : Fin 3,
      (planarClosedCone k).indicator (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) g) =ᵐ[γ₂]
      (fun _ ↦ (1 : ℝ)) :=
    ae_existsUnique_mem_planarClosedCone.mono fun g ⟨k₀, hk₀, huniq⟩ ↦
      sum_indicator_of_existsUnique hk₀ huniq
  have hint := integral_congr_ae hae
  rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator
    (measurableSet_planarClosedCone k), integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
  simp_rw [integral_indicator (measurableSet_planarClosedCone _), setIntegral_const, smul_eq_mul,
    mul_one, hrot_eq] at hint
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint
  push_cast at hint; rw [hrot_eq j]; linarith

/-- Each closed cone `planarClosedCone j` has standard planar Gaussian measure `1 / 3`. -/
theorem measure_planarClosedCone (j : Fin 3) :
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) (planarClosedCone j) = 1 / 3 := by
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h := congrArg ENNReal.ofReal (measureReal_planarClosedCone j)
  rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top γ₂ _),
    ENNReal.ofReal_div_of_pos three_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h

/-- Disjoint Borel three-cone partition
`planarCone j = planarClosedCone j \ ⋃ k < j, planarClosedCone k` of `EuclideanSpace ℝ (Fin 2)`. -/
def planarCone (j : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarClosedCone j \ ⋃ k < j, planarClosedCone k

theorem planarCone_def (j : Fin 3) :
    planarCone j = planarClosedCone j \ ⋃ k < j, planarClosedCone k := by rfl

@[simp, grind =]
theorem mem_planarCone_iff {j : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarCone j ↔ x ∈ planarClosedCone j ∧ ∀ k < j, x ∉ planarClosedCone k := by
  simp [planarCone_def]

/-- Each `planarCone j` is Borel measurable. -/
theorem measurableSet_planarCone (j : Fin 3) : MeasurableSet (planarCone j) :=
  (measurableSet_planarClosedCone j).diff <|
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_planarClosedCone k

/-- The cones `planarCone 0`, `planarCone 1`, `planarCone 2` are pairwise disjoint. -/
theorem pairwise_disjoint_planarCone : Pairwise (Disjoint on planarCone) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (mem_planarCone_iff.mp hxj).2 i hlt (mem_planarCone_iff.mp hxi).1
  · exact hij rfl
  · exact (mem_planarCone_iff.mp hxi).2 j hgt (mem_planarCone_iff.mp hxj).1

/-- The disjoint cones `planarCone j` (`j : Fin 3`) cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_planarCone : (⋃ j : Fin 3, planarCone j) = Set.univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_planarClosedCone ▸ mem_univ x)
  let S : Finset (Fin 3) := Finset.univ.filter fun j ↦ x ∈ planarClosedCone j
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  refine ⟨S.min' hS, mem_planarCone_iff.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, ?_⟩⟩
  intro m hm hxm
  exact not_le_of_gt hm (Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hxm⟩))

/-- Every vector `x : EuclideanSpace ℝ (Fin 2)` belongs to a unique `planarCone j`. -/
theorem existsUnique_mem_planarCone (x : EuclideanSpace ℝ (Fin 2)) :
    ∃! j : Fin 3, x ∈ planarCone j := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (iUnion_planarCone ▸ mem_univ x)
  exact ⟨j, hj, fun k hk ↦ by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_planarCone hne) hk hj⟩

/-- Each disjoint cone `planarCone j` agrees `γ₂`-almost everywhere with `planarClosedCone j`. -/
theorem planarCone_ae_eq_planarClosedCone (j : Fin 3) :
    (planarCone j : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)] planarClosedCone j := by
  change ∀ᵐ x ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ),
    x ∈ planarCone j ↔ x ∈ planarClosedCone j
  rw [ae_iff]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | ¬ (x ∈ planarCone j ↔ x ∈ planarClosedCone j)} ⊆
      ⋃ k : Fin 3, ⋃ (_ : k ≠ j), planarClosedCone j ∩ planarClosedCone k := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have hxj : x ∈ planarClosedCone j := by
      by_contra hnot
      exact hx ⟨fun hp ↦ False.elim (hnot (mem_planarCone_iff.mp hp).1),
        fun hc ↦ False.elim (hnot hc)⟩
    have hxp : x ∉ planarCone j := fun hp ↦ hx ⟨fun _ ↦ hxj, fun _ ↦ hp⟩
    rw [mem_planarCone_iff, not_and_or] at hxp
    rcases hxp with habs | hlt
    · exact False.elim (habs hxj)
    · push Not at hlt
      obtain ⟨k, hkj, hxk⟩ := hlt
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj.ne, hxj, hxk⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦
    measure_iUnion_null fun hkj ↦ measure_planarClosedCone_inter_eq_zero (Ne.symm hkj))

/-- Each disjoint cone `planarCone j` has standard planar Gaussian measure `1 / 3`. -/
theorem measure_planarCone (j : Fin 3) :
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) (planarCone j) = 1 / 3 :=
  (measure_congr (planarCone_ae_eq_planarClosedCone j)).trans (measure_planarClosedCone j)

/-- Real Gaussian probability `γ₂.real (planarCone j) = 1 / 3` of each disjoint cone. -/
theorem measureReal_planarCone (j : Fin 3) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real (planarCone j) = 1 / 3 := by
  rw [measureReal_def, measure_congr (planarCone_ae_eq_planarClosedCone j), ← measureReal_def,
    measureReal_planarClosedCone]

/-- Three-cone discrete random vector
`Y(g) = ∑_{j : Fin 3} (planarCone j).indicator (fun _ ↦ τ • v_j) g` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarConeCouplingRV (g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j : Fin 3, (planarCone j).indicator (fun _ ↦ planarSimplexScale • planarTriangleUnitVertex j) g

theorem planarConeCouplingRV_def :
    planarConeCouplingRV = fun g ↦ ∑ j : Fin 3, (planarCone j).indicator
      (fun _ ↦ planarSimplexScale • planarTriangleUnitVertex j) g := by rfl

@[simp, grind =]
theorem planarConeCouplingRV_apply (g : EuclideanSpace ℝ (Fin 2)) :
    planarConeCouplingRV g = ∑ j : Fin 3, (planarCone j).indicator
      (fun _ ↦ planarSimplexScale • planarTriangleUnitVertex j) g := by rfl

/-- On `planarCone j`, `planarConeCouplingRV` evaluates to `τ • v_j`. -/
theorem planarConeCouplingRV_of_mem_planarCone {j : Fin 3} {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ planarCone j) :
    planarConeCouplingRV g = planarSimplexScale • planarTriangleUnitVertex j := by
  obtain ⟨j₀, _, huniq⟩ := existsUnique_mem_planarCone g
  exact planarConeCouplingRV_apply g ▸
    sum_indicator_of_existsUnique hg fun k hk ↦ (huniq k hk).trans (huniq j hg).symm

/-- `planarConeCouplingRV` is Borel measurable. -/
theorem measurable_planarConeCouplingRV : Measurable planarConeCouplingRV := by
  rw [planarConeCouplingRV_def]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (measurableSet_planarCone j)

/-- `planarConeCouplingRV` is Bochner integrable under any finite measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_planarConeCouplingRV (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ] : Integrable planarConeCouplingRV μ := by
  rw [planarConeCouplingRV_def]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (measurableSet_planarCone j)

/-- Under `γ₂ = multivariateGaussian 0 1`, `planarConeCouplingRV` agrees almost everywhere with the
closed-cone indicator sum `∑ j, (planarClosedCone j).indicator (fun _ ↦ τ • v_j)`. -/
theorem planarConeCouplingRV_ae_eq_sum_planarClosedCone :
    planarConeCouplingRV =ᵐ[multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)]
      fun g ↦ ∑ j : Fin 3, (planarClosedCone j).indicator
        (fun _ ↦ planarSimplexScale • planarTriangleUnitVertex j) g := by
  filter_upwards [ae_all_iff.mpr fun j : Fin 3 ↦
    indicator_ae_eq_of_ae_eq_set
      (f := fun _ ↦ planarSimplexScale • planarTriangleUnitVertex j)
      (planarCone_ae_eq_planarClosedCone j)] with g hg
  simp [planarConeCouplingRV_apply, hg]

private lemma preimage_planarConeCouplingRV_eq_biUnion (s : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred (· ∈ s)] :
    planarConeCouplingRV ⁻¹' s =
      ⋃ j ∈ Finset.univ.filter
        (fun j : Fin 3 ↦ planarSimplexScale • planarTriangleUnitVertex j ∈ s), planarCone j := by
  ext g
  obtain ⟨j, hj, huniq⟩ := existsUnique_mem_planarCone g
  simp only [mem_preimage, planarConeCouplingRV_of_mem_planarCone hj, mem_iUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  exact ⟨fun hs ↦ ⟨j, hs, hj⟩, fun ⟨k, hks, hk⟩ ↦ huniq k hk ▸ hks⟩

/-- Pushforward law identity `(multivariateGaussian 0 1).map planarConeCouplingRV =
simplexUniformLaw planarSimplexFrame`. -/
theorem map_planarConeCouplingRV :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map planarConeCouplingRV =
      simplexUniformLaw planarSimplexFrame := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_planarConeCouplingRV hs, simplexUniformLaw_apply _ hs]
  simp_rw [inv_simplexSigma_two_smul_planarSimplexFrame]
  rw [preimage_planarConeCouplingRV_eq_biUnion s,
    measure_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_planarCone hij)
      (fun j _ ↦ measurableSet_planarCone j)]
  simp_rw [measure_planarCone]
  have h13 : ENNReal.ofReal (((2 : ℕ) : ℝ) + 1)⁻¹ = (1 / 3 : ℝ≥0∞) := by
    rw [show (((2 : ℕ) : ℝ) + 1)⁻¹ = (1 / 3 : ℝ) by norm_num,
      ENNReal.ofReal_div_of_pos three_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h13, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin 3 ↦ planarSimplexScale • planarTriangleUnitVertex j ∈ s)]
  have hnot : (∑ j ∈ Finset.univ.filter
      (fun j : Fin 3 ↦ planarSimplexScale • planarTriangleUnitVertex j ∉ s),
      (1 / 3 : ℝ≥0∞) * s.indicator 1 (planarSimplexScale • planarTriangleUnitVertex j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [indicator_of_notMem (Finset.mem_filter.mp hj).2, mul_zero]
  rw [hnot, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [indicator_of_mem (Finset.mem_filter.mp hj).2, Pi.one_apply, mul_one]

/-- Under `γ₂ = multivariateGaussian 0 1`, `planarConeCouplingRV` has law
`simplexUniformLaw planarSimplexFrame`. -/
theorem hasLaw_planarConeCouplingRV :
    HasLaw planarConeCouplingRV (simplexUniformLaw planarSimplexFrame)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨measurable_planarConeCouplingRV.aemeasurable, map_planarConeCouplingRV⟩

/-- Scaled planar standard Gaussian random vector
`Z(g) = ((8 / 9) * √(π * log 2)) • g` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarScaledGaussianRV (g : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • g

theorem planarScaledGaussianRV_def :
    planarScaledGaussianRV = fun g ↦ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • g := by rfl

@[simp, grind =]
theorem planarScaledGaussianRV_apply (g : EuclideanSpace ℝ (Fin 2)) :
    planarScaledGaussianRV g = ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • g := by rfl

/-- `planarScaledGaussianRV` is Borel measurable. -/
theorem measurable_planarScaledGaussianRV : Measurable planarScaledGaussianRV :=
  (continuous_const_smul _).measurable

/-- `planarScaledGaussianRV` is Bochner integrable under `multivariateGaussian 0 1`. -/
theorem integrable_planarScaledGaussianRV :
    Integrable planarScaledGaussianRV
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  (((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).integrable_comp IsGaussian.integrable_id

private lemma setIntegral_planarClosedCone_rot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : Fin 3) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ g in planarClosedCone j, f g
      ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ∫ g in planarClosedCone 0, f (planarRotation (2 * Real.pi * (j : ℝ) / 3) g)
        ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let R := planarRotation (2 * Real.pi * (j : ℝ) / 3)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    R.toHomeomorph.toMeasurableEquiv
  have hmp := measurePreserving_linearIsometryEquiv_stdMultivariateGaussian R
  simpa only [← preimage_planarRotation_planarClosedCone j] using
    (hmp.setIntegral_preimage_emb e.measurableEmbedding f (planarClosedCone j)).symm

private lemma setIntegral_coord_one_planarClosedCone_zero :
    ∫ g in planarClosedCone 0, g 1 ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    planarReflectY.toHomeomorph.toMeasurableEquiv
  have hmp := measurePreserving_linearIsometryEquiv_stdMultivariateGaussian planarReflectY
  have he_coord : ∀ g : EuclideanSpace ℝ (Fin 2), (planarReflectY g) 1 = -(g 1) := fun g ↦ by
    change (planarReflectYLin g) 1 = -(g 1); simp [planarReflectYLin]
  have hsym := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun g ↦ g 1) (planarClosedCone 0)
  rw [preimage_planarReflectY_planarClosedCone_zero] at hsym
  simp_rw [he_coord] at hsym; rw [integral_neg] at hsym; linarith

private lemma setIntegral_coord_zero_planarClosedCone_zero :
    ∫ g in planarClosedCone 0, g 0 ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      √3 / (2 * √2 * √Real.pi) := by
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsq2_pos : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hv0_inner : ∀ g : EuclideanSpace ℝ (Fin 2),
      inner ℝ (planarTriangleUnitVertex 0) g = g 0 := fun g ↦ by
    rw [planarTriangleUnitVertex_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hrot_int : ∀ j : Fin 3,
      ∫ g in planarClosedCone j, inner ℝ (planarTriangleUnitVertex j) g ∂γ₂ =
        ∫ g in planarClosedCone 0, inner ℝ (planarTriangleUnitVertex 0) g ∂γ₂ := fun j ↦ by
    rw [setIntegral_planarClosedCone_rot j]
    refine setIntegral_congr_fun (measurableSet_planarClosedCone 0) fun g _ ↦ ?_
    rw [← add_zero j, ← planarRotation_planarTriangleUnitVertex j 0, add_zero,
      LinearIsometryEquiv.inner_map_map]
  have hmax_on_cone : ∀ {j : Fin 3} {g : EuclideanSpace ℝ (Fin 2)}, g ∈ planarClosedCone j →
      inner ℝ (planarTriangleUnitVertex j) g = (√2)⁻¹ * simplexMaxFun planarSimplexFrame g := by
    intro j g hg
    have hsup : simplexMaxFun planarSimplexFrame g =
        √2 * inner ℝ (planarTriangleUnitVertex j) g := by
      rw [simplexMaxFun_apply]
      refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_) ?_
      · rw [planarSimplexFrame_apply, real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (hg k) hsq2_pos.le
      · simpa only [planarSimplexFrame_apply, real_inner_smul_left] using
          Finset.le_sup' (fun k ↦ inner ℝ (planarSimplexFrame k) g) (Finset.mem_univ j)
    rw [hsup, inv_mul_cancel_left₀ hsq2_pos.ne']
  have hae : (fun g ↦ ∑ j : Fin 3,
      (planarClosedCone j).indicator (fun x ↦ inner ℝ (planarTriangleUnitVertex j) x) g) =ᵐ[γ₂]
      (fun g ↦ (√2)⁻¹ * simplexMaxFun planarSimplexFrame g) :=
    ae_existsUnique_mem_planarClosedCone.mono fun g ⟨j₀, hj₀, huniq⟩ ↦
      (sum_indicator_of_existsUnique hj₀ huniq).trans (hmax_on_cone hj₀)
  have hint_ind : ∀ j : Fin 3, Integrable
      ((planarClosedCone j).indicator (fun x ↦ inner ℝ (planarTriangleUnitVertex j) x)) γ₂ :=
    fun j ↦ ((innerSL ℝ (planarTriangleUnitVertex j)).integrable_comp
      IsGaussian.integrable_id).indicator (measurableSet_planarClosedCone j)
  have hsum_eq := integral_congr_ae hae
  rw [integral_finsetSum _ fun j _ ↦ hint_ind j, integral_const_mul,
    integral_simplexMaxFun_stdMultivariateGaussian isRegularSimplexFrame_planarSimplexFrame,
    gaussianMaxMean_three] at hsum_eq
  simp_rw [integral_indicator (measurableSet_planarClosedCone _), hrot_int, hv0_inner] at hsum_eq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hsum_eq
  have hrhs : (√2)⁻¹ * (√3 * (3 / (2 * √Real.pi))) = 3 * (√3 / (2 * √2 * √Real.pi)) := by
    field_simp [hsq2_pos.ne', hpi_pos.ne']
  linarith

private lemma eight_div_nine_mul_cone_integral_eq :
    ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) * (√3 / (2 * √2 * √Real.pi)) =
      (1 / 3 : ℝ) * planarSimplexScale := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlhs_nn : 0 ≤ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) * (√3 / (2 * √2 * √Real.pi)) := by
    positivity
  have hrhs_nn : 0 ≤ (1 / 3 : ℝ) * planarSimplexScale :=
    mul_nonneg (by positivity) planarSimplexScale_pos.le
  have hsq_eq : (((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) * (√3 / (2 * √2 * √Real.pi))) ^ 2 =
      ((1 / 3 : ℝ) * planarSimplexScale) ^ 2 := by
    simp only [planarSimplexScale_def, mul_pow, div_pow,
      Real.sq_sqrt (mul_nonneg hpi_pos.le hlog_pos.le), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt zero_le_two, Real.sq_sqrt hpi_pos.le,
      Real.sq_sqrt (show 0 ≤ 8 * Real.log 2 / 3 by positivity)]
    field_simp [hpi_pos.ne']; ring
  nlinarith [sq_eq_sq₀ hlhs_nn hrhs_nn |>.mp hsq_eq]

/-- Set-integral barycenter identity on `planarClosedCone j`:
`∫ g in planarClosedCone j, planarScaledGaussianRV g ∂γ₂ = (1 / 3) • (τ • v_j)`. -/
theorem setIntegral_planarScaledGaussianRV_planarClosedCone (j : Fin 3) :
    ∫ g in planarClosedCone j, planarScaledGaussianRV g
      ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 3 : ℝ) • (planarSimplexScale • planarTriangleUnitVertex j) := by
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hj0 : ∫ g in planarClosedCone 0, planarScaledGaussianRV g ∂γ₂ =
      (1 / 3 : ℝ) • (planarSimplexScale • planarTriangleUnitVertex 0) := by
    ext k
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (integrable_planarScaledGaussianRV.integrableOn (s := planarClosedCone 0))
    change (EuclideanSpace.proj (𝕜 := ℝ) k)
      (∫ g in planarClosedCone 0, planarScaledGaussianRV g ∂γ₂) = _
    rw [← hproj]
    simp only [EuclideanSpace.coe_proj, planarScaledGaussianRV_apply, PiLp.smul_apply, smul_eq_mul,
      integral_const_mul]
    fin_cases k
    · simp only [Fin.zero_eta, setIntegral_coord_zero_planarClosedCone_zero,
        planarTriangleUnitVertex_zero, PiLp.toLp_apply, Matrix.cons_val_zero, mul_one]
      exact eight_div_nine_mul_cone_integral_eq
    · simp only [Fin.mk_one, setIntegral_coord_one_planarClosedCone_zero,
        planarTriangleUnitVertex_zero, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_zero]
  let R := planarRotation (2 * Real.pi * (j : ℝ) / 3)
  have hcomm : (fun g ↦ planarScaledGaussianRV (R g)) =
      fun g ↦ R.toContinuousLinearMap (planarScaledGaussianRV g) :=
    funext fun g ↦ (R.map_smul ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) g).symm
  rw [setIntegral_planarClosedCone_rot j, hcomm, R.toContinuousLinearMap.integral_comp_comm
    (integrable_planarScaledGaussianRV.integrableOn (s := planarClosedCone 0)), hj0]
  change R ((1 / 3 : ℝ) • (planarSimplexScale • planarTriangleUnitVertex 0)) = _
  rw [R.map_smul, R.map_smul, planarRotation_planarTriangleUnitVertex j 0, add_zero]

/-- Set-integral barycenter identity on the disjoint cone `planarCone j`:
`∫ g in planarCone j, planarScaledGaussianRV g ∂γ₂ = (1 / 3) • (τ • v_j)`. -/
theorem setIntegral_planarScaledGaussianRV_planarCone (j : Fin 3) :
    ∫ g in planarCone j, planarScaledGaussianRV g
      ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 3 : ℝ) • (planarSimplexScale • planarTriangleUnitVertex j) :=
  (setIntegral_congr_set (planarCone_ae_eq_planarClosedCone j)).trans
    (setIntegral_planarScaledGaussianRV_planarClosedCone j)

/-- Conditional expectation value on `planarClosedCone j`:
`(γ₂.real (planarClosedCone j))⁻¹ • ∫_{C_j} Z dγ₂ = τ • v_j`. -/
theorem condMean_planarScaledGaussianRV_planarClosedCone (j : Fin 3) :
    ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real (planarClosedCone j))⁻¹ •
      ∫ g in planarClosedCone j, planarScaledGaussianRV g
        ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      planarSimplexScale • planarTriangleUnitVertex j := by
  rw [measureReal_planarClosedCone, setIntegral_planarScaledGaussianRV_planarClosedCone, smul_smul]
  norm_num

/-- `(planarConeCouplingRV, planarScaledGaussianRV)` is a random-variable one-step martingale
coupling under `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMartingaleCoupling_planarConeCouplingRV :
    IsMartingaleCoupling planarConeCouplingRV planarScaledGaussianRV
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  classical
  let γ₂ := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
    ⟨inferInstance, measurable_planarConeCouplingRV, integrable_planarConeCouplingRV γ₂,
      integrable_planarScaledGaussianRV, fun s _ ↦ ?_⟩
  rw [preimage_planarConeCouplingRV_eq_biUnion s,
    integral_biUnion_finset _ (fun j _ ↦ measurableSet_planarCone j)
      (fun i _ j _ hij ↦ pairwise_disjoint_planarCone hij)
      (fun j _ ↦ (integrable_planarConeCouplingRV γ₂).integrableOn),
    integral_biUnion_finset _ (fun j _ ↦ measurableSet_planarCone j)
      (fun i _ j _ hij ↦ pairwise_disjoint_planarCone hij)
      (fun j _ ↦ integrable_planarScaledGaussianRV.integrableOn)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_planarCone j) fun g hg ↦
      planarConeCouplingRV_of_mem_planarCone hg,
    setIntegral_const, measureReal_planarCone, setIntegral_planarScaledGaussianRV_planarCone]

/-- Almost-everywhere martingale identity `γ₂[Z | σ(Y)] =ᵐ[γ₂] Y` for
`Y = planarConeCouplingRV` and `Z = planarScaledGaussianRV`. -/
theorem condExp_planarScaledGaussianRV_ae_eq :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))[planarScaledGaussianRV |
      MeasurableSpace.comap planarConeCouplingRV inferInstance] =ᵐ[
        multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)] planarConeCouplingRV :=
  isMartingaleCoupling_planarConeCouplingRV.condExp_ae_eq

end PlanarConeMartingaleCoupling

/-! ### 3. Planar regular-simplex convex comparison and sharpness -/

section PlanarSharpness

private lemma isConvexOrderLe_map_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (h : IsConvexOrderLe μ ν) :
    IsConvexOrderLe (μ.map U) (ν.map U) := by
  have hUm : Measurable U := U.continuous.measurable
  rw [← isRVConvexOrderLe_iff_isConvexOrderLe_map hUm.aemeasurable hUm.aemeasurable,
    isRVConvexOrderLe_iff]
  exact ⟨U.toContinuousLinearMap.integrable_comp h.integrable_left,
    U.toContinuousLinearMap.integrable_comp h.integrable_right,
    fun f hf hfμ hfν ↦ h.integral_le (hf.comp_linearMap U.toLinearMap) hfμ hfν⟩

/-- Convex-order domination of `simplexUniformLaw planarSimplexFrame` by the scaled planar standard
Gaussian law at `c = (8 / 9) * √(π * log 2)`. -/
theorem isConvexOrderLe_planarSimplexFrame :
    IsConvexOrderLe (simplexUniformLaw planarSimplexFrame)
      ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (fun x ↦ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • x)) := by
  simpa only [map_planarConeCouplingRV, planarScaledGaussianRV_def] using
    isMartingaleCoupling_planarConeCouplingRV.isConvexOrderLe

/-- For every regular simplex frame `u : Fin 3 → EuclideanSpace ℝ (Fin 2)` in dimension `2`,
`simplexUniformLaw u` is dominated in convex order by the scaled standard Gaussian law
`(multivariateGaussian 0 1).map (fun x ↦ ((8 / 9) * √(π * log 2)) • x)`. -/
theorem isConvexOrderLe_simplexUniformLaw_two
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsRegularSimplexFrame u) :
    IsConvexOrderLe (simplexUniformLaw u)
      ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (fun x ↦ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • x)) := by
  obtain ⟨U, hU⟩ := isRegularSimplexFrame_planarSimplexFrame.exists_linearIsometryEquiv_eq hu
  have hcx := isConvexOrderLe_map_linearIsometryEquiv U isConvexOrderLe_planarSimplexFrame
  have hlhs : (simplexUniformLaw planarSimplexFrame).map U = simplexUniformLaw u := by
    rw [simplexUniformLaw_map_linearIsometryEquiv]
    congr 1; funext i; exact hU i
  let c : ℝ := (8 / 9 : ℝ) * √(Real.pi * Real.log 2)
  have hUm : Measurable U := U.continuous.measurable
  have hcm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    (continuous_const_smul c).measurable
  have hU_gauss : (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map U =
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [stdGaussian_map U]
  have hrhs : ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x)).map U =
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x) := by
    calc ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x)).map U
        = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (U ∘ fun x ↦ c • x) :=
          Measure.map_map hUm hcm
      _ = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map ((fun x ↦ c • x) ∘ U) :=
          congrArg (fun f ↦ Measure.map f _) (funext fun x ↦ U.map_smul c x)
      _ = ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map U).map (fun x ↦ c • x) :=
          (Measure.map_map hcm hUm).symm
      _ = (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x) := by
          rw [hU_gauss]
  rwa [hlhs, hrhs] at hcx

/-- Random-variable formulation of planar regular-simplex convex domination: if `u` is a regular
simplex frame in `EuclideanSpace ℝ (Fin 2)`, `X` has law `simplexUniformLaw u` under `P`, and `G`
has standard planar Gaussian law `multivariateGaussian 0 1` under `Q`, then `X` is dominated in
convex order by `fun ω' ↦ ((8 / 9) * √(π * log 2)) • G ω'`. -/
theorem isRVConvexOrderLe_simplexUniformLaw_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsRegularSimplexFrame u)
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {G : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hX : HasLaw X (simplexUniformLaw u) P)
    (hG : HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • G ω') Q := by
  let c : ℝ := (8 / 9 : ℝ) * √(Real.pi * Real.log 2)
  have hcm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    (continuous_const_smul c).measurable
  have hcG_meas : AEMeasurable (fun ω' ↦ c • G ω') Q := hcm.comp_aemeasurable hG.aemeasurable
  have hcG_map : Q.map (fun ω' ↦ c • G ω') =
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x) := by
    rw [← hG.map_eq, AEMeasurable.map_map_of_aemeasurable hcm.aemeasurable hG.aemeasurable]; rfl
  rw [isRVConvexOrderLe_iff_isConvexOrderLe_map hX.aemeasurable hcG_meas, hX.map_eq, hcG_map]
  exact isConvexOrderLe_simplexUniformLaw_two hu

/-- Expectation saturation of the convex support maximum `simplexMaxFun u` at the sharp planar
comparison constant `(8 / 9) * √(π * log 2)` for any planar regular simplex frame `u`. -/
theorem integral_simplexMaxFun_eq_planar_comparison
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsRegularSimplexFrame u) :
    ∫ x, simplexMaxFun u x ∂simplexUniformLaw u =
      ∫ y, simplexMaxFun u y ∂((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (fun x ↦ ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) • x)) := by
  have hc_pos : 0 < (8 / 9 : ℝ) * √(Real.pi * Real.log 2) :=
    simplexLowerBound_two ▸ simplexLowerBound_pos le_rfl
  have hσ_pos : 0 < simplexSigma 2 := simplexSigma_pos le_rfl
  have hd1_pos : 0 < √(((2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : 0 < gaussianMaxMean 3 := gaussianMaxMean_pos (by omega)
  rw [integral_simplexMaxFun_simplexUniformLaw le_rfl hu,
    integral_simplexMaxFun_map_smul_multivariateGaussian hu hc_pos.le,
    ← simplexLowerBound_two, simplexLowerBound_def]
  field_simp [hσ_pos.ne', hd1_pos.ne', hm_pos.ne']

/-- Sharpness of `(8 / 9) * √(π * log 2)` for the planar regular-simplex construction: for any
regular simplex frame `u : Fin 3 → EuclideanSpace ℝ (Fin 2)`, `(8 / 9) * √(π * log 2)` is the least
positive constant `c` such that `simplexUniformLaw u` is dominated in convex order by
`(multivariateGaussian 0 1).map (c • ·)`. -/
theorem isLeast_planar_simplex_comparison
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsRegularSimplexFrame u) :
    IsLeast {c : ℝ | 0 < c ∧ IsConvexOrderLe (simplexUniformLaw u)
      ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x))}
      ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)) := by
  have hc0_pos : 0 < (8 / 9 : ℝ) * √(Real.pi * Real.log 2) :=
    simplexLowerBound_two ▸ simplexLowerBound_pos le_rfl
  refine ⟨⟨hc0_pos, isConvexOrderLe_simplexUniformLaw_two hu⟩, fun c ⟨hc_pos, hcx⟩ ↦ ?_⟩
  have hle := hcx.integral_le (convexOn_simplexMaxFun u) (integrable_simplexUniformLaw u _)
    (integrable_simplexMaxFun_map_smul_multivariateGaussian u c)
  rw [integral_simplexMaxFun_eq_planar_comparison hu,
    integral_simplexMaxFun_map_smul_multivariateGaussian hu hc0_pos.le,
    integral_simplexMaxFun_map_smul_multivariateGaussian hu hc_pos.le,
    mul_assoc ((8 / 9 : ℝ) * √(Real.pi * Real.log 2)), mul_assoc c] at hle
  exact le_of_mul_le_mul_right hle
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianMaxMean_pos (by omega)))

/-- Infimum formulation of planar regular-simplex sharpness: for any regular simplex frame `u` in
`EuclideanSpace ℝ (Fin 2)`, the infimum of positive Gaussian comparison constants dominating
`simplexUniformLaw u` in convex order equals `(8 / 9) * √(π * log 2)`. -/
theorem sInf_planar_simplex_comparison
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsRegularSimplexFrame u) :
    sInf {c : ℝ | 0 < c ∧ IsConvexOrderLe (simplexUniformLaw u)
      ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ c • x))} =
      (8 / 9 : ℝ) * √(Real.pi * Real.log 2) :=
  (isLeast_planar_simplex_comparison hu).csInf_eq

end PlanarSharpness

end Papers.arxiv_2604_26819
