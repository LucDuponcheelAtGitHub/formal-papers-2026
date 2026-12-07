module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2610_24373.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Smoothed Gradient Identity and Sphere / Gaussian Moment Identities

Formalization of the unit-ball smoothing expectation identity (`\eqref{eq:smoothed-grad}`), odd
and even uniform-sphere moments (`\eqref{eq:moment2}`, `\eqref{eq:moment4}`), and the Gaussian norm
and inner-product moment identities (`\eqref{eq:gauss-norm-moments}`,
`\eqref{eq:gauss-inner-moments}`) used throughout `arXiv:2610.24373v1`.

## Main declarations

* `Papers.arxiv_2610_24373.hasGradientAt_ballSmoothedFun_centralDiff`
* `Papers.arxiv_2610_24373.gradient_ballSmoothedFun_centralDiff`
* `Papers.arxiv_2610_24373.gradient_ballSmoothedFun_forwardDiff`
* `Papers.arxiv_2610_24373.integral_odd_uniformSphereMeasure`
* `Papers.arxiv_2610_24373.integral_prod_odd_uniformSphereMeasure`
* `Papers.arxiv_2610_24373.integral_mul_uniformSphereMeasure_eq`
* `Papers.arxiv_2610_24373.integral_inner_sq_uniformSphereMeasure`
* `Papers.arxiv_2610_24373.integral_four_uniformSphereMeasure_eq`
* `Papers.arxiv_2610_24373.integrable_norm_pow_stdGaussian`
* `Papers.arxiv_2610_24373.integral_norm_pow_four_stdGaussian`
* `Papers.arxiv_2610_24373.integral_norm_pow_eight_stdGaussian`
* `Papers.arxiv_2610_24373.integral_inner_sq_stdGaussian`
* `Papers.arxiv_2610_24373.integral_inner_sq_mul_norm_sq_stdGaussian`

## Source correspondence

* `v2_MP_sphere.tex`:
  `\eqref{eq:smoothed-grad}`, `\eqref{eq:moment2}`, `\eqref{eq:moment4}`,
  `\eqref{eq:gauss-norm-moments}`, `\eqref{eq:gauss-inner-moments}`.
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Unit-Ball Smoothing and Expectation Identity (`\eqref{eq:smoothed-grad}`) -/

section SmoothedGrad

variable {d : ℕ}

/-- Pointwise conversion between central differences along `u ∈ \mathbb{S}^{d-1}` and
`NonsmoothOptimization.twoPointEstimator`. -/
theorem smul_centralDiff_eq_twoPointEstimator (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) • (centralDiff f μ x u • u) =
      NonsmoothOptimization.twoPointEstimator f μ x u := by
  rw [centralDiff_def, NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin,
    smul_smul, smul_smul]
  congr 1
  ring

/-- Central-difference expectation over `\mathrm{Unif}(\mathbb{S}^{d-1})` is a gradient of
`f_\mu(x) = \mathbb{E}_{u \sim \mathrm{Unif}(\mathbb{B}^d)}[f(x + \mu u)]`. -/
theorem hasGradientAt_ballSmoothedFun_centralDiff
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (NonsmoothOptimization.ballSmoothedFun μ f)
      ((d : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) •
          (v : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) x := by
  have hgrad := NonsmoothOptimization.hasGradientAt_ballSmoothedFun_of_continuous hf hμ x
  have heq :
      ((d : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) •
          (v : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          NonsmoothOptimization.twoPointEstimator f μ x (v : EuclideanSpace ℝ (Fin d))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    exact smul_centralDiff_eq_twoPointEstimator f μ x (v : EuclideanSpace ℝ (Fin d))
  rwa [heq]

/-- Gradient identity for `ballSmoothedFun` via central differences over
`\mathrm{Unif}(\mathbb{S}^{d-1})`. -/
theorem gradient_ballSmoothedFun_centralDiff
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (NonsmoothOptimization.ballSmoothedFun μ f) x =
      (d : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) •
          (v : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  (hasGradientAt_ballSmoothedFun_centralDiff hf hμ x).gradient

/-- Gradient identity for `ballSmoothedFun` via forward differences over
`\mathrm{Unif}(\mathbb{S}^{d-1})`. -/
theorem gradient_ballSmoothedFun_forwardDiff
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (NonsmoothOptimization.ballSmoothedFun μ f) x =
      (d : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        forwardDiff f μ x (v : EuclideanSpace ℝ (Fin d)) •
          (v : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf hμ x,
    finrank_euclideanSpace_fin, div_eq_mul_inv, mul_smul]
  have hint_pos :
      Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          f (x + μ • (v : EuclideanSpace ℝ (Fin d))) •
            (v : EuclideanSpace ℝ (Fin d)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        f (x + μ • (v : EuclideanSpace ℝ (Fin d)))) := by
      fun_prop
    exact hcont.smul continuous_subtype_val
  have hint_const :
      Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          f x • (v : EuclideanSpace ℝ (Fin d)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (continuous_const : Continuous
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ f x)).smul continuous_subtype_val
  have hzero :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f x • (v : EuclideanSpace ℝ (Fin d))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [integral_smul, integral_coe_uniformSphereMeasure, smul_zero]
  have hsub :
      (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (x + μ • (v : EuclideanSpace ℝ (Fin d))) •
            (v : EuclideanSpace ℝ (Fin d))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (f (x + μ • (v : EuclideanSpace ℝ (Fin d))) - f x) •
            (v : EuclideanSpace ℝ (Fin d))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    simp_rw [sub_smul]
    rw [integral_sub hint_pos hint_const, hzero, sub_zero]
  rw [hsub, ← integral_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [forwardDiff_def, div_eq_inv_mul, smul_smul]

end SmoothedGrad

/-! ### 2. Odd, Second, and Fourth Moments of `\mathrm{Unif}(\mathbb{S}^{d-1})` -/

section SphereMoments

/-- Any odd (`g (-v) = -g v`) continuous function on `\mathbb{S}^{d-1}` has zero integral under
the uniform sphere measure. -/
theorem integral_odd_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Continuous g) (hodd : ∀ v : E, g (-v) = -g v) :
    ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂uniformSphereMeasure E = 0 := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hneg_meas : Measurable negS := f.continuous.measurable.subtype_map _
  have hmap := f.map_uniformSphereMeasure
  have hg_int : Integrable (fun v : Metric.sphere (0 : E) 1 ↦ g (v : E))
      (uniformSphereMeasure E) :=
    (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint :
      ∫ v : Metric.sphere (0 : E) 1, g ((negS v : Metric.sphere (0 : E) 1) : E)
          ∂uniformSphereMeasure E =
        ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂uniformSphereMeasure E := by
    have h := integral_map hneg_meas.aemeasurable
      (by rw [hmap]; exact hg_int.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm
  have hneg_eq :
      (fun v : Metric.sphere (0 : E) 1 ↦ g ((negS v : Metric.sphere (0 : E) 1) : E)) =
        fun v : Metric.sphere (0 : E) 1 ↦ -g (v : E) := by
    ext v
    exact hodd (v : E)
  rw [hneg_eq, integral_neg] at hint
  linarith

/-- Every odd monomial `\prod_{j=0}^{2k} v_{\iota_j}` has zero expectation on
`\mathbb{S}^{d-1}`. -/
theorem integral_prod_odd_uniformSphereMeasure {d k : ℕ} (idx : Fin (2 * k + 1) → Fin d) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∏ j : Fin (2 * k + 1), (v : EuclideanSpace ℝ (Fin d)) (idx j)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∏ j : Fin (2 * k + 1), v (idx j)
  refine integral_odd_uniformSphereMeasure (g := g) (by fun_prop) fun v ↦ ?_
  simp only [g, PiLp.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [pow_add, pow_mul]
  norm_num

/-- Second moment of `\mathrm{Unif}(\mathbb{S}^{d-1})` in standard coordinates:
`\int u_a u_b \, d\sigma(u) = \delta_{ab} / d`. -/
theorem integral_mul_uniformSphereMeasure_eq {d : ℕ} (a b : Fin d) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (v : EuclideanSpace ℝ (Fin d)) a * (v : EuclideanSpace ℝ (Fin d)) b
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (if a = b then (1 : ℝ) else 0) / (d : ℝ) := by
  let e_a : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1
  let e_b : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single b 1
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure e_a e_b
  have hlin :
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪e_a, (v : EuclideanSpace ℝ (Fin d))⟫ * ⟪e_b, (v : EuclideanSpace ℝ (Fin d))⟫) =
        fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (v : EuclideanSpace ℝ (Fin d)) a * (v : EuclideanSpace ℝ (Fin d)) b := by
    ext v
    simp [e_a, e_b, EuclideanSpace.inner_single_left]
  rw [hlin] at h
  rw [h, finrank_euclideanSpace_fin]
  congr 1
  simp only [e_a, e_b, EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases hab : a = b <;> simp [hab]

/-- Second inner-product moment on the unit sphere:
`\mathbb{E}_{v \sim \mathrm{Unif}(\mathbb{S}^{d-1})}[\langle a, v\rangle^2]`
`= \Vert a\Vert^2 / d`. -/
theorem integral_inner_sq_uniformSphereMeasure {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ‖a‖ ^ 2 / (d : ℝ) := by
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure a a
  simp_rw [← sq, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin] at h
  exact h

/-- Auxiliary `chiMeasure d 1` fourth-moment identity `∫ r^4 = d (d + 2)`. -/
private theorem integral_pow_four_chiMeasure (d : ℕ) (hd : 0 < d) :
    ∫ r : ℝ, r ^ 4 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 = (d : ℝ) * ((d : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [TauCeti.Probability.integral_pow_chiMeasure hd_pos one_pos 4]
  have h4 : (((4 : ℕ) : ℝ) / 2) = 2 := by norm_num
  rw [one_pow, one_mul, h4, Real.rpow_two, show ((d : ℝ) + (4 : ℕ)) / 2 = (d : ℝ) / 2 + 1 + 1 by
    push_cast; ring]
  have hG1 : Real.Gamma ((d : ℝ) / 2 + 1 + 1) =
      ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_add_one (by positivity)
  have hG0 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hGne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG1, hG0]
  field_simp [hGne]

/-- Fourth moment of `\mathrm{Unif}(\mathbb{S}^{d-1})`:
`\int u_a u_b u_c u_e \, d\sigma(u) =`
`(\delta_{ab}\delta_{ce} + \delta_{ac}\delta_{be} + \delta_{ae}\delta_{bc}) / (d (d + 2))`. -/
theorem integral_four_uniformSphereMeasure_eq {d : ℕ} (a b c e : Fin d) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (v : EuclideanSpace ℝ (Fin d)) a * (v : EuclideanSpace ℝ (Fin d)) b *
          (v : EuclideanSpace ℝ (Fin d)) c * (v : EuclideanSpace ℝ (Fin d)) e
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ((if a = b then (1 : ℝ) else 0) * (if c = e then (1 : ℝ) else 0) +
        (if a = c then (1 : ℝ) else 0) * (if b = e then (1 : ℝ) else 0) +
        (if a = e then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0)) /
          ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd_pos : 0 < d := Fin.pos a
  have : Nonempty (Fin d) := ⟨a⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single a 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let Φ : EuclideanSpace ℝ (Fin d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ :=
    fun x ↦ (TauCeti.sphereDirection e₀ x, ‖x‖)
  have hΦ_meas : Measurable Φ := (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
  let poly : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun v ↦
    (v : EuclideanSpace ℝ (Fin d)) a * (v : EuclideanSpace ℝ (Fin d)) b *
      (v : EuclideanSpace ℝ (Fin d)) c * (v : EuclideanSpace ℝ (Fin d)) e
  have hpoly_cont : Continuous poly := by fun_prop
  have hpoly_int : Integrable poly (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    hpoly_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hchi_int : Integrable (fun r : ℝ ↦ r ^ 4) (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
    TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 4
  have hmap : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map Φ =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.chiMeasure (d : ℝ) 1) := by
    simpa [Φ] using TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
  have hprod_int : Integrable (fun p :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦ poly p.1 * p.2 ^ 4)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.chiMeasure (d : ℝ) 1)) :=
    hpoly_int.mul_prod hchi_int
  have hx_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      x a * x b * x c * x e = poly (Φ x).1 * (Φ x).2 ^ 4 := by
    intro x
    have hcoord (idx : Fin d) :
        x idx = ‖x‖ * (TauCeti.sphereDirection e₀ x : EuclideanSpace ℝ (Fin d)) idx := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z idx)
        (TauCeti.norm_smul_sphereDirection e₀ x)
      simp only [PiLp.smul_apply, smul_eq_mul] at h
      exact h.symm
    dsimp only [poly, Φ]
    rw [hcoord a, hcoord b, hcoord c, hcoord e]
    ring
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
  have h_polar :
      ∫ x : EuclideanSpace ℝ (Fin d), x a * x b * x c * x e
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            poly v ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) *
          (∫ r : ℝ, r ^ 4 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1) := by
    simp_rw [hx_eq]
    have hm := integral_map hΦ_meas.aemeasurable (by
      rw [hmap]
      exact hprod_int.aestronglyMeasurable)
    rw [hmap, integral_prod_mul poly (fun r : ℝ ↦ r ^ 4)] at hm
    exact hm.symm
  have h_gauss :
      ∫ x : EuclideanSpace ℝ (Fin d), x a * x b * x c * x e
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (if a = b then (1 : ℝ) else 0) * (if c = e then (1 : ℝ) else 0) +
          (if a = c then (1 : ℝ) else 0) * (if b = e then (1 : ℝ) else 0) +
          (if a = e then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0) := by
    rw [← ProbabilityTheory.multivariateGaussian_zero_one (ι := Fin d),
      TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian Matrix.PosSemidef.one a b c e]
    simp [Matrix.one_apply]
  have hchi4 := integral_pow_four_chiMeasure d hd_pos
  have hden_ne : (d : ℝ) * ((d : ℝ) + 2) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    positivity
  rw [h_gauss, hchi4] at h_polar
  exact eq_div_of_mul_eq hden_ne h_polar.symm

end SphereMoments

/-! ### 3. Gaussian Norm and Inner-Product Moments -/

section GaussianMoments

private theorem stdGaussian_map_norm_fin {d : ℕ} (hd : 0 < d) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (norm : _ → ℝ) =
      TauCeti.Probability.chiMeasure (d : ℝ) 1 := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hmap := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
  have h2 := congrArg (Measure.map Prod.snd) hmap
  rw [Measure.map_map measurable_snd ((TauCeti.measurable_sphereDirection e₀).prodMk
    measurable_norm), finrank_euclideanSpace_fin] at h2
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
  have hsnd : (Prod.snd ∘ fun a : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.sphereDirection e₀ a, ‖a‖)) = (norm : EuclideanSpace ℝ (Fin d) → ℝ) := rfl
  rw [hsnd, Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2

/-- Auxiliary `chiMeasure d 1` eighth-moment identity `∫ r^8 = d (d + 2) (d + 4) (d + 6)`. -/
private theorem integral_pow_eight_chiMeasure (d : ℕ) (hd : 0 < d) :
    ∫ r : ℝ, r ^ 8 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 =
      (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [TauCeti.Probability.integral_pow_chiMeasure hd_pos one_pos 8]
  have h8 : (((8 : ℕ) : ℝ) / 2) = 4 := by norm_num
  rw [one_pow, one_mul, h8, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
    show ((d : ℝ) + (8 : ℕ)) / 2 = ((d : ℝ) / 2 + 3) + 1 by push_cast; ring]
  have hG3 : Real.Gamma (((d : ℝ) / 2 + 3) + 1) =
      ((d : ℝ) / 2 + 3) * Real.Gamma ((d : ℝ) / 2 + 3) :=
    Real.Gamma_add_one (by positivity)
  have hG2 : Real.Gamma ((d : ℝ) / 2 + 3) =
      ((d : ℝ) / 2 + 2) * Real.Gamma ((d : ℝ) / 2 + 2) := by
    rw [show (d : ℝ) / 2 + 3 = ((d : ℝ) / 2 + 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hG1 : Real.Gamma ((d : ℝ) / 2 + 2) =
      ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hG0 : Real.Gamma ((d : ℝ) / 2 + 1) =
      ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hGne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG3, hG2, hG1, hG0]
  field_simp [hGne]
  ring

/-- Every power `x ↦ ‖x‖^n` is integrable under `ProbabilityTheory.stdGaussian`. -/
theorem integrable_norm_pow_stdGaussian (d n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ n)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  by_cases hd : d = 0
  · subst hd
    exact (integrable_const (0 ^ n : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ by
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0])
  · have hnorm := stdGaussian_map_norm_fin (Nat.pos_of_ne_zero hd)
    have hchi := TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 n
    rw [← hnorm] at hchi
    exact hchi.comp_measurable measurable_norm

/-- Fourth norm moment of standard Gaussian `\mathbb{E}[\Vert u\Vert^4] = d (d + 2)`. -/
theorem integral_norm_pow_four_stdGaussian (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 4
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * ((d : ℝ) + 2) := by
  by_cases hd : d = 0
  · subst hd
    have hconst : (fun u : EuclideanSpace ℝ (Fin 0) ↦ ‖u‖ ^ 4) = fun _ ↦ (0 : ℝ) := by
      ext u; simp [Subsingleton.elim u 0]
    simp [hconst]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hnorm := stdGaussian_map_norm_fin hd_pos
    have hint : Integrable (fun r : ℝ ↦ r ^ 4)
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (norm : _ → ℝ)) := by
      rw [hnorm]
      exact TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 4
    have hm := integral_map measurable_norm.aemeasurable hint.aestronglyMeasurable
    rw [hnorm, integral_pow_four_chiMeasure d hd_pos] at hm
    exact hm.symm

/-- Eighth norm moment of standard Gaussian
`\mathbb{E}[\Vert u\Vert^8] = d (d + 2) (d + 4) (d + 6)`. -/
theorem integral_norm_pow_eight_stdGaussian (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 8
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) := by
  by_cases hd : d = 0
  · subst hd
    have hconst : (fun u : EuclideanSpace ℝ (Fin 0) ↦ ‖u‖ ^ 8) = fun _ ↦ (0 : ℝ) := by
      ext u; simp [Subsingleton.elim u 0]
    simp [hconst]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hnorm := stdGaussian_map_norm_fin hd_pos
    have hint : Integrable (fun r : ℝ ↦ r ^ 8)
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (norm : _ → ℝ)) := by
      rw [hnorm]
      exact TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 8
    have hm := integral_map measurable_norm.aemeasurable hint.aestronglyMeasurable
    rw [hnorm, integral_pow_eight_chiMeasure d hd_pos] at hm
    exact hm.symm

/-- Second inner-product moment of standard Gaussian
`\mathbb{E}[\langle a, u\rangle^2] = \Vert a\Vert^2`. -/
theorem integral_inner_sq_stdGaussian {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪a, u⟫ ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ‖a‖ ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ a
  have hvar := ProbabilityTheory.variance_dual_stdGaussian L
  have hmean : ∫ x, L x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
    ProbabilityTheory.integral_strongDual_stdGaussian L
  have hmem : MemLp L 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ProbabilityTheory.IsGaussian.memLp_dual _ L 2 (by norm_num)
  rw [variance_eq_integral hmem.aemeasurable, hmean] at hvar
  have hnorm : ‖L‖ = ‖a‖ := by simp [L]
  rw [hnorm] at hvar
  simpa [L, Pi.sub_def] using hvar

/-- Fourth weighted inner-product moment of standard Gaussian
`\mathbb{E}[\langle a, u\rangle^2 \Vert u\Vert^2] = (d + 2)\Vert a\Vert^2`. -/
theorem integral_inner_sq_mul_norm_sq_stdGaussian {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪a, u⟫ ^ 2 * ‖u‖ ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) + 2) * ‖a‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    have ha0 : a = 0 := Subsingleton.elim a 0
    rw [ha0]
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let Φ : EuclideanSpace ℝ (Fin d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ :=
      fun u ↦ (TauCeti.sphereDirection e₀ u, ‖u‖)
    have hΦ_meas : Measurable Φ := (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
    have hmap : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map Φ =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (TauCeti.Probability.chiMeasure (d : ℝ) 1) := by
      simpa [Φ] using TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
    have hsph_cont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) := by
      fun_prop
    have hsph_int : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      hsph_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hchi_int : Integrable (fun r : ℝ ↦ r ^ 4) (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
      TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 4
    have hprod_int : Integrable (fun p :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          ⟪a, (p.1 : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * p.2 ^ 4)
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (TauCeti.Probability.chiMeasure (d : ℝ) 1)) :=
      hsph_int.mul_prod hchi_int
    have hu_eq : ∀ u : EuclideanSpace ℝ (Fin d), ⟪a, u⟫ ^ 2 * ‖u‖ ^ 2 =
        ⟪a, ((Φ u).1 : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * (Φ u).2 ^ 4 := by
      intro u
      have hid : ⟪a, u⟫ = ‖u‖ * ⟪a, (TauCeti.sphereDirection e₀ u : EuclideanSpace ℝ (Fin d))⟫ := by
        conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e₀ u, inner_smul_right]
      dsimp only [Φ]
      rw [hid]
      ring
    simp_rw [hu_eq]
    have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (d : ℝ) 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
    have hm := integral_map hΦ_meas.aemeasurable (by
      rw [hmap]
      exact hprod_int.aestronglyMeasurable)
    rw [hmap, integral_prod_mul
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
      (fun r : ℝ ↦ r ^ 4)] at hm
    rw [← hm, integral_inner_sq_uniformSphereMeasure, integral_pow_four_chiMeasure d hd_pos]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp [hd_ne]

end GaussianMoments

end Papers.arxiv_2610_24373

end
