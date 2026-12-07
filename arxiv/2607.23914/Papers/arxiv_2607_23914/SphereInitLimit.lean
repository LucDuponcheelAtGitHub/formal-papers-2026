module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Sphere Initialization Moments, Gaussian Limit, and Streaming Witness

Exact second and fourth moments of the initial overlap $\rho_0 = \langle \hat v_0, v_0 \rangle$
for $\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$, the high-dimensional Gaussian limit
$\sqrt{d}\,\rho_0 \stackrel{d}{\to} \mathcal{N}(0, 1)$, and the canonical infinite-product
streaming probability space for Apratim Dey, *The Phase Transition in Online PCA Depends on
$n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `integral_sq_init_overlap`, `integral_pow_four_init_overlap`,
  `integral_pow_four_init_overlap_le`: exact moments
  $\mathbb{E}[\rho_0^2] = 1/d$, $\mathbb{E}[\rho_0^4] = 3/(d(d+2))$, and
  $\mathbb{E}[\rho_0^4] \le 3/d^2$.
* `tendsto_coe_dim_atTop`, `tendstoInDistribution_sqrt_mul_init_overlap`,
  `tendsto_charFun_sqrt_mul_init_overlap`:
  asymptotic normality $\sqrt{d}\,\rho_0 \stackrel{d}{\to} \mathcal{N}(0, 1)$ and pointwise
  characteristic-function convergence along `{d : ℕ // 2 ≤ d}`.
* `StreamingSpace`, `streamingMeasure`, `streamingMeasure_def`,
  `isProbabilityMeasure_streamingMeasure`, `hasLaw_fst_streamingMeasure`,
  `hasLaw_sample_streamingMeasure`, `iIndepFun_sample_streamingMeasure`,
  `indepFun_init_samples_streamingMeasure`:
  canonical probability space supporting $\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$
  independent of i.i.d. samples $X_k \sim \mathcal{N}(0, \Sigma)$.

## Source correspondence

* `sections/main_results.tex` (`thm:critical`, `lemma:uniform_bounds_rho` initialization moments),
  `sections/proofs.tex` (proof of `thm:critical`, asymptotic normality of $\sqrt{d}\,\rho_0$).

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2607_23914

/-! ### Exact Second and Fourth Moments of the Initial Overlap $\rho_0$ -/

/-- Exact second moment $\mathbb{E}[\langle \hat v_0, v_0 \rangle^2] = 1/d$ for
$\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ and $\|v_0\| = 1$. -/
theorem integral_sq_init_overlap {d : ℕ} (hd : 2 ≤ d)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 ∂P = 1 / (d : ℝ) := by
  have hd_fin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hlaw : HasLaw (fun ω ↦ ⟪v₀, (vHat₀ ω : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
      (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) P := by
    have hsq := hvHat₀.sq_inner_uniformSphereMeasure hd_fin v₀
    simpa only [finrank_euclideanSpace_fin, hv₀, one_pow, one_mul, Measure.map_id'] using hsq
  have hrew : (∫ ω, ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 ∂P) =
      ∫ x : ℝ, x ∂betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
    simpa only [real_inner_comm _ v₀] using hlaw.integral_eq
  have hb : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [hrew, integral_id_betaMeasure (by norm_num : (0 : ℝ) < 1 / 2) hb]
  field_simp [hd_ne]
  ring

/-- Exact fourth moment $\mathbb{E}[\langle \hat v_0, v_0 \rangle^4] = 3 / (d(d + 2))$ for
$\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ and $\|v_0\| = 1$ ($d \ge 2$). -/
theorem integral_pow_four_init_overlap {d : ℕ} (hd : 2 ≤ d)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 4 ∂P =
      3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd_fin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hlaw : HasLaw (fun ω ↦ ⟪v₀, (vHat₀ ω : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
      (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) P := by
    have hsq := hvHat₀.sq_inner_uniformSphereMeasure hd_fin v₀
    simpa only [finrank_euclideanSpace_fin, hv₀, one_pow, one_mul, Measure.map_id'] using hsq
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hrew : (∫ ω, ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 4 ∂P) =
      ∫ x : ℝ, x ^ 2 ∂betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
    simpa only [Function.comp_def, ← pow_mul, real_inner_comm _ v₀] using hcomp
  have hb : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [hrew, integral_pow_betaMeasure_eq_prod (by norm_num : (0 : ℝ) < 1 / 2) hb 2,
    Finset.prod_range_succ, Finset.prod_range_one]
  norm_num only [Nat.cast_zero, Nat.cast_one, add_zero]
  field_simp [hd_ne, hd2_ne]
  ring

/-- Upper bound $\mathbb{E}[\langle \hat v_0, v_0 \rangle^4] \le 3 / d^2$ for
$\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ and $\|v_0\| = 1$ ($d \ge 2$). -/
theorem integral_pow_four_init_overlap_le {d : ℕ} (hd : 2 ≤ d)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 4 ∂P ≤ 3 / (d : ℝ) ^ 2 := by
  rw [integral_pow_four_init_overlap hd hv₀ hvHat₀]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 2) := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hd_pos) hden

/-! ### High-Dimensional Gaussian Limit $\sqrt{d}\,\rho_0 \stackrel{d}{\to} \mathcal{N}(0, 1)$ -/

/-- Under the standard Gaussian law on `EuclideanSpace ℝ (Fin d)`, the inner product with any
unit vector has exact standard normal law `gaussianReal 0 1`. -/
private lemma hasLaw_inner_stdGaussian {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨by fun_prop, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((t : ℂ) * (⟪x, v⟫ : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((⟪x, t • v⟫ : ℂ) * Complex.I) := by
    funext x
    rw [real_inner_smul_right, Complex.ofReal_mul]
  rw [hinner, ← charFun_apply, charFun_stdGaussian, norm_smul, Real.norm_eq_abs, hv, mul_one,
    ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, charFun_gaussianReal]
  simp [neg_div]

/-- Nontriviality of `EuclideanSpace ℝ (Fin d)` for $d \ge 2$. -/
private lemma nontrivial_euclideanSpace_fin {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) h
  simp at this

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin d))` with $d \ge 2$, the origin has zero measure. -/
private lemma stdGaussian_ae_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  have h0 : (stdGaussian (EuclideanSpace ℝ (Fin d))) {(0 : EuclideanSpace ℝ (Fin d))} = 0 := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
      exact measure_singleton 0
    simp [hvol]
  simpa [ae_iff] using h0

/-- Exact $L^2$ distance $\mathbb{E}[(\|x\|^2 / d - 1)^2] = 2 / d$ for
$x \sim \mathcal{N}(0, I_d)$ ($d \ge 1$). -/
private lemma integral_sq_norm_sq_div_sub_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ ^ 2 / (d : ℝ) - 1) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (chiSquaredMeasure (d : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [finrank_euclideanSpace_fin] using
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm_sq_stdGaussian
  have hcomp := hlaw.integral_comp (f := fun y : ℝ ↦ (y / (d : ℝ) - 1) ^ 2) (by fun_prop)
  have hrew : (∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ ^ 2 / (d : ℝ) - 1) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ y : ℝ, (y / (d : ℝ) - 1) ^ 2 ∂chiSquaredMeasure (d : ℝ) := hcomp
  rw [hrew]
  have hvar := variance_id_chiSquaredMeasure (k := (d : ℝ)) hd_pos.le
  have hmean := integral_id_chiSquaredMeasure (k := (d : ℝ)) hd_pos.le
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, hmean] at hvar
  have hfun : (fun y : ℝ ↦ (y / (d : ℝ) - 1) ^ 2) =
      fun y : ℝ ↦ ((d : ℝ) ^ 2)⁻¹ * (y - (d : ℝ)) ^ 2 := by
    funext y
    field_simp [hd_pos.ne']
  rw [hfun, integral_const_mul, hvar]
  field_simp [hd_pos.ne']

/-- Integrability of $(\|x\|^2 / d - 1)^2$ under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
private lemma integrable_sq_norm_sq_div_sub_one {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2 / (d : ℝ) - 1) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (chiSquaredMeasure (d : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [finrank_euclideanSpace_fin] using
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm_sq_stdGaussian
  have : IsProbabilityMeasure (chiSquaredMeasure (d : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) (chiSquaredMeasure (d : ℝ)) := by
    have h := (integrable_rpow_chiSquaredMeasure_iff hd_pos 2).mpr (by linarith)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    exact Real.rpow_two y
  have h1 : Integrable (fun y : ℝ ↦ y) (chiSquaredMeasure (d : ℝ)) := by
    have h := (integrable_rpow_chiSquaredMeasure_iff hd_pos 1).mpr (by linarith)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    exact Real.rpow_one y
  have hquad : Integrable (fun y : ℝ ↦ (y / (d : ℝ) - 1) ^ 2) (chiSquaredMeasure (d : ℝ)) := by
    have hexp : (fun y : ℝ ↦ (y / (d : ℝ) - 1) ^ 2) =
        fun y ↦ ((d : ℝ) ^ 2)⁻¹ * y ^ 2 + (-(2 / (d : ℝ))) * y + 1 := by
      funext y
      field_simp [hd_pos.ne']
      ring
    rw [hexp]
    exact ((h2.const_mul _).add (h1.const_mul _)).add (integrable_const 1)
  exact hlaw.integrable_fun_comp hquad

/-- Tail concentration of the scaled Gaussian radius $\|x\| / \sqrt{d} \to 1$ in probability. -/
private lemma tendsto_stdGaussian_abs_norm_div_sqrt_sub_one (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {x | ε ≤ |‖x‖ / Real.sqrt (d : ℝ) - 1|})
      atTop (𝓝 0) := by
  have hL2 : TendstoInProb (fun d ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun d x ↦ ‖x‖ ^ 2 / (d : ℝ)) atTop 1 := by
    refine tendstoInProb_of_tendsto_integral_sq ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      exact integrable_sq_norm_sq_div_sub_one hd
    · have h2d : Tendsto (fun d : ℕ ↦ (2 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine h2d.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact (integral_sq_norm_sq_div_sub_one hd).symm
  have hprob := (tendstoInProb_iff_le (fun d ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    (fun d x ↦ ‖x‖ ^ 2 / (d : ℝ)) atTop 1).mp hL2 ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hprob
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  set r : ℝ := ‖x‖ / Real.sqrt (d : ℝ)
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg x) (Real.sqrt_nonneg _)
  have hsq : r ^ 2 = ‖x‖ ^ 2 / (d : ℝ) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
  have hfac : |‖x‖ ^ 2 / (d : ℝ) - 1| = |r - 1| * (r + 1) := by
    rw [← hsq, show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ r + 1 by linarith)]
  rw [hfac]
  nlinarith [abs_nonneg (r - 1)]

/-- The natural-number embedding `{d : ℕ // 2 ≤ d} → ℕ` diverges to infinity along `atTop`. -/
theorem tendsto_coe_dim_atTop :
    Tendsto (Subtype.val : {d : ℕ // 2 ≤ d} → ℕ) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 2, le_max_right b 2⟩, fun _ hd ↦ (le_max_left b 2).trans hd⟩

/-- **High-dimensional Gaussian limit for uniform sphere initialization**: if
$\hat v_0^{(d)} \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ on varying probability spaces
$(\Omega_d, P_d)$ and $\|v_0^{(d)}\| = 1$ for $d \ge 2$, then
$\sqrt{d}\,\langle \hat v_0^{(d)}, v_0^{(d)} \rangle \stackrel{d}{\to} \mathcal{N}(0, 1)$
as $d \to \infty$. -/
theorem tendstoInDistribution_sqrt_mul_init_overlap
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : ∀ d,
      HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        Real.sqrt (d : ℝ) * ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫)
      atTop G P P' := by
  let μG : ∀ d : {d : ℕ // 2 ≤ d}, Measure (EuclideanSpace ℝ (Fin d)) :=
    fun d ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let X : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d) → ℝ := fun d x ↦ ⟪x, v₀ d⟫
  let s : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d) → ℝ :=
    fun d x ↦ ‖x‖ / Real.sqrt (d : ℝ)
  have hX_conv : TendstoInDistribution X atTop G μG P' := by
    refine ⟨fun d ↦ by fun_prop, hG.aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr fun d ↦ ?_
    exact ProbabilityMeasure.toMeasure_injective
      (hG.map_eq.trans (hasLaw_inner_stdGaussian (hv₀ d)).map_eq.symm)
  have hdiv : TendstoInDistribution (fun (d : {d : ℕ // 2 ≤ d}) x ↦ X d x / s d x) atTop
      (fun ω' ↦ G ω' / 1) μG P' :=
    hX_conv.div_of_tendsto_measure_abs_sub_ge one_ne_zero (fun d ↦ by fun_prop)
      (fun ε hε ↦ (tendsto_stdGaussian_abs_norm_div_sqrt_sub_one ε hε).comp tendsto_coe_dim_atTop)
  have hdiv' : TendstoInDistribution (fun (d : {d : ℕ // 2 ≤ d}) x ↦ X d x / s d x)
      atTop G μG P' := by
    simpa only [div_one] using hdiv
  have hY_aem : ∀ d : {d : ℕ // 2 ≤ d}, AEMeasurable
      (fun ω ↦ Real.sqrt (d : ℝ) * ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫) (P d) := by
    intro d
    have hcont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.sqrt (d : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀ d⟫) := by fun_prop
    exact hcont.measurable.comp_aemeasurable (hvHat₀ d).aemeasurable
  refine ⟨hY_aem, hG.aemeasurable, ?_⟩
  refine hdiv'.tendsto.congr fun d ↦ ?_
  refine ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.2
    linarith
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨v₀ d, mem_sphere_zero_iff_norm.mpr (hv₀ d)⟩
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun u ↦ Real.sqrt (d : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀ d⟫
  have hf : Measurable f := by fun_prop
  have hPmap : (P d).map (fun ω ↦ f (vHat₀ d ω)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map f := by
    rw [← (hvHat₀ d).map_eq, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
      (hvHat₀ d).aemeasurable]
    rfl
  have hGmap : (μG d).map (fun x ↦ f (sphereDirection e x)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map f := by
    rw [← stdGaussian_map_sphereDirection e,
      Measure.map_map hf (measurable_sphereDirection e)]
    rfl
  have hae : (fun x ↦ X d x / s d x) =ᵐ[μG d] (fun x ↦ f (sphereDirection e x)) := by
    filter_upwards [stdGaussian_ae_ne_zero d.2] with x hx
    have hdir : (sphereDirection e x : EuclideanSpace ℝ (Fin d)) = ‖x‖⁻¹ • x :=
      coe_sphereDirection_of_ne_zero e hx
    simp only [X, s, f, hdir, real_inner_smul_left]
    field_simp [norm_ne_zero_iff.mpr hx, (Real.sqrt_pos.mpr hd_pos).ne']
  exact (Measure.map_congr hae).trans (hGmap.trans hPmap.symm)

/-- Characteristic-function convergence from `TendstoInDistribution` along `{d : ℕ // 2 ≤ d}`. -/
theorem tendsto_charFun_dim_of_tendstoInDistribution
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ} {X' : Ω' → ℝ}
    (h : TendstoInDistribution X atTop X' P P') (t : ℝ) :
    Tendsto (fun d ↦ charFun ((P d).map (X d)) t) atTop (𝓝 (charFun (P'.map X') t)) := by
  let dOf : ℕ → {d : ℕ // 2 ≤ d} := fun m ↦ ⟨m + 2, by omega⟩
  let toIdx : {d : ℕ // 2 ≤ d} → ℕ := fun d ↦ d.1 - 2
  have hdOf : Tendsto dOf atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun d ↦
      ⟨d.1, fun m hm ↦ show d.1 ≤ m + 2 by omega⟩
  have htoIdx : Tendsto toIdx atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨b + 2, by omega⟩, fun d (hd : b + 2 ≤ d.1) ↦ by dsimp [toIdx]; omega⟩
  have hnat : TendstoInDistribution (fun m : ℕ ↦ X (dOf m)) atTop X'
      (fun m ↦ P (dOf m)) P' :=
    ⟨fun m ↦ h.forall_aemeasurable (dOf m), h.aemeasurable_limit, h.tendsto.comp hdOf⟩
  exact ((hnat.tendsto_charFun t).comp htoIdx).congr fun d ↦
    congrArg (fun q : {d : ℕ // 2 ≤ d} ↦ charFun ((P q).map (X q)) t)
      (Subtype.ext (Nat.sub_add_cancel d.2))

/-- Lévy's continuity theorem along `{d : ℕ // 2 ≤ d}`: pointwise characteristic-function
convergence implies `TendstoInDistribution`. -/
theorem tendstoInDistribution_dim_of_tendsto_charFun
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ} {X' : Ω' → ℝ}
    (hX : ∀ d, AEMeasurable (X d) (P d)) (hX' : AEMeasurable X' P')
    (hcf : ∀ t : ℝ,
      Tendsto (fun d ↦ charFun ((P d).map (X d)) t) atTop (𝓝 (charFun (P'.map X') t))) :
    TendstoInDistribution X atTop X' P P' := by
  let dOf : ℕ → {d : ℕ // 2 ≤ d} := fun m ↦ ⟨m + 2, by omega⟩
  let toIdx : {d : ℕ // 2 ≤ d} → ℕ := fun d ↦ d.1 - 2
  have hdOf : Tendsto dOf atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun d ↦
      ⟨d.1, fun m hm ↦ show d.1 ≤ m + 2 by omega⟩
  have htoIdx : Tendsto toIdx atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨b + 2, by omega⟩, fun d (hd : b + 2 ≤ d.1) ↦ by dsimp [toIdx]; omega⟩
  have hnat : TendstoInDistribution (fun m : ℕ ↦ X (dOf m)) atTop X'
      (fun m ↦ P (dOf m)) P' :=
    TendstoInDistribution.of_tendsto_charFun (fun m ↦ hX (dOf m)) hX' fun t ↦ (hcf t).comp hdOf
  let μX : {d : ℕ // 2 ≤ d} → ProbabilityMeasure ℝ :=
    fun d ↦ ⟨(P d).map (X d), inferInstance⟩
  exact ⟨hX, hX', (hnat.tendsto.comp htoIdx).congr fun d ↦
    congrArg μX (Subtype.ext (Nat.sub_add_cancel d.2))⟩

/-- Characteristic-function convergence corollary of `tendstoInDistribution_sqrt_mul_init_overlap`:
for every $t \in \mathbb{R}$,
$\mathbb{E}[e^{i t \sqrt{d}\langle \hat v_0^{(d)}, v_0^{(d)} \rangle}] \to e^{-t^2 / 2}$. -/
theorem tendsto_charFun_sqrt_mul_init_overlap
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : ∀ d,
      HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d)) (t : ℝ) :
    Tendsto
      (fun (d : {d : ℕ // 2 ≤ d}) ↦ charFun ((P d).map
        (fun ω ↦ Real.sqrt (d : ℝ) * ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫)) t)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have hdist := tendstoInDistribution_sqrt_mul_init_overlap hv₀ hvHat₀
    (HasLaw.id (μ := gaussianReal 0 1))
  simpa [Measure.map_id, charFun_gaussianReal, neg_div] using
    tendsto_charFun_dim_of_tendstoInDistribution hdist t

/-! ### Canonical Intended-Domain Streaming Probability Space Witness -/

/-- Canonical product sample space
$\mathbb{S}^{d-1} \times (\mathbb{R}^d)^{\mathbb{N}}$ supporting the uniform initialization
$\hat v_0$ together with the infinite i.i.d. streaming sequence $(X_k)_{k \ge 0}$. -/
abbrev StreamingSpace (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → EuclideanSpace ℝ (Fin d))

/-- Canonical product probability measure
$\mathrm{Unif}(\mathbb{S}^{d-1}) \otimes \mathcal{N}(0, \Sigma)^{\otimes \mathbb{N}}$
on `StreamingSpace d`, where $\Sigma = \theta^2 v_0 v_0^\top + I_d$. -/
noncomputable def streamingMeasure {d : ℕ} (θ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measure (StreamingSpace d) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
    (Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (spikedCov θ v₀))

theorem streamingMeasure_def {d : ℕ} (θ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    streamingMeasure θ v₀ =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (spikedCov θ v₀)) := by rfl

/-- For $d \ge 2$, `streamingMeasure θ v₀` is a probability measure. -/
theorem isProbabilityMeasure_streamingMeasure {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (streamingMeasure θ v₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  unfold streamingMeasure
  infer_instance

/-- On `StreamingSpace d` under `streamingMeasure θ v₀` ($d \ge 2$), the first coordinate
$\hat v_0$ is uniformly distributed on the unit sphere $\mathbb{S}^{d-1}$. -/
theorem hasLaw_fst_streamingMeasure {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    HasLaw (Prod.fst : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (streamingMeasure θ v₀) := by
  have := isProbabilityMeasure_streamingMeasure hd θ v₀
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  unfold streamingMeasure
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- On `StreamingSpace d` under `streamingMeasure θ v₀` ($d \ge 2$), each sample $X_k$ has
law $\mathcal{N}(0, \theta^2 v_0 v_0^\top + I_d)$. -/
theorem hasLaw_sample_streamingMeasure {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    HasLaw (fun ω : StreamingSpace d ↦ ω.2 k)
      (multivariateGaussian 0 (spikedCov θ v₀)) (streamingMeasure θ v₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  refine ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable, ?_⟩
  unfold streamingMeasure
  have hcomp : (fun ω : StreamingSpace d ↦ ω.2 k) =
      (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x k) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- On `StreamingSpace d` under `streamingMeasure θ v₀` ($d \ge 2$), the streaming samples
$(X_k)_{k \ge 0}$ are mutually independent. -/
theorem iIndepFun_sample_streamingMeasure {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    iIndepFun (fun k (ω : StreamingSpace d) ↦ ω.2 k) (streamingMeasure θ v₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  have hpi : iIndepFun (fun k (x : ℕ → EuclideanSpace ℝ (Fin d)) ↦ x k)
      (Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (spikedCov θ v₀)) :=
    iIndepFun_eval_infinitePi _
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro s sets hsets
  have hsnd : (streamingMeasure θ v₀).map Prod.snd =
      Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (spikedCov θ v₀) := by
    unfold streamingMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hpre : (⋂ i ∈ s, (fun ω : StreamingSpace d ↦ ω.2 i) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ s, (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' sets i) := by
    ext ω
    simp
  have hmeas_inter : MeasurableSet
      (⋂ i ∈ s, (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' sets i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
  rw [hpre, ← Measure.map_apply measurable_snd hmeas_inter, hsnd, hpi s hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hsnd, Measure.map_apply measurable_snd (measurable_pi_apply i (hsets i hi))]
  rfl

/-- On `StreamingSpace d` under `streamingMeasure θ v₀` ($d \ge 2$), the initialization
$\hat v_0$ is independent of the entire streaming sample sequence $(X_k)_{k \ge 0}$. -/
theorem indepFun_init_samples_streamingMeasure {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    IndepFun (Prod.fst : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Prod.snd : StreamingSpace d → (ℕ → EuclideanSpace ℝ (Fin d)))
      (streamingMeasure θ v₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  unfold streamingMeasure
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

end Papers.arxiv_2607_23914
