module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15328.ResistanceMetric
public import Papers.arxiv_2602_15328.StieltjesIntegrals

import Papers.arxiv_2602_15328.GaussianConvolution
import TauCeti.Probability.Distributions.Affine

/-!
# Non-Stationary Covariance Functions on Linear Networks

Formalizes the scalar non-stationary covariance kernel on linear networks, its Gaussian-convolution
positive-semidefiniteness proof, local isotropy, the generalized Stieltjes representation,
closed-form Cauchy, complementary-error, and Gauss-hypergeometric examples, and the exponential
range/variance illustration and log-Gaussian Cox process intensity.

## Main declarations

* `scaleAvg`, `nonstationaryKernel`, `integrable_nonstationaryKernel`,
  `posSemidef_nonstationaryKernel`, `tendsto_nonstationaryKernel_sub_isotropic`,
  `diracMixingMeasure`, `expMixingMeasure`, `betaPrimeMixingMeasure`, `varianceParam`,
  `illustrationRange`, `illustrationVariance`, `illustrationKernel`, `localCorrCurve`,
  `lgcpIntensity`.

## Source correspondence

Section 3 (`\label{teo1}`, `\eqref{cova}`, `\eqref{cauchy}`, `\eqref{eq:aa}`, `\eqref{eq:bb}`,
lines 304–457) and Appendix A (`\label{app1}`, `\eqref{eq_aux}`, `\eqref{eq4}`, lines 674–720) of
Alfredo Alegría, *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

See `README.md#formalization-notes` for the missing `d_R(s, t)` factor under the square root
in Examples 3.2 and 3.3 and the analytic continuation of `₂F₁(1, 1/2; 3/2; z)` to `z ≤ -1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Matrix Topology

/-! ### 1. Non-Stationary Kernel, Gaussian Convolution Proof, and Local Isotropy -/

/-- Pairwise arithmetic mean `α(s, t) = (a(s) + a(t)) / 2` of a spatial range function `a`. -/
def scaleAvg {α : Type*} (a : α → ℝ) (s t : α) : ℝ := (a s + a t) / 2

/-- Definitional formula for `scaleAvg`. -/
theorem scaleAvg_def {α : Type*} (a : α → ℝ) (s t : α) : scaleAvg a s t = (a s + a t) / 2 := by rfl

@[simp, grind =]
theorem scaleAvg_self {α : Type*} (a : α → ℝ) (s : α) : scaleAvg a s s = a s := by
  rw [scaleAvg_def]; ring

@[simp]
theorem scaleAvg_const {α : Type*} (c : ℝ) (s t : α) : scaleAvg (fun _ ↦ c) s t = c := by
  rw [scaleAvg_def]; ring

/-- Symmetry of `scaleAvg`. -/
theorem scaleAvg_symm {α : Type*} (a : α → ℝ) (s t : α) : scaleAvg a s t = scaleAvg a t s := by
  rw [scaleAvg_def, scaleAvg_def, add_comm]

/-- Strict positivity of `scaleAvg a s t` when `0 < a s` and `0 < a t`. -/
theorem scaleAvg_pos {α : Type*} {a : α → ℝ} {s t : α} (hs : 0 < a s) (ht : 0 < a t) :
    0 < scaleAvg a s t := by rw [scaleAvg_def]; positivity

/-- Non-stationary resistance-mixture covariance kernel on a linear network `L`:
`K(s, t) = ∫ w > 0, √(b(s) b(t)) / √(α(s, t) + d_R(s, t) w) dF(w)`. -/
def nonstationaryKernel (L : LinearNetwork) (a b : L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) : ℝ :=
  ∫ w : Set.Ioi (0 : ℝ),
    Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t + L.resistanceMetric s t * w.1) ∂F

/-- Definitional integral formula for `nonstationaryKernel`. -/
theorem nonstationaryKernel_def (L : LinearNetwork) (a b : L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) :
    nonstationaryKernel L a b F s t = ∫ w : Set.Ioi (0 : ℝ),
      Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t + L.resistanceMetric s t * w.1) ∂F := by rfl

/-- Integrability of the `nonstationaryKernel` integrand under any finite measure `F` on `(0, ∞)`
whenever `0 < a s` and `0 < a t`. -/
theorem integrable_nonstationaryKernel (L : LinearNetwork) {a : L.Point → ℝ} (b : L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] {s t : L.Point}
    (has : 0 < a s) (hat : 0 < a t) :
    Integrable (fun w : Set.Ioi (0 : ℝ) ↦
      Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t + L.resistanceMetric s t * w.1)) F := by
  have hα := scaleAvg_pos has hat; have hd := L.resistanceMetric_nonneg s t
  refine (integrable_const (Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
  have hw : 0 < w.1 := w.2
  rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hα)
    (Real.sqrt_le_sqrt (by nlinarith))

/-- Symmetry of `nonstationaryKernel`. -/
theorem nonstationaryKernel_symm (L : LinearNetwork) (a b : L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) :
    nonstationaryKernel L a b F s t = nonstationaryKernel L a b F t s := by
  rw [nonstationaryKernel_def, nonstationaryKernel_def]; congr 1; ext w
  rw [mul_comm (b s) (b t), scaleAvg_symm a s t, L.resistanceMetric_symm s t]

/-- Pointwise nonnegativity of `nonstationaryKernel`. -/
theorem nonstationaryKernel_nonneg (L : LinearNetwork) (a b : L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) : 0 ≤ nonstationaryKernel L a b F s t :=
  integral_nonneg fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Representation of `nonstationaryKernel` via the standard Gaussian exponential moment. -/
theorem nonstationaryKernel_eq_integral_gaussian_moment (L : LinearNetwork)
    {a : L.Point → ℝ} (b : L.Point → ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) :
    nonstationaryKernel L a b F s t = (Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t)) *
      ∫ w : Set.Ioi (0 : ℝ),
        (∫ y : ℝ, Real.exp (-(w.1 * L.resistanceMetric s t * y ^ 2 / (2 * scaleAvg a s t)))
          ∂gaussianReal 0 1) ∂F := by
  have hα := scaleAvg_pos has hat; rw [nonstationaryKernel_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  rw [div_eq_mul_inv, inv_sqrt_add_eq_integral_gaussianReal hα (L.resistanceMetric_nonneg s t) w.2,
    ← mul_assoc, ← div_eq_mul_inv]

/-- Representation of `nonstationaryKernel` as the expectation over `auxGRF L` of convolved normal
densities weighted by `w ^ (-1 / 2)`. -/
theorem nonstationaryKernel_eq_expectation_convolution (L : LinearNetwork) (vStar : L.vertices)
    {a : L.Point → ℝ} (b : L.Point → ℝ) (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F]
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) :
    nonstationaryKernel L a b F s t = Real.sqrt Real.pi * Real.sqrt (b s * b t) *
      ∫ ω, (∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ,
        gaussianPDFReal (auxGRF L s ω / Real.sqrt 2)
          (NNReal.mk (a s / (4 * w.1))
            (div_nonneg has.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
          gaussianPDFReal (auxGRF L t ω / Real.sqrt 2)
            (NNReal.mk (a t / (4 * w.1))
              (div_nonneg hat.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
        (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂auxMeasure L vStar := by
  rw [nonstationaryKernel_def, show (fun w : Set.Ioi (0 : ℝ) ↦
      Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t + L.resistanceMetric s t * w.1)) =
      fun w ↦ Real.sqrt (b s * b t) *
        (Real.sqrt ((a s + a t) / 2 + L.resistanceMetric s t * w.1))⁻¹ from
      funext fun w ↦ by rw [scaleAvg_def, div_eq_mul_inv], integral_const_mul,
    kernel_integral_eq_expectation_double (measurable_auxGRF L s) (measurable_auxGRF L t)
      has hat (L.resistanceMetric_nonneg s t) (hasLaw_sub_auxGRF L vStar s t)]
  ring

/-- Finite quadratic-form identity for `nonstationaryKernel` as `√π` times the expectation of the
integrated squared linear combination of normal densities. -/
theorem sum_mul_nonstationaryKernel_eq {ι : Type*} (L : LinearNetwork) (vStar : L.vertices)
    {a b : L.Point → ℝ} (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 ≤ b s)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F]
    (I : Finset ι) (r : ι → ℝ) (s : ι → L.Point) :
    ∑ i ∈ I, ∑ j ∈ I, r i * r j * nonstationaryKernel L a b F (s i) (s j) =
      Real.sqrt Real.pi * ∫ ω, (∫ w : Set.Ioi (0 : ℝ), (∫ z : ℝ,
        (∑ i ∈ I, (r i * Real.sqrt (b (s i))) *
          gaussianPDFReal (auxGRF L (s i) ω / Real.sqrt 2)
            (NNReal.mk (a (s i) / (4 * w.1))
              (div_nonneg (ha (s i)).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) ^ 2 *
          (w.1) ^ (-(1 / 2 : ℝ))) ∂F) ∂auxMeasure L vStar := by
  rw [← sum_mul_expectation_double_eq I (fun i ↦ r i * Real.sqrt (b (s i)))
    (fun i ↦ a (s i)) (fun i ↦ ha (s i)) (fun i ↦ auxGRF L (s i))
    (fun i ↦ measurable_auxGRF L (s i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nonstationaryKernel_eq_expectation_convolution L vStar b F (ha (s i)) (ha (s j)),
    Real.sqrt_mul (hb (s i))]; ring

/-- Positive semidefiniteness of `nonstationaryKernel L a b F` on `L.Point` for arbitrary positive
functions `a, b : L.Point → ℝ` and any finite measure `F` on `(0, ∞)`. -/
theorem posSemidef_nonstationaryKernel (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) (F : Measure (Set.Ioi (0 : ℝ)))
    [IsFiniteMeasure F] : Matrix.PosSemidef (nonstationaryKernel L a b F) := by
  let vStar : L.vertices := L.connected.nonempty.some
  refine ⟨Matrix.IsHermitian.ext_iff.mpr fun s t ↦ ?_, fun x ↦ ?_⟩
  · rw [star_trivial]; exact nonstationaryKernel_symm L a b F t s
  · have hsum : (x.sum fun s xs ↦ x.sum fun t xt ↦ star xs * nonstationaryKernel L a b F s t * xt) =
        ∑ s ∈ x.support, ∑ t ∈ x.support,
          x s * x t * nonstationaryKernel L a b F ((fun p ↦ p) s) ((fun p ↦ p) t) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [star_trivial]; ring
    rw [hsum, sum_mul_nonstationaryKernel_eq L vStar ha (fun s ↦ (hb s).le) F x.support x fun p ↦ p]
    exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ integral_nonneg fun w ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg w.2.le _))

/-- Every finite sample covariance matrix formed from `nonstationaryKernel L a b F` is positive
semidefinite. -/
theorem posSemidef_nonstationaryKernel_submatrix (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) (F : Measure (Set.Ioi (0 : ℝ)))
    [IsFiniteMeasure F] {N : ℕ} (s : Fin N → L.Point) :
    Matrix.PosSemidef (Matrix.of fun i j : Fin N ↦ nonstationaryKernel L a b F (s i) (s j)) :=
  (posSemidef_nonstationaryKernel L ha hb F).submatrix s

private lemma abs_inv_sqrt_sub_inv_sqrt_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |(Real.sqrt u)⁻¹ - (Real.sqrt v)⁻¹| ≤ |u - v| / (2 * m * Real.sqrt m) := by
  have hsu := Real.sqrt_le_sqrt hu; have hsv := Real.sqrt_le_sqrt hv
  have hsm := Real.sqrt_pos.mpr hm
  have hsu0 := hsm.trans_le hsu; have hsv0 := hsm.trans_le hsv
  have hden_pos : 0 < Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by positivity
  have hdiff : (Real.sqrt u)⁻¹ - (Real.sqrt v)⁻¹ =
      (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
    have hsq : (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) = v - u := by
      nlinarith [Real.sq_sqrt (hm.trans_le hu).le, Real.sq_sqrt (hm.trans_le hv).le]
    field_simp [hsu0.ne', hsv0.ne', (add_pos hsu0 hsv0).ne']; linarith
  have hden : 2 * m * Real.sqrt m ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    have hprod := (Real.mul_self_sqrt hm.le).symm.trans_le (mul_le_mul hsu hsv hsm.le hsu0.le)
    calc 2 * m * Real.sqrt m = m * (2 * Real.sqrt m) := by ring
      _ ≤ (Real.sqrt u * Real.sqrt v) * (Real.sqrt u + Real.sqrt v) :=
        mul_le_mul hprod (by linarith) (by positivity) (by positivity)
  rw [hdiff, abs_div, abs_sub_comm, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- Asymptotic local isotropy of `nonstationaryKernel` as `a(p₁ i), a(p₂ i) → a(s₀)` and
`b(p₁ i), b(p₂ i) → b(s₀)`. -/
theorem tendsto_nonstationaryKernel_sub_isotropic {ι : Type*} {l : Filter ι}
    (L : LinearNetwork) {a b : L.Point → ℝ} (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F]
    {s₀ : L.Point} (ha₀ : 0 < a s₀) (hb₀ : 0 ≤ b s₀) {p₁ p₂ : ι → L.Point}
    (ha₁ : Tendsto (a ∘ p₁) l (𝓝 (a s₀))) (ha₂ : Tendsto (a ∘ p₂) l (𝓝 (a s₀)))
    (hb₁ : Tendsto (b ∘ p₁) l (𝓝 (b s₀))) (hb₂ : Tendsto (b ∘ p₂) l (𝓝 (b s₀))) :
    Tendsto (fun i ↦ nonstationaryKernel L a b F (p₁ i) (p₂ i) -
      ∫ w : Set.Ioi (0 : ℝ), b s₀ / Real.sqrt (a s₀ + L.resistanceMetric (p₁ i) (p₂ i) * w.1) ∂F)
      l (𝓝 0) := by
  let m : ℝ := a s₀ / 2; have hm : 0 < m := half_pos ha₀; have hsm := Real.sqrt_pos.mpr hm
  let β : ι → ℝ := fun i ↦ Real.sqrt (b (p₁ i) * b (p₂ i))
  let α : ι → ℝ := fun i ↦ scaleAvg a (p₁ i) (p₂ i)
  let B : ι → ℝ := fun i ↦
    (|β i - b s₀| / Real.sqrt m + b s₀ * (|α i - a s₀| / (2 * m * Real.sqrt m))) * F.real Set.univ
  have hβ_lim : Tendsto β l (𝓝 (b s₀)) := by
    simpa [β, Function.comp_def, Real.sqrt_mul_self hb₀] using
      (Real.continuous_sqrt.tendsto _).comp (hb₁.mul hb₂)
  have hα_lim : Tendsto α l (𝓝 (a s₀)) := by
    simpa [α, scaleAvg_def, Function.comp_def, show (a s₀ + a s₀) / 2 = a s₀ by ring] using
      (ha₁.add ha₂).div_const 2
  have hB_lim : Tendsto B l (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hβ_lim).div_const (Real.sqrt m)
    have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp hα_lim).div_const
      (2 * m * Real.sqrt m)).const_mul (b s₀)
    simpa [B] using (h1.add h2).mul_const (F.real Set.univ)
  refine squeeze_zero_norm' ?_ hB_lim
  filter_upwards [ha₁.eventually (Ioi_mem_nhds (half_lt_self ha₀)),
    ha₂.eventually (Ioi_mem_nhds (half_lt_self ha₀))] with i hi₁ hi₂
  have hi₁' : m < a (p₁ i) := hi₁; have hi₂' : m < a (p₂ i) := hi₂
  have hα_gt : m < α i := by dsimp [α, scaleAvg]; linarith
  have hint₁ := integrable_nonstationaryKernel L b F (hm.trans hi₁') (hm.trans hi₂')
    (s := p₁ i) (t := p₂ i)
  have hint₂ : Integrable (fun w : Set.Ioi (0 : ℝ) ↦
      b s₀ / Real.sqrt (a s₀ + L.resistanceMetric (p₁ i) (p₂ i) * w.1)) F := by
    simpa [Real.sqrt_mul_self hb₀] using integrable_nonstationaryKernel L (a := fun _ ↦ a s₀)
      (fun _ ↦ b s₀) F ha₀ ha₀ (s := p₁ i) (t := p₂ i)
  rw [nonstationaryKernel_def, ← integral_sub hint₁ hint₂]
  set C := |β i - b s₀| / Real.sqrt m + b s₀ * (|α i - a s₀| / (2 * m * Real.sqrt m))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint₁.sub hint₂).norm
    (integrable_const C) fun w ↦ ?_).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
  dsimp only [Real.norm_eq_abs]; set d := L.resistanceMetric (p₁ i) (p₂ i)
  have hdw := mul_nonneg (L.resistanceMetric_nonneg (p₁ i) (p₂ i)) w.2.le
  have hu_m : m ≤ α i + d * w.1 := by linarith
  have hv_m : m ≤ a s₀ + d * w.1 := by dsimp [m]; linarith
  have hsplit : β i / Real.sqrt (α i + d * w.1) - b s₀ / Real.sqrt (a s₀ + d * w.1) =
      (β i - b s₀) / Real.sqrt (α i + d * w.1) +
        b s₀ * ((Real.sqrt (α i + d * w.1))⁻¹ - (Real.sqrt (a s₀ + d * w.1))⁻¹) := by
    simp only [div_eq_mul_inv]; ring
  have h1 : |(β i - b s₀) / Real.sqrt (α i + d * w.1)| ≤ |β i - b s₀| / Real.sqrt m := by
    rw [abs_div, abs_of_pos (hsm.trans_le (Real.sqrt_le_sqrt hu_m))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsm (Real.sqrt_le_sqrt hu_m)
  have h2 : |b s₀ * ((Real.sqrt (α i + d * w.1))⁻¹ - (Real.sqrt (a s₀ + d * w.1))⁻¹)| ≤
      b s₀ * (|α i - a s₀| / (2 * m * Real.sqrt m)) := by
    rw [abs_mul, abs_of_nonneg hb₀]
    have hsub : |(α i + d * w.1) - (a s₀ + d * w.1)| = |α i - a s₀| := congrArg abs (by ring)
    exact mul_le_mul_of_nonneg_left (hsub ▸ abs_inv_sqrt_sub_inv_sqrt_le hm hu_m hv_m) hb₀
  change |β i / Real.sqrt (α i + d * w.1) - b s₀ / Real.sqrt (a s₀ + d * w.1)| ≤ C
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### 2. Generalized Stieltjes Representation and Closed-Form Examples -/

/-- Diagonal evaluation of `nonstationaryKernel`: `K(s, s) = (b(s) / √a(s)) * F.real Set.univ`. -/
theorem nonstationaryKernel_diag (L : LinearNetwork) (a : L.Point → ℝ) {b : L.Point → ℝ}
    (F : Measure (Set.Ioi (0 : ℝ))) {s : L.Point} (hbs : 0 ≤ b s) :
    nonstationaryKernel L a b F s s = (b s / Real.sqrt (a s)) * F.real Set.univ := by
  rw [nonstationaryKernel_def, show (fun w : Set.Ioi (0 : ℝ) ↦
      Real.sqrt (b s * b s) / Real.sqrt (scaleAvg a s s + L.resistanceMetric s s * w.1)) =
      fun _ ↦ b s / Real.sqrt (a s) from funext fun _ ↦ by
      rw [Real.sqrt_mul_self hbs, scaleAvg_self, L.resistanceMetric_self, zero_mul, add_zero],
    integral_const, smul_eq_mul, mul_comm]

/-- Off-diagonal evaluation of `nonstationaryKernel` in terms of `genStieltjesHalf`. -/
theorem nonstationaryKernel_of_ne (L : LinearNetwork) (a : L.Point → ℝ) {b : L.Point → ℝ}
    (F : Measure (Set.Ioi (0 : ℝ))) {s t : L.Point} (hbs : 0 ≤ b s) (hbt : 0 ≤ b t)
    (hst : s ≠ t) :
    nonstationaryKernel L a b F s t = Real.sqrt (b s * b t / L.resistanceMetric s t) *
      genStieltjesHalf F (scaleAvg a s t / L.resistanceMetric s t) := by
  have hd := L.resistanceMetric_pos_of_ne hst
  rw [nonstationaryKernel_def, show (fun w : Set.Ioi (0 : ℝ) ↦
      Real.sqrt (b s * b t) / Real.sqrt (scaleAvg a s t + L.resistanceMetric s t * w.1)) =
      fun w ↦ Real.sqrt (b s * b t / L.resistanceMetric s t) *
        (Real.sqrt (scaleAvg a s t / L.resistanceMetric s t + w.1))⁻¹ from funext fun w ↦ by
      rw [show scaleAvg a s t + L.resistanceMetric s t * w.1 =
          L.resistanceMetric s t * (scaleAvg a s t / L.resistanceMetric s t + w.1) by
        field_simp [hd.ne'], Real.sqrt_mul hd.le, Real.sqrt_div (mul_nonneg hbs hbt),
        div_mul_eq_div_div, div_eq_mul_inv],
    integral_const_mul, genStieltjesHalf_def]

/-- Piecewise diagonal and off-diagonal generalized Stieltjes representation of
`nonstationaryKernel`. -/
theorem nonstationaryKernel_eq_ite (L : LinearNetwork) (a : L.Point → ℝ) {b : L.Point → ℝ}
    (F : Measure (Set.Ioi (0 : ℝ))) {s t : L.Point} (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) :
    nonstationaryKernel L a b F s t = @ite ℝ (s = t) (Classical.propDecidable (s = t))
      ((b s / Real.sqrt (a s)) * F.real Set.univ)
      (Real.sqrt (b s * b t / L.resistanceMetric s t) *
        genStieltjesHalf F (scaleAvg a s t / L.resistanceMetric s t)) := by
  split_ifs with hst
  · subst hst; exact nonstationaryKernel_diag L a F hbs
  · exact nonstationaryKernel_of_ne L a F hbs hbt hst

/-- Specialization of `nonstationaryKernel` to constant parameter functions `a = a₀`, `b = b₀`. -/
theorem nonstationaryKernel_const_eq (L : LinearNetwork) {a₀ b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) :
    nonstationaryKernel L (fun _ ↦ a₀) (fun _ ↦ b₀) F s t =
      ∫ w : Set.Ioi (0 : ℝ), b₀ / Real.sqrt (a₀ + L.resistanceMetric s t * w.1) ∂F := by
  rw [nonstationaryKernel_def]; congr 1; ext w; rw [Real.sqrt_mul_self hb₀, scaleAvg_const]

/-- For constants `a₀ > 0` and `b₀ ≥ 0`, the constant-parameter kernel is a continuous completely
monotone function of `L.resistanceMetric`, hence positive semidefinite via Schoenberg's theorem. -/
theorem posSemidef_nonstationaryKernel_const (L : LinearNetwork) {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 ≤ b₀) (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
        (fun d : ℝ ↦ ∫ w : Set.Ioi (0 : ℝ), b₀ / Real.sqrt (a₀ + d * w.1) ∂F) ∧
      Matrix.PosSemidef (nonstationaryKernel L (fun _ ↦ a₀) (fun _ ↦ b₀) F) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_integral_inv_sqrt_add_mul F ha₀ hb₀
  exact ⟨hcm, (show nonstationaryKernel L (fun _ ↦ a₀) (fun _ ↦ b₀) F =
      fun s t ↦ ∫ w : Set.Ioi (0 : ℝ), b₀ / Real.sqrt (a₀ + L.resistanceMetric s t * w.1) ∂F
    from funext₂ fun s t ↦ nonstationaryKernel_const_eq L hb₀ F s t) ▸
    L.posSemidef_comp_resistanceMetric hcm⟩

/-- Dirac delta mixing measure on `(0, ∞)` concentrated at `η > 0`. -/
def diracMixingMeasure (η : ℝ) (hη : 0 < η) : Measure (Set.Ioi (0 : ℝ)) := Measure.dirac ⟨η, hη⟩

/-- Definitional formula for `diracMixingMeasure`. -/
theorem diracMixingMeasure_def (η : ℝ) (hη : 0 < η) :
    diracMixingMeasure η hη = Measure.dirac ⟨η, hη⟩ := by rfl

/-- `diracMixingMeasure η hη` is a probability measure on `(0, ∞)`. -/
scoped instance instIsProbabilityMeasureDiracMixingMeasure (η : ℝ) (hη : 0 < η) :
    IsProbabilityMeasure (diracMixingMeasure η hη) := by rw [diracMixingMeasure_def]; infer_instance

/-- Closed-form generalized Cauchy covariance kernel obtained from `diracMixingMeasure η hη`. -/
theorem nonstationaryKernel_diracMixingMeasure (L : LinearNetwork) {a b : L.Point → ℝ}
    {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) :
    nonstationaryKernel L a b (diracMixingMeasure η hη) s t =
      Real.sqrt (b s * b t / scaleAvg a s t) *
        (1 + η * L.resistanceMetric s t / scaleAvg a s t) ^ (-(1 / 2 : ℝ)) := by
  have hα := scaleAvg_pos has hat; have hd := L.resistanceMetric_nonneg s t
  have h1 : 0 < 1 + η * L.resistanceMetric s t / scaleAvg a s t := by positivity
  rw [nonstationaryKernel_def, diracMixingMeasure_def, integral_dirac]; dsimp only
  rw [show scaleAvg a s t + L.resistanceMetric s t * η =
      scaleAvg a s t * (1 + η * L.resistanceMetric s t / scaleAvg a s t) by field_simp [hα.ne'],
    Real.sqrt_mul hα.le, Real.sqrt_div (mul_nonneg hbs hbt), Real.rpow_neg h1.le,
    ← Real.sqrt_eq_rpow, div_mul_eq_div_div, div_eq_mul_inv]

private lemma isProbabilityMeasure_withDensity_comap (ρ : ℝ → ℝ)
    (hnn : ∀ w : ℝ, 0 < w → 0 ≤ ρ w) (hint : IntegrableOn ρ (Set.Ioi 0))
    (hone : ∫ w in Set.Ioi (0 : ℝ), ρ w = 1) :
    IsProbabilityMeasure
      ((Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
        (fun w ↦ ENNReal.ofReal (ρ w.1))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Ioi (fun w : ℝ ↦ ENNReal.ofReal (ρ w))]
  have hae : ∀ᵐ w : ℝ ∂volume.restrict (Set.Ioi 0), 0 ≤ ρ w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw; exact hnn w hw
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, hone, ENNReal.ofReal_one]

private lemma isFiniteMeasure_withDensity_comap_of_nonpos (ρ : ℝ → ℝ)
    (hnp : ∀ w : Set.Ioi (0 : ℝ), ρ w.1 ≤ 0) :
    IsFiniteMeasure
      ((Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
        (fun w ↦ ENNReal.ofReal (ρ w.1))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_congr fun w ↦ ENNReal.ofReal_eq_zero.mpr (hnp w), lintegral_zero]
  exact ENNReal.zero_lt_top

private lemma integral_withDensity_comap (ρ : ℝ → ℝ)
    (hm : Measurable (fun w : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (ρ w.1)))
    (hnn : ∀ w : ℝ, 0 < w → 0 ≤ ρ w) (f : ℝ → ℝ) :
    ∫ w : Set.Ioi (0 : ℝ), f w.1
      ∂((Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
        (fun w ↦ ENNReal.ofReal (ρ w.1))) = ∫ w in Set.Ioi (0 : ℝ), f w * ρ w := by
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun w : Set.Ioi (0 : ℝ) ↦ (ENNReal.ofReal (ρ w.1)).toReal • f w.1) =
      fun w ↦ f w.1 * ρ w.1 from funext fun w ↦ by
      rw [ENNReal.toReal_ofReal (hnn w.1 w.2), smul_eq_mul, mul_comm],
    integral_subtype_comap measurableSet_Ioi (fun w : ℝ ↦ f w * ρ w)]

/-- Exponential mixing measure on `(0, ∞)` with density `w ↦ η⁻¹ * exp (-w / η)`. -/
def expMixingMeasure (η : ℝ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
    (fun w ↦ ENNReal.ofReal (η⁻¹ * Real.exp (-w.1 / η)))

/-- Definitional formula for `expMixingMeasure`. -/
theorem expMixingMeasure_def (η : ℝ) : expMixingMeasure η =
    (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
      (fun w ↦ ENNReal.ofReal (η⁻¹ * Real.exp (-w.1 / η))) := by rfl

/-- For `η > 0`, `expMixingMeasure η` is a probability measure on `(0, ∞)`. -/
theorem isProbabilityMeasure_expMixingMeasure {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (expMixingMeasure η) := by
  rw [expMixingMeasure_def]
  have heq : (fun w : ℝ ↦ η⁻¹ * Real.exp (-w / η)) = fun w ↦ η⁻¹ * Real.exp (-η⁻¹ * w) := by
    ext w; rw [neg_div, div_eq_inv_mul, neg_mul]
  refine isProbabilityMeasure_withDensity_comap (fun w ↦ η⁻¹ * Real.exp (-w / η))
    (fun _ _ ↦ by positivity)
    (by rw [heq]; exact (integrableOn_exp_mul_Ioi (a := -η⁻¹) (by simp [hη]) 0).const_mul η⁻¹) ?_
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (by simp [hη]) 0]; simp [hη.ne']

/-- `expMixingMeasure η` is a finite measure on `(0, ∞)` for every `η : ℝ`. -/
scoped instance instIsFiniteMeasureExpMixingMeasure (η : ℝ) :
    IsFiniteMeasure (expMixingMeasure η) := by
  rcases lt_or_ge 0 η with hη | hη
  · let _ := isProbabilityMeasure_expMixingMeasure hη; infer_instance
  · rw [expMixingMeasure_def]
    exact isFiniteMeasure_withDensity_comap_of_nonpos (fun w ↦ η⁻¹ * Real.exp (-w / η))
      fun _ ↦ mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hη) (Real.exp_pos _).le

/-- Off-diagonal closed form of `nonstationaryKernel` under `expMixingMeasure η` (`η > 0`). -/
theorem nonstationaryKernel_expMixingMeasure_of_ne (L : LinearNetwork) {a b : L.Point → ℝ}
    {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) (hst : s ≠ t) :
    nonstationaryKernel L a b (expMixingMeasure η) s t =
      Real.sqrt (Real.pi * b s * b t / (η * L.resistanceMetric s t)) *
        Real.exp (scaleAvg a s t / (η * L.resistanceMetric s t)) *
        TauCeti.Real.erfc (Real.sqrt (scaleAvg a s t / (η * L.resistanceMetric s t))) := by
  have hd := L.resistanceMetric_pos_of_ne hst
  rw [nonstationaryKernel_of_ne L a (expMixingMeasure η) hbs hbt hst, genStieltjesHalf_def,
    expMixingMeasure_def, integral_withDensity_comap (fun w ↦ η⁻¹ * Real.exp (-w / η)) (by fun_prop)
      (fun _ _ ↦ by positivity)
      (fun w : ℝ ↦ (Real.sqrt (scaleAvg a s t / L.resistanceMetric s t + w))⁻¹),
    integral_Ioi_inv_sqrt_add_mul_exp hη (div_pos (scaleAvg_pos has hat) hd),
    div_div, mul_comm (L.resistanceMetric s t) η, ← mul_assoc, ← mul_assoc,
    ← Real.sqrt_mul (div_nonneg (mul_nonneg hbs hbt) hd.le),
    show (b s * b t / L.resistanceMetric s t) * (Real.pi / η) =
      Real.pi * b s * b t / (η * L.resistanceMetric s t) by ring]

/-- Piecewise closed-form representation of `nonstationaryKernel` under `expMixingMeasure η`. -/
theorem nonstationaryKernel_expMixingMeasure (L : LinearNetwork) {a b : L.Point → ℝ}
    {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) :
    nonstationaryKernel L a b (expMixingMeasure η) s t =
      @ite ℝ (s = t) (Classical.propDecidable (s = t)) (b s / Real.sqrt (a s))
        (Real.sqrt (Real.pi * b s * b t / (η * L.resistanceMetric s t)) *
          Real.exp (scaleAvg a s t / (η * L.resistanceMetric s t)) *
          TauCeti.Real.erfc (Real.sqrt (scaleAvg a s t / (η * L.resistanceMetric s t)))) := by
  split_ifs with hst
  · subst hst; let _ := isProbabilityMeasure_expMixingMeasure hη
    rw [nonstationaryKernel_diag L a (expMixingMeasure η) hbs, probReal_univ, mul_one]
  · exact nonstationaryKernel_expMixingMeasure_of_ne L hη has hat hbs hbt hst

/-- Scaled `Beta'(1/2, 1/2)` mixing measure on `(0, ∞)`. -/
def betaPrimeMixingMeasure (η : ℝ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
    (fun w ↦ ENNReal.ofReal (Real.sqrt η / Real.pi * w.1 ^ (-(1 / 2 : ℝ)) * (η + w.1)⁻¹))

/-- Definitional formula for `betaPrimeMixingMeasure`. -/
theorem betaPrimeMixingMeasure_def (η : ℝ) : betaPrimeMixingMeasure η =
    (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (volume : Measure ℝ)).withDensity
      (fun w ↦ ENNReal.ofReal (Real.sqrt η / Real.pi * w.1 ^ (-(1 / 2 : ℝ)) * (η + w.1)⁻¹)) := by
  rfl

/-- For `η > 0`, `betaPrimeMixingMeasure η` is a probability measure on `(0, ∞)`. -/
theorem isProbabilityMeasure_betaPrimeMixingMeasure {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (betaPrimeMixingMeasure η) := by
  rw [betaPrimeMixingMeasure_def]
  exact isProbabilityMeasure_withDensity_comap
    (fun w ↦ Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹)
    (fun _ hw ↦ by positivity) (integrableOn_Ioi_sqrt_div_pi_mul_inv_add hη)
    (integral_Ioi_sqrt_div_pi_mul_inv_add_eq_one hη)

/-- `betaPrimeMixingMeasure η` is a finite measure on `(0, ∞)` for every `η : ℝ`. -/
scoped instance instIsFiniteMeasureBetaPrimeMixingMeasure (η : ℝ) :
    IsFiniteMeasure (betaPrimeMixingMeasure η) := by
  rcases lt_or_ge 0 η with hη | hη
  · let _ := isProbabilityMeasure_betaPrimeMixingMeasure hη; infer_instance
  · rw [betaPrimeMixingMeasure_def]
    refine isFiniteMeasure_withDensity_comap_of_nonpos
      (fun w ↦ Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹) fun w ↦ ?_
    rw [Real.sqrt_eq_zero_of_nonpos hη, zero_div, zero_mul, zero_mul]

/-- Pushing `betaPrimeMixingMeasure η` (`η > 0`) forward from `(0, ∞)` to `ℝ` recovers the
rescaled `Beta'(1/2, 1/2)` probability measure `(betaPrimeMeasure (1/2) (1/2)).map (η * ·)`. -/
theorem map_subtype_val_betaPrimeMixingMeasure {η : ℝ} (hη : 0 < η) :
    (betaPrimeMixingMeasure η).map Subtype.val =
      (TauCeti.Probability.betaPrimeMeasure (1 / 2) (1 / 2)).map (η * ·) := by
  rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
    show (η * · : ℝ → ℝ) = fun x ↦ 0 + η * x by ext x; simp,
    TauCeti.Probability.map_affine_withDensity_volume _ hη.ne']
  refine Measure.ext fun S hS ↦ ?_
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' (Subtype.val ⁻¹' S) = Set.Ioi 0 ∩ S := by
    ext x; simp [and_comm]
  rw [Measure.map_apply measurable_subtype_coe hS, betaPrimeMixingMeasure_def,
    withDensity_apply _ (measurable_subtype_coe hS),
    setLIntegral_subtype measurableSet_Ioi (Subtype.val ⁻¹' S)
      (fun w : ℝ ↦ ENNReal.ofReal (Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹)),
    himg, ← Measure.restrict_restrict measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, withDensity_apply _ hS]
  refine setLIntegral_congr_fun hS fun w _ ↦ ?_
  rw [TauCeti.Probability.affineDensity_apply, TauCeti.Probability.betaPrimePDF_eq_ofReal,
    sub_zero, abs_of_pos hη]
  by_cases hw : 0 < w
  · rw [Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (by positivity),
      betaPrimePDFReal_one_half_scaled hη hw]
  · rw [Set.indicator_of_notMem hw, TauCeti.Probability.betaPrimePDFReal_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hw) hη.le), ENNReal.ofReal_zero, mul_zero]

/-- Off-diagonal closed form of `nonstationaryKernel` under `betaPrimeMixingMeasure η` (`η > 0`)
expressed via `hypergHalfAnalytic`. -/
theorem nonstationaryKernel_betaPrimeMixingMeasure_of_ne (L : LinearNetwork) {a b : L.Point → ℝ}
    {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) (hst : s ≠ t) :
    nonstationaryKernel L a b (betaPrimeMixingMeasure η) s t =
      (2 / Real.pi) * Real.sqrt (b s * b t / (η * L.resistanceMetric s t)) *
        hypergHalfAnalytic (1 - scaleAvg a s t / (η * L.resistanceMetric s t)) := by
  have hd := L.resistanceMetric_pos_of_ne hst
  rw [nonstationaryKernel_of_ne L a (betaPrimeMixingMeasure η) hbs hbt hst, genStieltjesHalf_def,
    betaPrimeMixingMeasure_def,
    integral_withDensity_comap (fun w ↦ Real.sqrt η / Real.pi * w ^ (-(1 / 2 : ℝ)) * (η + w)⁻¹)
      (by fun_prop) (fun _ hw ↦ by positivity)
      (fun w : ℝ ↦ (Real.sqrt (scaleAvg a s t / L.resistanceMetric s t + w))⁻¹),
    integral_Ioi_inv_sqrt_add_mul_betaPrime hη (div_pos (scaleAvg_pos has hat) hd),
    div_div, mul_comm (L.resistanceMetric s t) η, ← mul_assoc,
    show Real.sqrt (b s * b t / L.resistanceMetric s t) * (2 / (Real.pi * Real.sqrt η)) =
      (2 / Real.pi) * (Real.sqrt (b s * b t / L.resistanceMetric s t) / Real.sqrt η) by ring,
    ← Real.sqrt_div (div_nonneg (mul_nonneg hbs hbt) hd.le), div_div,
    mul_comm (L.resistanceMetric s t) η]

/-- Piecewise closed-form representation of `nonstationaryKernel` under
`betaPrimeMixingMeasure η`. -/
theorem nonstationaryKernel_betaPrimeMixingMeasure (L : LinearNetwork) {a b : L.Point → ℝ}
    {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) :
    nonstationaryKernel L a b (betaPrimeMixingMeasure η) s t =
      @ite ℝ (s = t) (Classical.propDecidable (s = t)) (b s / Real.sqrt (a s))
        ((2 / Real.pi) * Real.sqrt (b s * b t / (η * L.resistanceMetric s t)) *
          hypergHalfAnalytic (1 - scaleAvg a s t / (η * L.resistanceMetric s t))) := by
  split_ifs with hst
  · subst hst; let _ := isProbabilityMeasure_betaPrimeMixingMeasure hη
    rw [nonstationaryKernel_diag L a (betaPrimeMixingMeasure η) hbs, probReal_univ, mul_one]
  · exact nonstationaryKernel_betaPrimeMixingMeasure_of_ne L hη has hat hbs hbt hst

/-- On `|1 - α(s, t) / (η d_R(s, t))| < 1` (`s ≠ t`), the `betaPrimeMixingMeasure η` kernel agrees
with Mathlib's `ordinaryHypergeometric 1 (1 / 2) (3 / 2)`. -/
theorem nonstationaryKernel_betaPrimeMixingMeasure_ordinaryHypergeometric (L : LinearNetwork)
    {a b : L.Point → ℝ} {η : ℝ} (hη : 0 < η) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (hbs : 0 ≤ b s) (hbt : 0 ≤ b t) (hst : s ≠ t)
    (hz : |1 - scaleAvg a s t / (η * L.resistanceMetric s t)| < 1) :
    nonstationaryKernel L a b (betaPrimeMixingMeasure η) s t =
      (2 / Real.pi) * Real.sqrt (b s * b t / (η * L.resistanceMetric s t)) *
        ordinaryHypergeometric (1 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
          (1 - scaleAvg a s t / (η * L.resistanceMetric s t)) := by
  rw [nonstationaryKernel_betaPrimeMixingMeasure_of_ne L hη has hat hbs hbt hst,
    hypergHalfAnalytic_eq_ordinaryHypergeometric hz]

/-! ### 3. Marginal Variance Parameterization, Exponential Profiles, and LGCP Intensity -/

/-- Marginal-variance reparameterization `b(s) = c(s) * √a(s)` matching prescribed variance `c`. -/
def varianceParam {α : Type*} (a c : α → ℝ) (s : α) : ℝ := c s * Real.sqrt (a s)

/-- Definitional formula for `varianceParam`. -/
theorem varianceParam_def {α : Type*} (a c : α → ℝ) :
    varianceParam a c = fun s ↦ c s * Real.sqrt (a s) := by rfl

@[simp, grind =]
theorem varianceParam_apply {α : Type*} (a c : α → ℝ) (s : α) :
    varianceParam a c s = c s * Real.sqrt (a s) := by rfl

/-- Strict positivity of `varianceParam a c s` when `0 < a s` and `0 < c s`. -/
theorem varianceParam_pos {α : Type*} {a c : α → ℝ} {s : α} (ha : 0 < a s) (hc : 0 < c s) :
    0 < varianceParam a c s := by rw [varianceParam_apply]; exact mul_pos hc (Real.sqrt_pos.mpr ha)

/-- Nonnegativity of `varianceParam a c s` when `0 ≤ c s`. -/
theorem varianceParam_nonneg {α : Type*} {a c : α → ℝ} {s : α} (hc : 0 ≤ c s) :
    0 ≤ varianceParam a c s := by rw [varianceParam_apply]; exact mul_nonneg hc (Real.sqrt_nonneg _)

/-- Under any probability measure `F` on `(0, ∞)` and `0 < a s`, `0 ≤ c s`, the marginal variance
`nonstationaryKernel L a (varianceParam a c) F s s` equals `c s`. -/
theorem nonstationaryKernel_diag_varianceParam (L : LinearNetwork) {a c : L.Point → ℝ}
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] {s : L.Point}
    (ha : 0 < a s) (hc : 0 ≤ c s) :
    nonstationaryKernel L a (varianceParam a c) F s s = c s := by
  rw [nonstationaryKernel_diag L a F (varianceParam_nonneg hc), varianceParam_apply,
    probReal_univ, mul_one, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr ha).ne']

private lemma exp_decay_le (L : LinearNetwork) {M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 < τ)
    (sStar s : L.Point) : M * Real.exp (-L.resistanceMetric s sStar / τ) ≤ M :=
  mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L.resistanceMetric_nonneg s sStar)) hτ.le))

private lemma exp_decay_eq_max_iff (L : LinearNetwork) {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ)
    (sStar s : L.Point) : M * Real.exp (-L.resistanceMetric s sStar / τ) = M ↔ s = sStar := by
  rw [show (M * Real.exp (-L.resistanceMetric s sStar / τ) = M) ↔
      Real.exp (-L.resistanceMetric s sStar / τ) = 1 from
    ⟨fun h ↦ mul_left_cancel₀ hM.ne' (h.trans (mul_one M).symm), fun h ↦ by rw [h, mul_one]⟩,
    Real.exp_eq_one_iff, div_eq_zero_iff, neg_eq_zero]
  simp [hτ.ne', L.resistanceMetric_eq_zero_iff]

/-- Exponentially decaying range parameter `a(s) = 2500 * exp (-d_R(s, s*) / 100)` on `L`. -/
def illustrationRange (L : LinearNetwork) (sStar s : L.Point) : ℝ :=
  2500 * Real.exp (-L.resistanceMetric s sStar / 100)

/-- Definitional formula for `illustrationRange`. -/
theorem illustrationRange_def (L : LinearNetwork) (sStar s : L.Point) :
    illustrationRange L sStar s = 2500 * Real.exp (-L.resistanceMetric s sStar / 100) := by rfl

@[simp, grind =]
theorem illustrationRange_self (L : LinearNetwork) (sStar : L.Point) :
    illustrationRange L sStar sStar = 2500 := by
  rw [illustrationRange_def, L.resistanceMetric_self]; norm_num

/-- `illustrationRange L sStar s` is strictly positive everywhere on `L`. -/
theorem illustrationRange_pos (L : LinearNetwork) (sStar s : L.Point) :
    0 < illustrationRange L sStar s := by rw [illustrationRange_def]; positivity

/-- `illustrationRange L sStar s` is bounded above by `2500`. -/
theorem illustrationRange_le (L : LinearNetwork) (sStar s : L.Point) :
    illustrationRange L sStar s ≤ 2500 := exp_decay_le L (by norm_num) (by norm_num) sStar s

/-- `illustrationRange L sStar` attains its maximum `2500` uniquely at `s = sStar`. -/
theorem illustrationRange_eq_max_iff (L : LinearNetwork) (sStar s : L.Point) :
    illustrationRange L sStar s = 2500 ↔ s = sStar :=
  exp_decay_eq_max_iff L (by norm_num) (by norm_num) sStar s

/-- Exponentially decaying marginal variance `c(s) = 2 * exp (-d_R(s, s*) / 1000)` on `L`. -/
def illustrationVariance (L : LinearNetwork) (sStar s : L.Point) : ℝ :=
  2 * Real.exp (-L.resistanceMetric s sStar / 1000)

/-- Definitional formula for `illustrationVariance`. -/
theorem illustrationVariance_def (L : LinearNetwork) (sStar s : L.Point) :
    illustrationVariance L sStar s = 2 * Real.exp (-L.resistanceMetric s sStar / 1000) := by rfl

@[simp, grind =]
theorem illustrationVariance_self (L : LinearNetwork) (sStar : L.Point) :
    illustrationVariance L sStar sStar = 2 := by
  rw [illustrationVariance_def, L.resistanceMetric_self]; norm_num

/-- `illustrationVariance L sStar s` is strictly positive everywhere on `L`. -/
theorem illustrationVariance_pos (L : LinearNetwork) (sStar s : L.Point) :
    0 < illustrationVariance L sStar s := by rw [illustrationVariance_def]; positivity

/-- `illustrationVariance L sStar s` is bounded above by `2`. -/
theorem illustrationVariance_le (L : LinearNetwork) (sStar s : L.Point) :
    illustrationVariance L sStar s ≤ 2 := exp_decay_le L (by norm_num) (by norm_num) sStar s

/-- `illustrationVariance L sStar` attains its maximum `2` uniquely at `s = sStar`. -/
theorem illustrationVariance_eq_max_iff (L : LinearNetwork) (sStar s : L.Point) :
    illustrationVariance L sStar s = 2 ↔ s = sStar :=
  exp_decay_eq_max_iff L (by norm_num) (by norm_num) sStar s

/-- Concrete Cauchy covariance kernel (`η = 1`) built from `illustrationRange` and
`illustrationVariance`. -/
def illustrationKernel (L : LinearNetwork) (sStar : L.Point) : L.Point → L.Point → ℝ :=
  nonstationaryKernel L (illustrationRange L sStar)
    (varianceParam (illustrationRange L sStar) (illustrationVariance L sStar))
    (diracMixingMeasure 1 one_pos)

/-- Definitional formula for `illustrationKernel`. -/
theorem illustrationKernel_def (L : LinearNetwork) (sStar : L.Point) :
    illustrationKernel L sStar = nonstationaryKernel L (illustrationRange L sStar)
      (varianceParam (illustrationRange L sStar) (illustrationVariance L sStar))
      (diracMixingMeasure 1 one_pos) := by rfl

/-- `illustrationKernel L sStar` is positive semidefinite on `L.Point`. -/
theorem posSemidef_illustrationKernel (L : LinearNetwork) (sStar : L.Point) :
    Matrix.PosSemidef (illustrationKernel L sStar) :=
  posSemidef_nonstationaryKernel L (illustrationRange_pos L sStar)
    (fun s ↦ varianceParam_pos (illustrationRange_pos L sStar s)
      (illustrationVariance_pos L sStar s)) (diracMixingMeasure 1 one_pos)

@[simp, grind =]
theorem illustrationKernel_diag (L : LinearNetwork) (sStar s : L.Point) :
    illustrationKernel L sStar s s = illustrationVariance L sStar s :=
  nonstationaryKernel_diag_varianceParam L (diracMixingMeasure 1 one_pos)
    (illustrationRange_pos L sStar s) (illustrationVariance_pos L sStar s).le

/-- Local isotropic Cauchy correlation curve `d ↦ √a₀ / √(a₀ + d)`. -/
def localCorrCurve (a₀ d : ℝ) : ℝ := Real.sqrt a₀ / Real.sqrt (a₀ + d)

/-- Definitional formula for `localCorrCurve`. -/
theorem localCorrCurve_def (a₀ d : ℝ) :
    localCorrCurve a₀ d = Real.sqrt a₀ / Real.sqrt (a₀ + d) := by rfl

@[simp, grind =]
theorem localCorrCurve_zero {a₀ : ℝ} (ha₀ : 0 < a₀) : localCorrCurve a₀ 0 = 1 := by
  rw [localCorrCurve_def, add_zero, div_self (Real.sqrt_pos.mpr ha₀).ne']

/-- For fixed `a₀ > 0`, `localCorrCurve a₀` is strictly decreasing in `d ∈ [0, ∞)`. -/
theorem strictAntiOn_localCorrCurve {a₀ : ℝ} (ha₀ : 0 < a₀) :
    StrictAntiOn (localCorrCurve a₀) (Set.Ici 0) := fun d₁ (hd₁ : 0 ≤ d₁) d₂ _ hdlt ↦ by
  rw [localCorrCurve_def, localCorrCurve_def]
  exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr ha₀) (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_lt_sqrt (by linarith) (by linarith))

/-- For fixed positive distance `d > 0`, `a₀ ↦ localCorrCurve a₀ d` is strictly increasing on
`(0, ∞)` (larger `a₀` yields slower spatial correlation decay). -/
theorem strictMonoOn_localCorrCurve_left {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun a₀ ↦ localCorrCurve a₀ d) (Set.Ioi 0) :=
  fun a₁ (ha₁ : 0 < a₁) a₂ (ha₂ : 0 < a₂) halt ↦ by
  dsimp only; refine lt_of_pow_lt_pow_left₀ 2 (by rw [localCorrCurve_def]; positivity) ?_
  rw [localCorrCurve_def, localCorrCurve_def, div_pow, div_pow, Real.sq_sqrt ha₁.le,
    Real.sq_sqrt ha₂.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Log-Gaussian Cox process random intensity `Λ(s) = (2 / 1000) * exp(X(s))`. -/
def lgcpIntensity {α Ω : Type*} (X : α → Ω → ℝ) (s : α) (ω : Ω) : ℝ :=
  (2 / 1000 : ℝ) * Real.exp (X s ω)

/-- Definitional formula for `lgcpIntensity`. -/
theorem lgcpIntensity_def {α Ω : Type*} (X : α → Ω → ℝ) (s : α) (ω : Ω) :
    lgcpIntensity X s ω = (2 / 1000 : ℝ) * Real.exp (X s ω) := by rfl

/-- `lgcpIntensity X s ω` is strictly positive for every location `s` and sample `ω`. -/
theorem lgcpIntensity_pos {α Ω : Type*} (X : α → Ω → ℝ) (s : α) (ω : Ω) :
    0 < lgcpIntensity X s ω := by rw [lgcpIntensity_def]; positivity

/-- Measurability of `lgcpIntensity X s` on `Ω` whenever `X s` is measurable. -/
theorem measurable_lgcpIntensity {α Ω : Type*} [MeasurableSpace Ω] {X : α → Ω → ℝ} {s : α}
    (hX : Measurable (X s)) : Measurable (lgcpIntensity X s) :=
  measurable_const.mul (Real.measurable_exp.comp hX)

end Papers.arxiv_2602_15328
end
