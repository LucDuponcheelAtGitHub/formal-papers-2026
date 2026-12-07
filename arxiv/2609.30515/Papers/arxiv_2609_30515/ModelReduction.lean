module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_30515.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Model Reduction and Traveling Pulse Setup

Formalizes the dimensional total-population balance, non-dimensionalization, disease-free
linearization, traveling pulse ODE reduction, mass conservation and total proportion bounds,
monotonicity and derivative bounds for the moving-frame growth rate `g₁`, and the marginal
stability speed lower bound for the eco-evolutionary SIR model (`arXiv:2609.30515v1`,
Sections 1.1–1.2 and 2). All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2609_30515.hasDerivAt_dimTotalPop_of_isDimSIRSolution`:
  Total dimensional population balance ODE via Fubini cancellation of cross-immunity integrals.
* `Papers.arxiv_2609_30515.isNonDimSIRSolution_of_isDimSIRSolution`:
  Non-dimensionalization showing kernel normalization, `S + I + R = 1`, and PDE reduction.
* `Papers.arxiv_2609_30515.hasDerivAt_nondimIOperator_at_dfe`,
  `Papers.arxiv_2609_30515.linearizedMode_growth_iff`:
  Linearization around `(S, i, r) = (1, 0, 0)` and dispersion threshold `R₀ > 1`.
* `Papers.arxiv_2609_30515.isTravelingPulse_of_isNonDimSIRSolution`:
  Reduction of traveling-wave solutions to the moving-frame ODE system.
* `Papers.arxiv_2609_30515.travelingPulse_mass_conservation`,
  `Papers.arxiv_2609_30515.travelingPulse_tot_prop_bounds`:
  Mass conservation `S_e + I_e + R_e = 1` and total proportion bounds.
* `Papers.arxiv_2609_30515.hasDerivAt_pulseG1`,
  `Papers.arxiv_2609_30515.existsUnique_pulseG1_eq_zero`,
  `Papers.arxiv_2609_30515.pulseG1_deriv_zero_bounds`:
  Differentiability, asymptotic limits, strict monotonicity, unique root, and `g₁'(0)` bounds.
* `Papers.arxiv_2609_30515.exists_neg_root_leading_iff`,
  `Papers.arxiv_2609_30515.strictAntiOn_asySpeed`:
  Asymptotic characteristic quadratics, speed lower bound `c ≥ ε c₀`, and antitonicity in `I_e`.
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Convolution Fubini Helpers -/

private noncomputable def kernelTriIntegrand (K f g : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ K (p.1 - p.2) * f p.1 * g p.2

private lemma integrable_kernelTriIntegrand {K f g : ℝ → ℝ}
    (h_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    Integrable (kernelTriIntegrand K f g) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (integrable_indicator_iff (measurableSet_le measurable_snd measurable_fst)).mpr h_int

private lemma integral_kernelTriIntegrand_right (K f g : ℝ → ℝ) (x : ℝ) :
    (∫ y, kernelTriIntegrand K f g (x, y)) = f x * ∫ y in Set.Iic x, K (x - y) * g y := by
  have hfun : (fun y ↦ kernelTriIntegrand K f g (x, y)) =
      (Set.Iic x).indicator (fun y ↦ f x * (K (x - y) * g y)) := by
    ext y; simp only [kernelTriIntegrand, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
    split_ifs <;> ring
  rw [hfun, integral_indicator measurableSet_Iic, integral_const_mul]

private lemma integral_kernelTriIntegrand_left (K f g : ℝ → ℝ) (y : ℝ) :
    (∫ x, kernelTriIntegrand K f g (x, y)) = g y * ∫ x in Set.Ici y, K (x - y) * f x := by
  have hfun : (fun x ↦ kernelTriIntegrand K f g (x, y)) =
      (Set.Ici y).indicator (fun x ↦ g y * (K (x - y) * f x)) := by
    ext x; simp only [kernelTriIntegrand, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici]
    split_ifs <;> ring
  rw [hfun, integral_indicator measurableSet_Ici, integral_const_mul]

/-- Integrability of the `Set.Iic` convolution term from integrability on `{p | p.2 ≤ p.1}`. -/
theorem integrable_mul_setIntegral_Iic_of_integrableOn {K f g : ℝ → ℝ}
    (h_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    Integrable (fun x ↦ f x * ∫ y in Set.Iic x, K (x - y) * g y) :=
  (integrable_kernelTriIntegrand h_int).integral_prod_left.congr
    (Filter.Eventually.of_forall (integral_kernelTriIntegrand_right K f g))

/-- Integrability of the `Set.Ici` convolution term from integrability on `{p | p.2 ≤ p.1}`. -/
theorem integrable_mul_setIntegral_Ici_of_integrableOn {K f g : ℝ → ℝ}
    (h_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    Integrable (fun y ↦ g y * ∫ x in Set.Ici y, K (x - y) * f x) :=
  (integrable_kernelTriIntegrand h_int).integral_prod_right.congr
    (Filter.Eventually.of_forall (integral_kernelTriIntegrand_left K f g))

/-- Fubini identity exchanging the `Set.Iic` and `Set.Ici` cross-immunity integrals. -/
theorem integral_mul_setIntegral_Iic_eq_integral_mul_setIntegral_Ici {K f g : ℝ → ℝ}
    (h_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    (∫ x, f x * ∫ y in Set.Iic x, K (x - y) * g y) =
      ∫ y, g y * ∫ x in Set.Ici y, K (x - y) * f x := by
  have hprod := integrable_kernelTriIntegrand h_int
  calc (∫ x, f x * ∫ y in Set.Iic x, K (x - y) * g y)
      = ∫ x, ∫ y, kernelTriIntegrand K f g (x, y) := integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ (integral_kernelTriIntegrand_right K f g x).symm)
    _ = ∫ y, ∫ x, kernelTriIntegrand K f g (x, y) :=
        (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)
    _ = ∫ y, g y * ∫ x in Set.Ici y, K (x - y) * f x :=
        integral_congr_ae (Filter.Eventually.of_forall (integral_kernelTriIntegrand_left K f g))

/-- Integrability on `{p | p.2 ≤ p.1}` for bounded measurable kernels and integrable factors. -/
theorem integrableOn_kernel_mul_le {K f g : ℝ → ℝ} {C : ℝ} (hK_meas : Measurable K)
    (hK_bdd : ∀ z, ‖K z‖ ≤ C) (hf : Integrable f) (hg : Integrable g) :
    IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2) {p : ℝ × ℝ | p.2 ≤ p.1} := by
  have h_all : Integrable (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.1 * g p.2) := by
    rw [Measure.volume_eq_prod]
    refine ((hf.norm.mul_prod hg.norm).const_mul C).mono'
      ((((hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        (hf.mul_prod hg).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun p ↦ by simp [mul_assoc]))
      (Filter.Eventually.of_forall fun p ↦ by
        calc ‖K (p.1 - p.2) * f p.1 * g p.2‖ = ‖K (p.1 - p.2)‖ * (‖f p.1‖ * ‖g p.2‖) := by
              simp [norm_mul, mul_assoc]
          _ ≤ C * (‖f p.1‖ * ‖g p.2‖) := by gcongr; exact hK_bdd (p.1 - p.2))
  exact h_all.integrableOn

/-! ### Dimensional Total Population ODE -/

/-- Differentiating total infected density `I(t) = ∫ x, i(x, t)` under the integral sign. -/
theorem hasDerivAt_dimTotalInfected {i i_t : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 t) (hi_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ i x τ))
    (hi_int : Integrable (fun x ↦ i x t)) (hi_t_meas : AEStronglyMeasurable (fun x ↦ i_t x t))
    (hb_int : Integrable bound) (hb : ∀ᵐ x, ∀ τ ∈ s, ‖i_t x τ‖ ≤ bound x)
    (hdiff : ∀ᵐ x, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ i x τ') (i_t x τ) τ) :
    HasDerivAt (dimTotalInfected i) (∫ x, i_t x t) t := by
  simpa only [dimTotalInfected_def] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ x ↦ i x τ)
      (F' := fun τ x ↦ i_t x τ) hs hi_meas hi_int hi_t_meas hb hb_int hdiff).2

/-- Differentiating total recovered density `R(t) = ∫ x, r(x, t)` under the integral sign. -/
theorem hasDerivAt_dimTotalRecovered {r r_t : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 t) (hr_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ r x τ))
    (hr_int : Integrable (fun x ↦ r x t)) (hr_t_meas : AEStronglyMeasurable (fun x ↦ r_t x t))
    (hb_int : Integrable bound) (hb : ∀ᵐ x, ∀ τ ∈ s, ‖r_t x τ‖ ≤ bound x)
    (hdiff : ∀ᵐ x, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ r x τ') (r_t x τ) τ) :
    HasDerivAt (dimTotalRecovered r) (∫ x, r_t x t) t := by
  simpa only [dimTotalRecovered_def, dimTotalInfected_def] using
    hasDerivAt_dimTotalInfected hs hr_meas hr_int hr_t_meas hb_int hb hdiff

/-- Total dimensional population balance ODE:
`dN/dt = N(t) b(N(t)) - μ N(t) - ω I(t)` for solutions of the dimensional SIR PDE system. -/
theorem hasDerivAt_dimTotalPop_of_isDimSIRSolution
    {D μ ν ω : ℝ} {b β K : ℝ → ℝ} {S : ℝ → ℝ} {i r : ℝ → ℝ → ℝ}
    {S' : ℝ → ℝ} {i_t i_x i_xx r_t : ℝ → ℝ → ℝ}
    (hsol : IsDimSIRSolution D μ ν ω b β K S i r S' i_t i_x i_xx r_t)
    {t : ℝ} (hi_int : Integrable (fun x ↦ i x t)) (hr_int : Integrable (fun x ↦ r x t))
    (hr_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ r x τ))
    (hixx_int : Integrable (fun x ↦ i_xx x t))
    (hix_bot : Tendsto (fun x ↦ i_x x t) atBot (𝓝 0))
    (hix_top : Tendsto (fun x ↦ i_x x t) atTop (𝓝 0))
    (h_prod_int : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i p.1 t * r p.2 t)
      {p : ℝ × ℝ | p.2 ≤ p.1})
    {s : Set ℝ} (hs : s ∈ 𝓝 t) {bound_i bound_r : ℝ → ℝ}
    (hbi_int : Integrable bound_i) (hbr_int : Integrable bound_r)
    (hbi : ∀ᵐ x, ∀ τ ∈ s, ‖i_t x τ‖ ≤ bound_i x)
    (hbr : ∀ᵐ x, ∀ τ ∈ s, ‖r_t x τ‖ ≤ bound_r x) :
    HasDerivAt (dimTotalPop S i r)
      (dimTotalPop S i r t * b (dimTotalPop S i r t) - μ * dimTotalPop S i r t -
        ω * dimTotalInfected i t) t := by
  have hsol' := (isDimSIRSolution_iff D μ ν ω b β K S i r S' i_t i_x i_xx r_t).mp hsol
  let N := dimTotalPop S i r t
  have hi_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ i x τ) :=
    Filter.Eventually.of_forall fun τ ↦
      (continuous_iff_continuousAt.mpr fun x ↦
        ((hsol' τ).2.2 x).2.1.continuousAt).aestronglyMeasurable
  have hconv_i : Integrable (fun x ↦ i x t * ∫ y in Set.Iic x, K (x - y) * r y t) :=
    @integrable_mul_setIntegral_Iic_of_integrableOn K (fun x ↦ i x t) (fun y ↦ r y t) h_prod_int
  have hconv_r : Integrable (fun x ↦ r x t * ∫ y in Set.Ici x, K (y - x) * i y t) :=
    @integrable_mul_setIntegral_Ici_of_integrableOn K (fun x ↦ i x t) (fun y ↦ r y t) h_prod_int
  have hi_t_eq : (fun x ↦ i_t x t) = fun x ↦
      (D * i_xx x t + β N * (i x t * ∫ y in Set.Iic x, K (x - y) * r y t)) +
        (β N * S t - (μ + ν + ω)) * i x t := by ext x; rw [((hsol' t).2.2 x).2.2.2.2.1]; ring
  have hr_t_eq : (fun x ↦ r_t x t) = fun x ↦
      (-β N * (r x t * ∫ y in Set.Ici x, K (y - x) * i y t) + ν * i x t) - μ * r x t := by
    ext x; rw [((hsol' t).2.2 x).2.2.2.2.2]; ring
  have hi_t_int : Integrable (fun x ↦ i_t x t) := by
    rw [hi_t_eq]; exact ((hixx_int.const_mul D).add (hconv_i.const_mul (β N))).add
      (hi_int.const_mul (β N * S t - (μ + ν + ω)))
  have hr_t_int : Integrable (fun x ↦ r_t x t) := by
    rw [hr_t_eq]
    exact ((hconv_r.const_mul (-β N)).add (hi_int.const_mul ν)).sub (hr_int.const_mul μ)
  have hdI := hasDerivAt_dimTotalInfected hs hi_meas hi_int hi_t_int.aestronglyMeasurable
    hbi_int hbi (Filter.Eventually.of_forall fun x τ _ ↦ ((hsol' τ).2.2 x).1)
  have hdR := hasDerivAt_dimTotalRecovered hs hr_meas hr_int hr_t_int.aestronglyMeasurable
    hbr_int hbr (Filter.Eventually.of_forall fun x τ _ ↦ ((hsol' τ).2.2 x).2.2.2.1)
  have hdN : HasDerivAt (dimTotalPop S i r) (S' t + (∫ x, i_t x t) + ∫ x, r_t x t) t := by
    rw [show dimTotalPop S i r = fun τ ↦ S τ + dimTotalInfected i τ + dimTotalRecovered r τ from
      funext (dimTotalPop_apply S i r)]
    exact (((hsol' t).1).add hdI).add hdR
  have hixx_zero : ∫ x, i_xx x t = 0 := by
    simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto
      (fun x ↦ ((hsol' t).2.2 x).2.2.1) hixx_int hix_bot hix_top
  have hI_int : (∫ x, i_t x t) = β N * (∫ x, i x t * ∫ y in Set.Iic x, K (x - y) * r y t) +
      (β N * S t - (μ + ν + ω)) * dimTotalInfected i t := by
    rw [hi_t_eq, integral_add (by exact (hixx_int.const_mul D).add (hconv_i.const_mul (β N)))
        (by exact hi_int.const_mul _),
      integral_add (by exact hixx_int.const_mul D) (by exact hconv_i.const_mul (β N)),
      integral_const_mul, hixx_zero, mul_zero, zero_add, integral_const_mul,
      integral_const_mul, dimTotalInfected_apply]
  have hR_int : (∫ x, r_t x t) = -β N * (∫ x, r x t * ∫ y in Set.Ici x, K (y - x) * i y t) +
      ν * dimTotalInfected i t - μ * dimTotalRecovered r t := by
    rw [hr_t_eq, integral_sub (by exact (hconv_r.const_mul (-β N)).add (hi_int.const_mul ν))
        (by exact hr_int.const_mul μ),
      integral_add (by exact hconv_r.const_mul (-β N)) (by exact hi_int.const_mul ν),
      integral_const_mul, integral_const_mul, integral_const_mul,
      dimTotalInfected_apply, dimTotalRecovered_apply]
  have hsum : S' t + (∫ x, i_t x t) + ∫ x, r_t x t =
      N * b N - μ * N - ω * dimTotalInfected i t := by
    have hfub := @integral_mul_setIntegral_Iic_eq_integral_mul_setIntegral_Ici
      K (fun x ↦ i x t) (fun y ↦ r y t) h_prod_int
    dsimp only [N] at hI_int hR_int ⊢
    rw [(hsol' t).2.1, hI_int, hR_int, hfub, dimTotalPop_apply S i r t]; ring
  simpa only [hsum] using hdN

/-! ### Non-Dimensionalization -/

/-- Rescaling `K x = K_dim (x / a)` produces a normalized cross-immunity kernel. -/
theorem isNormalizedKernel_rescale {K_dim : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K_dim a) : IsNormalizedKernel (fun x ↦ K_dim (x / a)) := by
  have ha := hK.a_pos
  rw [isNormalizedKernel_iff, isCrossImmunityKernel_iff]
  refine ⟨fun z hz ↦ hK.eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz ha.le),
    fun z hz ↦ ⟨hK.pos_of_pos (div_pos hz ha), hK.le_one (z / a)⟩,
    fun x y hxy ↦ hK.monotone (div_le_div_of_nonneg_right hxy ha.le), zero_lt_one, ?_⟩
  have htend_div : Tendsto (fun z : ℝ ↦ z / a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [id_eq, zero_div] using
          ((continuousAt_id (x := (0 : ℝ))).div_const a).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0)),
        eventually_of_mem self_mem_nhdsWithin fun z hz ↦ div_pos hz ha⟩
  have hslope := (hK.tendsto_slope.comp htend_div).div_const a
  dsimp only [Function.comp_def] at hslope
  have heq : (fun z : ℝ ↦ (K_dim (z / a) / (z / a)) / a) = fun z : ℝ ↦ K_dim (z / a) / z := by
    ext z; by_cases hz : z = 0
    · simp [hz]
    · field_simp [ha.ne', hz]
  rw [heq, div_self ha.ne'] at hslope; exact hslope

/-- The non-dimensional parameters `m = μ / τ` and `w = ω / τ` satisfy `m + w = (μ + ω) / τ`. -/
theorem m_add_w_eq (μ ν ω : ℝ) :
    let τ := μ + ν + ω; μ / τ + ω / τ = (μ + ω) / τ := by intro τ; ring

/-- When `0 < μ + ω` and `0 < ν`, the non-dimensional sum `m + w` lies strictly in `(0, 1)`. -/
theorem m_add_w_mem_Ioo {μ ν ω : ℝ} (hμω : 0 < μ + ω) (hν : 0 < ν) :
    let τ := μ + ν + ω; 0 < μ / τ + ω / τ ∧ μ / τ + ω / τ < 1 := by
  intro τ; have hτ : 0 < τ := by dsimp [τ]; linarith
  rw [m_add_w_eq]; exact ⟨div_pos hμω hτ, (div_lt_one hτ).mpr (by dsimp [τ]; linarith)⟩

/-- Non-dimensionalizing `I` and `R` gives `S + I + R = 1` whenever `N > 0`. -/
theorem nondim_prop_sum_eq_one {a τ : ℝ} (ha : 0 < a) {S_dim : ℝ → ℝ}
    {i_dim r_dim : ℝ → ℝ → ℝ} (t : ℝ) (hN : dimTotalPop S_dim i_dim r_dim (t / τ) ≠ 0) :
    let N := fun s ↦ dimTotalPop S_dim i_dim r_dim (s / τ)
    let S := fun s ↦ S_dim (s / τ) / N s
    let i := fun x s ↦ i_dim (x / a) (s / τ) / (a * N s)
    let r := fun x s ↦ r_dim (x / a) (s / τ) / (a * N s)
    dimTotalInfected i t = dimTotalInfected i_dim (t / τ) / N t ∧
      dimTotalRecovered r t = dimTotalRecovered r_dim (t / τ) / N t ∧
      S t + dimTotalInfected i t + dimTotalRecovered r t = 1 := by
  intro N S i r
  have hI : dimTotalInfected i t = dimTotalInfected i_dim (t / τ) / N t := by
    rw [dimTotalInfected_apply, dimTotalInfected_apply,
      show (fun x ↦ i x t) = fun x ↦ (a * N t)⁻¹ * i_dim (x / a) (t / τ) from
        funext fun x ↦ by dsimp [i]; ring,
      integral_const_mul, Measure.integral_comp_div (fun y ↦ i_dim y (t / τ)) a,
      smul_eq_mul, abs_of_pos ha]
    field_simp [ha.ne', hN]
  have hR : dimTotalRecovered r t = dimTotalRecovered r_dim (t / τ) / N t := by
    rw [dimTotalRecovered_apply, dimTotalRecovered_apply,
      show (fun x ↦ r x t) = fun x ↦ (a * N t)⁻¹ * r_dim (x / a) (t / τ) from
        funext fun x ↦ by dsimp [r]; ring,
      integral_const_mul, Measure.integral_comp_div (fun y ↦ r_dim y (t / τ)) a,
      smul_eq_mul, abs_of_pos ha]
    field_simp [ha.ne', hN]
  refine ⟨hI, hR, ?_⟩
  rw [hI, hR]
  have hpop := dimTotalPop_apply S_dim i_dim r_dim (t / τ)
  calc S t + dimTotalInfected i_dim (t / τ) / N t + dimTotalRecovered r_dim (t / τ) / N t
      = (S_dim (t / τ) + dimTotalInfected i_dim (t / τ) +
          dimTotalRecovered r_dim (t / τ)) / N t := by dsimp [S]; ring
    _ = N t / N t := by rw [← hpop]
    _ = 1 := div_self hN

private lemma setIntegral_Iic_rescale {K_dim : ℝ → ℝ} {r_dim : ℝ → ℝ → ℝ}
    {a t_dim factor : ℝ} (ha : 0 < a) (hf : factor ≠ 0) (x : ℝ) :
    (∫ v in Set.Iic x, K_dim ((x - v) / a) * (r_dim (v / a) t_dim / (a * factor))) =
      factor⁻¹ * ∫ y in Set.Iic (x / a), K_dim (x / a - y) * r_dim y t_dim := by
  have h_ind : (∫ v in Set.Iic x, K_dim ((x - v) / a) * (r_dim (v / a) t_dim / (a * factor))) =
      (a * factor)⁻¹ * ∫ v, (Set.Iic (x / a)).indicator
        (fun y ↦ K_dim (x / a - y) * r_dim y t_dim) (v / a) := by
    rw [← integral_const_mul]; conv_lhs => rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Iic, div_le_div_iff_of_pos_right ha]
    split_ifs <;> [ (rw [show x / a - v / a = (x - v) / a by ring]; field_simp [ha.ne', hf]); simp]
  rw [h_ind, Measure.integral_comp_div, smul_eq_mul, abs_of_pos ha,
    integral_indicator measurableSet_Iic]
  field_simp [ha.ne', hf]

private lemma setIntegral_Ici_rescale {K_dim : ℝ → ℝ} {i_dim : ℝ → ℝ → ℝ}
    {a t_dim factor : ℝ} (ha : 0 < a) (hf : factor ≠ 0) (x : ℝ) :
    (∫ v in Set.Ici x, K_dim ((v - x) / a) * (i_dim (v / a) t_dim / (a * factor))) =
      factor⁻¹ * ∫ y in Set.Ici (x / a), K_dim (y - x / a) * i_dim y t_dim := by
  have h_ind : (∫ v in Set.Ici x, K_dim ((v - x) / a) * (i_dim (v / a) t_dim / (a * factor))) =
      (a * factor)⁻¹ * ∫ v, (Set.Ici (x / a)).indicator
        (fun y ↦ K_dim (y - x / a) * i_dim y t_dim) (v / a) := by
    rw [← integral_const_mul]; conv_lhs => rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ici, div_le_div_iff_of_pos_right ha]
    split_ifs <;> [ (rw [show v / a - x / a = (v - x) / a by ring]; field_simp [ha.ne', hf]); simp]
  rw [h_ind, Measure.integral_comp_div, smul_eq_mul, abs_of_pos ha,
    integral_indicator measurableSet_Ici]
  field_simp [ha.ne', hf]

/-- Non-dimensionalization theorem: rescaling time by `τ = μ + ν + ω`, antigenic space by `a`,
and dividing densities by `N(t)` transforms a dimensional SIR solution with logistic birth and
standard incidence into a non-dimensional SIR solution with normalized kernel and `S + I + R = 1`.
-/
theorem isNonDimSIRSolution_of_isDimSIRSolution
    {D μ ν ω b₀_dim Q β₀_dim a ε : ℝ} {K_dim : ℝ → ℝ}
    {S_dim : ℝ → ℝ} {i_dim r_dim : ℝ → ℝ → ℝ}
    {S_dim' : ℝ → ℝ} {i_dim_t i_dim_x i_dim_xx r_dim_t : ℝ → ℝ → ℝ}
    (hsol : IsDimSIRSolution D μ ν ω (logisticBirth b₀_dim Q) (stdIncidence β₀_dim) K_dim
      S_dim i_dim r_dim S_dim' i_dim_t i_dim_x i_dim_xx r_dim_t)
    (hK : IsCrossImmunityKernel K_dim a) (hτ : 0 < μ + ν + ω)
    (hN_pos : ∀ t_dim, 0 < dimTotalPop S_dim i_dim r_dim t_dim)
    (hN_deriv : ∀ t_dim, HasDerivAt (dimTotalPop S_dim i_dim r_dim)
      (dimTotalPop S_dim i_dim r_dim t_dim *
        logisticBirth b₀_dim Q (dimTotalPop S_dim i_dim r_dim t_dim) -
        μ * dimTotalPop S_dim i_dim r_dim t_dim -
        ω * dimTotalInfected i_dim t_dim) t_dim)
    (hε : ε ^ 2 = a ^ 2 * D / (μ + ν + ω)) :
    let τ := μ + ν + ω; let b₀ := b₀_dim / τ; let R₀ := β₀_dim / τ
    let m := μ / τ; let w := ω / τ; let K := fun x ↦ K_dim (x / a)
    let N := fun t ↦ dimTotalPop S_dim i_dim r_dim (t / τ)
    let S := fun t ↦ S_dim (t / τ) / N t
    let i := fun x t ↦ i_dim (x / a) (t / τ) / (a * N t)
    let r := fun x t ↦ r_dim (x / a) (t / τ) / (a * N t)
    let N' := fun t ↦ (N t * logisticBirth b₀_dim Q (N t) - μ * N t -
      ω * dimTotalInfected i_dim (t / τ)) / τ
    let S' := fun t ↦ (S_dim' (t / τ) / τ * N t - S_dim (t / τ) * N' t) / N t ^ 2
    let i_t := fun x t ↦ (i_dim_t (x / a) (t / τ) / τ * (a * N t) -
      i_dim (x / a) (t / τ) * (a * N' t)) / (a * N t) ^ 2
    let i_x := fun x t ↦ i_dim_x (x / a) (t / τ) / (a ^ 2 * N t)
    let i_xx := fun x t ↦ i_dim_xx (x / a) (t / τ) / (a ^ 3 * N t)
    let r_t := fun x t ↦ (r_dim_t (x / a) (t / τ) / τ * (a * N t) -
      r_dim (x / a) (t / τ) * (a * N' t)) / (a * N t) ^ 2
    IsNormalizedKernel K ∧
      (∀ t, S t + dimTotalInfected i t + dimTotalRecovered r t = 1) ∧
      IsNonDimSIRSolution ε R₀ m w (logisticBirth b₀ Q) K N S i r N' S' i_t i_x i_xx r_t := by
  intro τ b₀ R₀ m w K N S i r N' S' i_t i_x i_xx r_t
  have hsol' := (isDimSIRSolution_iff D μ ν ω (logisticBirth b₀_dim Q)
    (stdIncidence β₀_dim) K_dim S_dim i_dim r_dim S_dim' i_dim_t i_dim_x i_dim_xx r_dim_t).mp hsol
  have ha := hK.a_pos
  refine ⟨isNormalizedKernel_rescale hK,
    fun t ↦ (nondim_prop_sum_eq_one ha t (hN_pos (t / τ)).ne').2.2, ?_⟩
  rw [isNonDimSIRSolution_iff]; intro t
  have hNt_ne : N t ≠ 0 := (hN_pos (t / τ)).ne'
  have hI_eq : dimTotalInfected i t = dimTotalInfected i_dim (t / τ) / N t :=
    (nondim_prop_sum_eq_one ha t hNt_ne).1
  have h_lin : HasDerivAt (fun s ↦ s / τ) (1 / τ) t := by
    simpa using (hasDerivAt_id t).div_const τ
  have hdN : HasDerivAt N (N' t) t := by
    simpa only [Function.comp_def, mul_one_div] using (hN_deriv (t / τ)).comp t h_lin
  have hsol_t := hsol' (t / τ)
  have hdS : HasDerivAt S (S' t) t := by
    have hnum : HasDerivAt (fun s ↦ S_dim (s / τ)) (S_dim' (t / τ) / τ) t := by
      simpa only [Function.comp_def, mul_one_div] using hsol_t.1.comp t h_lin
    exact hnum.div hdN hNt_ne
  have hN'_eq : N' t = (logisticBirth b₀ Q (N t) - m - w * dimTotalInfected i t) * N t := by
    dsimp only [N', b₀, m, w]; rw [logisticBirth_apply, logisticBirth_apply, hI_eq]
    field_simp [hτ.ne', hNt_ne]
  have hS'_eq : S' t = logisticBirth b₀ Q (N t) -
      (logisticBirth b₀ Q (N t) + R₀ * dimTotalInfected i t - w * dimTotalInfected i t) * S t := by
    have hS_dim' : S_dim' (t / τ) = N t * (b₀_dim * (1 - N t / Q)) - μ * S_dim (t / τ) -
        β₀_dim / N t * S_dim (t / τ) * dimTotalInfected i_dim (t / τ) := by
      simpa only [stdIncidence_apply, logisticBirth_apply] using hsol_t.2.1
    dsimp only [S', S, b₀, R₀, w]; rw [hS_dim', hN'_eq, logisticBirth_apply, hI_eq]
    dsimp only [b₀, m, w]; field_simp [hτ.ne', hNt_ne]; ring
  refine ⟨hdN, hdS, hN'_eq, hS'_eq, fun x ↦ ?_⟩
  have hsol_xt := hsol_t.2.2 (x / a)
  have haN_ne := mul_ne_zero ha.ne' hNt_ne
  have h_lin_x : HasDerivAt (fun y ↦ y / a) (1 / a) x := by
    simpa using (hasDerivAt_id x).div_const a
  have hdi_t : HasDerivAt (fun s ↦ i x s) (i_t x t) t := by
    have h1 : HasDerivAt (fun s ↦ i_dim (x / a) (s / τ)) (i_dim_t (x / a) (t / τ) / τ) t := by
      simpa only [Function.comp_def, mul_one_div] using hsol_xt.1.comp t h_lin
    exact h1.div (hdN.const_mul a) haN_ne
  have hdi_x : HasDerivAt (fun y ↦ i y t) (i_x x t) x := by
    have h1 : HasDerivAt (fun y ↦ i_dim (y / a) (t / τ)) (i_dim_x (x / a) (t / τ) / a) x := by
      simpa only [Function.comp_def, mul_one_div] using hsol_xt.2.1.comp x h_lin_x
    convert h1.div_const (a * N t) using 1; dsimp only [i_x]; ring
  have hdi_xx : HasDerivAt (fun y ↦ i_x y t) (i_xx x t) x := by
    have h1 : HasDerivAt (fun y ↦ i_dim_x (y / a) (t / τ))
        (i_dim_xx (x / a) (t / τ) / a) x := by
      simpa only [Function.comp_def, mul_one_div] using hsol_xt.2.2.1.comp x h_lin_x
    convert h1.div_const (a ^ 2 * N t) using 1; dsimp only [i_xx]; ring
  have hdr_t : HasDerivAt (fun s ↦ r x s) (r_t x t) t := by
    have h1 : HasDerivAt (fun s ↦ r_dim (x / a) (s / τ)) (r_dim_t (x / a) (t / τ) / τ) t := by
      simpa only [Function.comp_def, mul_one_div] using hsol_xt.2.2.2.1.comp t h_lin
    exact h1.div (hdN.const_mul a) haN_ne
  have hconv_i : (∫ v in Set.Iic x, K (x - v) * r v t) =
      (N t)⁻¹ * ∫ y in Set.Iic (x / a), K_dim (x / a - y) * r_dim y (t / τ) := by
    simpa only [K, r] using setIntegral_Iic_rescale ha hNt_ne x
  have hconv_r : (∫ v in Set.Ici x, K (v - x) * i v t) =
      (N t)⁻¹ * ∫ y in Set.Ici (x / a), K_dim (y - x / a) * i_dim y (t / τ) := by
    simpa only [K, i] using setIntegral_Ici_rescale ha hNt_ne x
  have hi_t_pde : i_t x t = ε ^ 2 * i_xx x t +
      nondimG1 R₀ m w (logisticBirth b₀ Q) K N S i r x t * i x t := by
    have hdim_i : i_dim_t (x / a) (t / τ) = D * i_dim_xx (x / a) (t / τ) +
        β₀_dim / N t * i_dim (x / a) (t / τ) *
          ((∫ y in Set.Iic (x / a), K_dim (x / a - y) * r_dim y (t / τ)) + S_dim (t / τ)) -
        (μ + ν + ω) * i_dim (x / a) (t / τ) := by
      simpa only [stdIncidence_apply] using hsol_xt.2.2.2.2.1
    rw [nondimG1_apply, logisticBirth_apply, hconv_i, hI_eq]
    dsimp only [i_t, i_xx, i, S, b₀, R₀, m, w]
    rw [hdim_i, hN'_eq, logisticBirth_apply, hI_eq, hε]
    dsimp only [b₀, m, w, τ]; field_simp [hτ.ne', ha.ne', hNt_ne]; ring
  have hr_t_pde : r_t x t =
      -nondimG2 R₀ w (logisticBirth b₀ Q) K N i x t * r x t + (1 - m - w) * i x t := by
    have hdim_r : r_dim_t (x / a) (t / τ) = -(β₀_dim / N t) * r_dim (x / a) (t / τ) *
        (∫ y in Set.Ici (x / a), K_dim (y - x / a) * i_dim y (t / τ)) +
        ν * i_dim (x / a) (t / τ) - μ * r_dim (x / a) (t / τ) := by
      simpa only [stdIncidence_apply] using hsol_xt.2.2.2.2.2
    rw [nondimG2_apply, logisticBirth_apply, hconv_r, hI_eq]
    dsimp only [r_t, r, i, b₀, R₀, m, w]
    rw [hdim_r, hN'_eq, logisticBirth_apply, hI_eq]
    dsimp only [b₀, m, w, τ]; field_simp [hτ.ne', ha.ne', hNt_ne]; ring
  exact ⟨hdi_t, hdi_x, hdi_xx, hdr_t, hi_t_pde, hr_t_pde⟩

/-! ### Linearization Around the Disease-Free Steady State -/

/-- Non-dimensional infected PDE right-hand-side operator. -/
@[expose] noncomputable def nondimIOperator (ε R₀ m w : ℝ) (b K : ℝ → ℝ) (N S : ℝ → ℝ)
    (i i_xx r : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε ^ 2 * i_xx x t + nondimG1 R₀ m w b K N S i r x t * i x t

/-- Unfolding formula for `nondimIOperator`. -/
theorem nondimIOperator_def :
    nondimIOperator = fun ε R₀ m w b K N S i i_xx r x t ↦
      ε ^ 2 * i_xx x t + nondimG1 R₀ m w b K N S i r x t * i x t := by
  rfl

/-- Pointwise evaluation formula for `nondimIOperator`. -/
@[simp]
theorem nondimIOperator_apply (ε R₀ m w : ℝ) (b K : ℝ → ℝ) (N S : ℝ → ℝ)
    (i i_xx r : ℝ → ℝ → ℝ) (x t : ℝ) :
    nondimIOperator ε R₀ m w b K N S i i_xx r x t =
      ε ^ 2 * i_xx x t + nondimG1 R₀ m w b K N S i r x t * i x t := by
  rfl

/-- The disease-free state `(N₀, 0, 0)` with `N₀ * b(N₀) = μ * N₀` solves `IsDimSIRSolution`. -/
theorem isDimSIRSolution_dfe {D μ ν ω N₀ : ℝ} {b β K : ℝ → ℝ}
    (hb : N₀ * b N₀ = μ * N₀) :
    IsDimSIRSolution D μ ν ω b β K (fun _ ↦ N₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isDimSIRSolution_iff]; intro t
  refine ⟨hasDerivAt_const t N₀, by simp [hb], fun x ↦ ⟨hasDerivAt_const t 0,
    hasDerivAt_const x 0, hasDerivAt_const x 0, hasDerivAt_const t 0, by simp, by simp⟩⟩

/-- The disease-free state `(N₀, 1, 0, 0)` with `b(N₀) = m` solves `IsNonDimSIRSolution`. -/
theorem isNonDimSIRSolution_dfe {ε R₀ m w N₀ : ℝ} {b K : ℝ → ℝ} (hb : b N₀ = m) :
    IsNonDimSIRSolution ε R₀ m w b K (fun _ ↦ N₀) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isNonDimSIRSolution_iff]; intro t
  refine ⟨hasDerivAt_const t N₀, hasDerivAt_const t 1, by simp [hb], by simp [hb],
    fun x ↦ ⟨hasDerivAt_const t 0, hasDerivAt_const x 0, hasDerivAt_const x 0,
      hasDerivAt_const t 0, by simp, by simp⟩⟩

/-- Directional derivative of `nondimIOperator` at the disease-free steady state `(N₀, 1, 0, 0)`
with `b(N₀) = m` along a linear perturbation `(δN, δS, φ, φ_xx, ψ)` equals
`ε^2 φ_xx + (R₀ - 1) φ`. -/
theorem hasDerivAt_nondimIOperator_at_dfe {ε R₀ m w N₀ : ℝ} {b K : ℝ → ℝ}
    (hb_eq : b N₀ = m) (hb_cont : ContinuousAt b N₀) (δN δS : ℝ → ℝ)
    (φ φ_xx ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt
      (fun η ↦ nondimIOperator ε R₀ m w b K
        (fun s ↦ N₀ + η * δN s) (fun s ↦ 1 + η * δS s)
        (fun y s ↦ η * φ y s) (fun y s ↦ η * φ_xx y s) (fun y s ↦ η * ψ y s) x t)
      (ε ^ 2 * φ_xx x t + (R₀ - 1) * φ x t) 0 := by
  let I_r : ℝ := ∫ y in Set.Iic x, K (x - y) * ψ y t
  let I_i : ℝ := ∫ y, φ y t
  let G : ℝ → ℝ := fun η ↦
    R₀ * (η * I_r + (1 + η * δS t)) + m + w * (η * I_i) - b (N₀ + η * δN t) - 1
  have hG_eq : ∀ η, nondimG1 R₀ m w b K (fun s ↦ N₀ + η * δN s) (fun s ↦ 1 + η * δS s)
      (fun y s ↦ η * φ y s) (fun y s ↦ η * ψ y s) x t = G η := fun η ↦ by
    rw [nondimG1_apply, dimTotalInfected_apply]
    have h1 : (∫ y in Set.Iic x, K (x - y) * (η * ψ y t)) = η * I_r := by
      rw [show (fun y ↦ K (x - y) * (η * ψ y t)) = fun y ↦ η * (K (x - y) * ψ y t) from
        funext fun y ↦ by ring, integral_const_mul]
    rw [h1, integral_const_mul]
  have hG_cont : ContinuousAt G 0 := by
    have hb_comp : ContinuousAt (fun η ↦ b (N₀ + η * δN t)) 0 :=
      hb_cont.comp_of_eq (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp)
    exact ((((continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).add
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))).add
      continuousAt_const).add (continuousAt_const.mul (continuousAt_id.mul continuousAt_const))).sub
      hb_comp).sub continuousAt_const
  have hdiff_mul : HasDerivAt (fun η ↦ G η * (η * φ x t)) ((R₀ - 1) * φ x t) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun η : ℝ ↦ η⁻¹ • (G (0 + η) * ((0 + η) * φ x t) - G 0 * (0 * φ x t)))
        =ᶠ[𝓝[≠] 0] fun η ↦ G η * φ x t :=
      eventually_of_mem self_mem_nhdsWithin fun η hη ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hη
        simp only [zero_add, zero_mul, mul_zero, sub_zero, smul_eq_mul]; field_simp [hη]
    refine Tendsto.congr' (EventuallyEq.symm hslope) ?_
    simpa only [show G 0 = R₀ - 1 by simp [G, hb_eq]] using
      (hG_cont.tendsto.mul_const (φ x t)).mono_left nhdsWithin_le_nhds
  have hdiff_xx : HasDerivAt (fun η ↦ ε ^ 2 * (η * φ_xx x t)) (ε ^ 2 * φ_xx x t) 0 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (φ_xx x t) :
      HasDerivAt (fun η ↦ η * φ_xx x t) (φ_xx x t) 0).const_mul (ε ^ 2)
  rw [show (fun η ↦ nondimIOperator ε R₀ m w b K (fun s ↦ N₀ + η * δN s) (fun s ↦ 1 + η * δS s)
      (fun y s ↦ η * φ y s) (fun y s ↦ η * φ_xx y s) (fun y s ↦ η * ψ y s) x t) =
      fun η ↦ ε ^ 2 * (η * φ_xx x t) + G η * (η * φ x t) from
    funext fun η ↦ by rw [nondimIOperator_apply, hG_eq]]
  exact hdiff_xx.add hdiff_mul

/-- Plane-wave mode `φ(x, t) = exp (λ t) cos (k x)` satisfies the linearized PDE
`∂φ/∂t = ε^2 ∂²φ/∂x² + (R₀ - 1) φ` if and only if `λ = R₀ - 1 - ε^2 k^2`. -/
theorem linearizedMode_solves_iff (ε R₀ lam k : ℝ) :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (lam * t) * Real.cos (k * x)
    (∀ x t,
      HasDerivAt (fun s ↦ φ x s) (lam * φ x t) t ∧
      HasDerivAt (fun y ↦ φ y t) (-k * Real.exp (lam * t) * Real.sin (k * x)) x ∧
      HasDerivAt (fun y ↦ -k * Real.exp (lam * t) * Real.sin (k * y)) (-k ^ 2 * φ x t) x ∧
      lam * φ x t = ε ^ 2 * (-k ^ 2 * φ x t) + (R₀ - 1) * φ x t) ↔
      lam = R₀ - 1 - ε ^ 2 * k ^ 2 := by
  intro φ
  constructor
  · intro h
    have h00 := (h 0 0).2.2.2
    simp only [φ, mul_zero, Real.exp_zero, Real.cos_zero, mul_one] at h00; linarith
  · intro hlam x t
    refine ⟨?_, ?_, ?_, by rw [hlam]; ring⟩
    · simpa [φ, mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id t).const_mul lam).exp.mul_const (Real.cos (k * x))
    · simpa [φ, mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id x).const_mul k).cos).const_mul (Real.exp (lam * t))
    · simpa [φ, sq, mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id x).const_mul k).sin).const_mul (-k * Real.exp (lam * t))

/-- Dispersion growth criterion: small-wavenumber plane-wave modes have positive growth rate
`λ = R₀ - 1 - ε^2 k^2 > 0` for all sufficiently small `|k|` if and only if `1 < R₀`. -/
theorem linearizedMode_growth_iff (ε R₀ : ℝ) :
    (∃ δ > 0, ∀ k : ℝ, |k| < δ → 0 < R₀ - 1 - ε ^ 2 * k ^ 2) ↔ 1 < R₀ := by
  constructor
  · rintro ⟨δ, hδ, hk⟩; linarith [hk 0 (by simpa only [abs_zero] using hδ)]
  · intro hR₀
    by_cases hε : ε = 0
    · refine ⟨1, zero_lt_one, fun k _ ↦ ?_⟩; simp [hε]; linarith
    · refine ⟨Real.sqrt (R₀ - 1) / |ε|,
        div_pos (Real.sqrt_pos.mpr (by linarith)) (abs_pos.mpr hε), fun k hk ↦ ?_⟩
      have hsq : (|k| * |ε|) ^ 2 < (Real.sqrt (R₀ - 1)) ^ 2 :=
        sq_lt_sq'
          (by linarith [mul_nonneg (abs_nonneg k) (abs_nonneg ε),
            Real.sqrt_pos.mpr (sub_pos.mpr hR₀)])
          ((lt_div_iff₀ (abs_pos.mpr hε)).mp hk)
      rw [Real.sq_sqrt (by linarith), mul_pow, sq_abs, sq_abs] at hsq; linarith

/-! ### Endemic Steady State and Traveling Pulse ODE Reduction -/

/-- Solving `logisticBirth b₀ Q N_e - m - w I_e = 0` for `N_e = endemicN Q b₀ m w I_e`. -/
theorem logisticBirth_sub_eq_zero_iff {b₀ Q N_e m w I_e : ℝ} (hb₀ : b₀ ≠ 0) (hQ : Q ≠ 0) :
    logisticBirth b₀ Q N_e - m - w * I_e = 0 ↔ N_e = endemicN Q b₀ m w I_e := by
  rw [logisticBirth_apply, endemicN_apply]
  exact ⟨fun h ↦ by field_simp [hb₀, hQ] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [hb₀, hQ]; ring⟩

/-- Solving `b(N_e) - (b(N_e) + R₀ I_e - w I_e) S_e = 0` for `S_e = endemicS R₀ m w I_e`
when `b(N_e) - m - w I_e = 0`. -/
theorem endemicS_eq_iff {b : ℝ → ℝ} {N_e R₀ m w I_e S_e : ℝ}
    (hb : b N_e - m - w * I_e = 0) (hmR : m + R₀ * I_e ≠ 0) :
    b N_e - (b N_e + R₀ * I_e - w * I_e) * S_e = 0 ↔ S_e = endemicS R₀ m w I_e := by
  have hb_eq : b N_e = m + w * I_e := by linarith
  rw [hb_eq, endemicS_apply, show m + w * I_e + R₀ * I_e - w * I_e = m + R₀ * I_e by ring]
  exact ⟨fun h ↦ eq_div_of_mul_eq hmR (by linarith),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hmR, sub_self]⟩

/-- Traveling-wave infected profile has time-independent total integral `∫ u, i_e u`. -/
theorem dimTotalInfected_traveling {i : ℝ → ℝ → ℝ} {i_e : ℝ → ℝ} {c : ℝ}
    (hi : ∀ x t, i x t = i_e (x - c * t)) (t : ℝ) : dimTotalInfected i t = ∫ u, i_e u := by
  rw [dimTotalInfected_apply,
    show (fun x ↦ i x t) = fun x ↦ i_e (x + (-c * t)) from funext fun x ↦ by rw [hi]; ring_nf,
    integral_add_right_eq_self]

/-- Traveling-wave recovered profile has time-independent total integral `∫ u, r_e u`. -/
theorem dimTotalRecovered_traveling {r : ℝ → ℝ → ℝ} {r_e : ℝ → ℝ} {c : ℝ}
    (hr : ∀ x t, r x t = r_e (x - c * t)) (t : ℝ) : dimTotalRecovered r t = ∫ u, r_e u := by
  simpa only [dimTotalRecovered_def, dimTotalInfected_def] using dimTotalInfected_traveling hr t

/-- Under a traveling-wave ansatz with `c ≠ 0` and `N(t) = N_e > 0`, a non-dimensional SIR
solution yields a solution to the moving-frame traveling pulse ODE system, together with
`b(N_e) = m + w I_e` and `S_e = endemicS R₀ m w I_e`. -/
theorem isTravelingPulse_of_isNonDimSIRSolution
    {ε c R₀ m w N_e S_e : ℝ} {b K : ℝ → ℝ} {N S : ℝ → ℝ} {i r : ℝ → ℝ → ℝ}
    {N' S' : ℝ → ℝ} {i_t i_x i_xx r_t : ℝ → ℝ → ℝ} {i_e r_e : ℝ → ℝ}
    (hc : c ≠ 0) (hN_pos : 0 < N_e) (hN_const : ∀ t, N t = N_e) (hS_const : ∀ t, S t = S_e)
    (hi_ansatz : ∀ x t, i x t = i_e (x - c * t)) (hr_ansatz : ∀ x t, r x t = r_e (x - c * t))
    (hsol : IsNonDimSIRSolution ε R₀ m w b K N S i r N' S' i_t i_x i_xx r_t) :
    b N_e - m - w * (∫ u, i_e u) = 0 ∧
      (m + R₀ * ∫ u, i_e u ≠ 0 → S_e = endemicS R₀ m w (∫ u, i_e u)) ∧
      IsTravelingPulse ε c R₀ m w S_e K i_e (fun u ↦ i_x u 0) (fun u ↦ i_xx u 0)
        r_e (fun u ↦ -r_t u 0 / c) := by
  have h0 := ((isNonDimSIRSolution_iff ε R₀ m w b K N S i r N' S' i_t i_x i_xx r_t).mp hsol) 0
  have hI0 := dimTotalInfected_traveling hi_ansatz 0
  have hN'0 : N' 0 = 0 := h0.1.unique
    ((hasDerivAt_const 0 N_e).congr_of_eventuallyEq (Filter.Eventually.of_forall hN_const))
  have hb_eq : b N_e - m - w * (∫ u, i_e u) = 0 := by
    have hNeq := h0.2.2.1; rw [hN'0, hN_const 0, hI0] at hNeq
    exact (mul_eq_zero.mp hNeq.symm).resolve_right hN_pos.ne'
  have hS'0 : S' 0 = 0 := h0.2.1.unique
    ((hasDerivAt_const 0 S_e).congr_of_eventuallyEq (Filter.Eventually.of_forall hS_const))
  refine ⟨hb_eq, fun hmR ↦ ?_, ?_⟩
  · have hSeq := h0.2.2.2.1; rw [hS'0, hN_const 0, hS_const 0, hI0] at hSeq
    exact (endemicS_eq_iff hb_eq hmR).mp hSeq.symm
  · rw [isTravelingPulse_iff]; intro u
    have hu := h0.2.2.2.2 u
    have hi0 : ∀ y, i y 0 = i_e y := fun y ↦ by simp [hi_ansatz y 0]
    have hr0 : ∀ y, r y 0 = r_e y := fun y ↦ by simp [hr_ansatz y 0]
    have hdi_e : HasDerivAt i_e (i_x u 0) u := by simpa only [hi0] using hu.2.1
    have hdr_e : HasDerivAt r_e (-r_t u 0 / c) u := by
      have hcomp_eq : r_e = fun y ↦ r u ((u - y) / c) := by
        ext y; rw [hr_ansatz]; congr 1; field_simp [hc]; ring
      have hlin : HasDerivAt (fun y ↦ (u - y) / c) (-1 / c) u := by
        simpa using (((hasDerivAt_const u u).sub (hasDerivAt_id u)).div_const c)
      have hbase : HasDerivAt (fun s ↦ r u s) (r_t u 0) ((u - u) / c) := by
        simpa only [sub_self, zero_div] using hu.2.2.2.1
      have hcomp : HasDerivAt (fun y ↦ r u ((u - y) / c)) (r_t u 0 * (-1 / c)) u :=
        hbase.comp u hlin
      rw [hcomp_eq]; convert hcomp using 1; ring
    have hi_t_chain : i_t u 0 = -c * i_x u 0 := by
      have hcs : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have hlin : HasDerivAt (fun s : ℝ ↦ u - c * s) (-c) 0 := hcs.const_sub u
      have hbase : HasDerivAt i_e (i_x u 0) (u - c * 0) := by simpa using hdi_e
      have hcomp : HasDerivAt (fun s ↦ i u s) (i_x u 0 * (-c)) 0 := by
        simpa only [Function.comp_def, ← hi_ansatz u] using hbase.comp 0 hlin
      linarith [hu.1.unique hcomp]
    have hG1 : nondimG1 R₀ m w b K N S i r u 0 = pulseG1 R₀ S_e K r_e u := by
      rw [nondimG1_apply, pulseG1_apply, hN_const 0, hS_const 0, hI0]; simp_rw [hr0]; linarith
    have hG2 : nondimG2 R₀ w b K N i u 0 = pulseG2 R₀ m K i_e u := by
      rw [nondimG2_apply, pulseG2_apply, hN_const 0, hI0]; simp_rw [hi0]; linarith
    have hi_ode : ε ^ 2 * i_xx u 0 + c * i_x u 0 + pulseG1 R₀ S_e K r_e u * i_e u = 0 := by
      have hpde := hu.2.2.2.2.1; rw [hi_t_chain, hG1, hi0 u] at hpde; linarith
    have hr_ode :
        c * (-r_t u 0 / c) - pulseG2 R₀ m K i_e u * r_e u + (1 - m - w) * i_e u = 0 := by
      have hpde := hu.2.2.2.2.2; rw [hG2, hi0 u, hr0 u] at hpde
      rw [show c * (-r_t u 0 / c) = -r_t u 0 by field_simp [hc], hpde]; ring
    exact ⟨hdi_e, hu.2.2.1, hdr_e, hi_ode, hr_ode⟩

/-! ### Mass Conservation and Total Proportion Bounds -/

private lemma travelingPulse_integral_eqs
    {ε c R₀ m w S_e : ℝ} {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hi_int : Integrable i_e) (hi'_int : Integrable i_e') (hi''_int : Integrable i_e'')
    (hr_int : Integrable r_e) (hr'_int : Integrable r_e')
    (h_fubini : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i_e p.1 * r_e p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    R₀ * (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) =
        (1 - R₀ * S_e) * (∫ u, i_e u) ∧
      R₀ * (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) + m * (∫ u, r_e u) =
        (1 - m - w) * (∫ u, i_e u) := by
  have hpulse' := (isTravelingPulse_iff ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e').mp hpulse
  have hi'_zero :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun u ↦ (hpulse' u).1) hi'_int hi_int
  have hi''_zero :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun u ↦ (hpulse' u).2.1) hi''_int hi'_int
  have hr'_zero :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun u ↦ (hpulse' u).2.2.1) hr'_int hr_int
  have hconv_i := integrable_mul_setIntegral_Iic_of_integrableOn h_fubini
  have hconv_r := integrable_mul_setIntegral_Ici_of_integrableOn h_fubini
  have hfub := integral_mul_setIntegral_Iic_eq_integral_mul_setIntegral_Ici h_fubini
  have h1a : Integrable (fun u ↦ ε ^ 2 * i_e'' u + c * i_e' u) :=
    (hi''_int.const_mul _).add (hi'_int.const_mul _)
  have h1b : Integrable (fun u ↦
      (ε ^ 2 * i_e'' u + c * i_e' u) + R₀ * (i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v)) :=
    h1a.add (hconv_i.const_mul R₀)
  have hJ1 : R₀ * (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) =
      (1 - R₀ * S_e) * (∫ u, i_e u) := by
    have h_eq : (fun u ↦ ((ε ^ 2 * i_e'' u + c * i_e' u) +
        R₀ * (i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v)) + (R₀ * S_e - 1) * i_e u) = 0 := by
      ext u; have h := (hpulse' u).2.2.2.1; rw [pulseG1_apply] at h; dsimp; linarith
    have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ u, f u) h_eq
    simp only [Pi.zero_def, integral_zero] at hint
    rw [integral_add h1b (hi_int.const_mul _), integral_add h1a (hconv_i.const_mul R₀),
      integral_add (hi''_int.const_mul _) (hi'_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hi''_zero, hi'_zero] at hint
    simp only [mul_zero, add_zero, zero_add] at hint; linarith
  have h2a : Integrable (fun u ↦
      c * r_e' u - R₀ * (r_e u * ∫ v in Set.Ici u, K (v - u) * i_e v)) :=
    (hr'_int.const_mul c).sub (hconv_r.const_mul R₀)
  have h2b : Integrable (fun u ↦
      (c * r_e' u - R₀ * (r_e u * ∫ v in Set.Ici u, K (v - u) * i_e v)) - m * r_e u) :=
    h2a.sub (hr_int.const_mul m)
  have hJ2 : R₀ * (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) + m * (∫ u, r_e u) =
      (1 - m - w) * (∫ u, i_e u) := by
    have h_eq : (fun u ↦ ((c * r_e' u - R₀ * (r_e u * ∫ v in Set.Ici u, K (v - u) * i_e v)) -
        m * r_e u) + (1 - m - w) * i_e u) = 0 := by
      ext u; have h := (hpulse' u).2.2.2.2; rw [pulseG2_apply] at h; dsimp; linarith
    have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ u, f u) h_eq
    simp only [Pi.zero_def, integral_zero] at hint
    rw [integral_add h2b (hi_int.const_mul _), integral_sub h2a (hr_int.const_mul m),
      integral_sub (hr'_int.const_mul c) (hconv_r.const_mul R₀), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hr'_zero, ← hfub] at hint
    simp only [mul_zero, zero_sub] at hint; linarith
  exact ⟨hJ1, hJ2⟩

/-- For positive integrable traveling pulse solutions, `m R_e = (R₀ S_e - m - w) I_e`. -/
theorem travelingPulse_mass_relation
    {ε c R₀ m w S_e : ℝ} {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hi_int : Integrable i_e) (hi'_int : Integrable i_e') (hi''_int : Integrable i_e'')
    (hr_int : Integrable r_e) (hr'_int : Integrable r_e')
    (h_fubini : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i_e p.1 * r_e p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1}) :
    m * (∫ u, r_e u) = (R₀ * S_e - m - w) * (∫ u, i_e u) := by
  have ⟨h1, h2⟩ :=
    travelingPulse_integral_eqs hpulse hi_int hi'_int hi''_int hr_int hr'_int h_fubini
  linarith

/-- Total mass conservation `S_e + I_e + R_e = 1` for traveling pulse solutions with
`S_e = endemicS R₀ m w I_e` and `m > 0`, `R₀ ≥ 0`, `i_e ≥ 0`. -/
theorem travelingPulse_mass_conservation
    {ε c R₀ m w S_e : ℝ} {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hi_pos : ∀ u, 0 ≤ i_e u)
    (hi_int : Integrable i_e) (hi'_int : Integrable i_e') (hi''_int : Integrable i_e'')
    (hr_int : Integrable r_e) (hr'_int : Integrable r_e')
    (h_fubini : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i_e p.1 * r_e p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1})
    (hS_e : S_e = endemicS R₀ m w (∫ u, i_e u)) :
    S_e + (∫ u, i_e u) + (∫ u, r_e u) = 1 := by
  let I_e := ∫ u, i_e u; let R_e := ∫ u, r_e u
  have hI_nonneg : 0 ≤ I_e := integral_nonneg hi_pos
  have hmR : 0 < m + R₀ * I_e := by nlinarith
  have hmass := travelingPulse_mass_relation hpulse hi_int hi'_int hi''_int hr_int hr'_int h_fubini
  rw [hS_e, endemicS_apply] at hmass
  have hm_eq : m * (S_e + I_e + R_e) = m * 1 := by
    rw [hS_e, endemicS_apply]
    have hmul : R₀ * ((m + w * I_e) / (m + R₀ * I_e)) * I_e * (m + R₀ * I_e) =
        R₀ * (m + w * I_e) * I_e := by field_simp [hmR.ne']
    have hmul2 : (m + w * I_e) / (m + R₀ * I_e) * (m + R₀ * I_e) = m + w * I_e :=
      div_mul_cancel₀ _ hmR.ne'
    nlinarith [mul_pos hmR one_pos]
  exact mul_left_cancel₀ hm.ne' hm_eq

private lemma integral_pos_of_forall_pos {f : ℝ → ℝ} (hf_pos : ∀ u, 0 < f u)
    (hf_int : Integrable f) : 0 < ∫ u, f u := by
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hf_pos u).le) hf_int,
    show Function.support f = Set.univ from Set.eq_univ_iff_forall.mpr fun u ↦ (hf_pos u).ne']
  simp

private lemma setIntegral_kernel_le_setIntegral {K r_e : ℝ → ℝ}
    (hK_le : ∀ z, K z ≤ 1) (hr_nonneg : ∀ v, 0 ≤ r_e v) (hr_int : Integrable r_e) (u : ℝ) :
    (∫ v in Set.Iic u, K (u - v) * r_e v) ≤ ∫ v in Set.Iic u, r_e v := by
  by_cases h_int : IntegrableOn (fun v ↦ K (u - v) * r_e v) (Set.Iic u)
  · exact setIntegral_mono_on h_int hr_int.integrableOn measurableSet_Iic fun v _ ↦ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hK_le (u - v)) (hr_nonneg v)
  · rw [integral_undef h_int]; exact setIntegral_nonneg measurableSet_Iic fun v _ ↦ hr_nonneg v

/-- Bounds on total proportions `S_e`, `I_e`, and `R_e` for positive traveling pulse
solutions. -/
theorem travelingPulse_tot_prop_bounds
    {ε c R₀ m w S_e : ℝ} {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hm : 0 < m) (hR₀ : 1 < R₀) (hw : 0 ≤ w)
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_le_one : ∀ z, K z ≤ 1)
    (hi_pos : ∀ u, 0 < i_e u) (hr_pos : ∀ u, 0 < r_e u)
    (hi_int : Integrable i_e) (hi'_int : Integrable i_e') (hi''_int : Integrable i_e'')
    (hr_int : Integrable r_e) (hr'_int : Integrable r_e')
    (h_fubini : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i_e p.1 * r_e p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1})
    (hS_e : S_e = endemicS R₀ m w (∫ u, i_e u)) :
    (0 ≤ S_e ∧ S_e ≤ 1 / R₀) ∧
      (0 ≤ (∫ u, i_e u) ∧ (∫ u, i_e u) ≤ 1 - 1 / R₀) ∧
      ((1 - m - w) / (m + R₀ * ∫ u, i_e u) * (∫ u, i_e u) ≤ (∫ u, r_e u) ∧
        (∫ u, r_e u) ≤ (1 - m - w) / m * (∫ u, i_e u)) := by
  let I_e := ∫ u, i_e u; let R_e := ∫ u, r_e u
  have hI_pos := integral_pos_of_forall_pos hi_pos hi_int
  have hR₀_pos := zero_lt_one.trans hR₀
  have hcons := travelingPulse_mass_conservation hpulse hm hR₀_pos.le (fun u ↦ (hi_pos u).le)
    hi_int hi'_int hi''_int hr_int hr'_int h_fubini hS_e
  have ⟨hJ1, hJ2⟩ :=
    travelingPulse_integral_eqs hpulse hi_int hi'_int hi''_int hr_int hr'_int h_fubini
  have hJ_nonneg : 0 ≤ ∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v :=
    integral_nonneg fun u ↦ mul_nonneg (hi_pos u).le
      (integral_nonneg fun v ↦ mul_nonneg (hK_nonneg (u - v)) (hr_pos v).le)
  have hJ_le : (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) ≤ I_e * R_e := by
    rw [← integral_mul_const R_e i_e]
    exact integral_mono (integrable_mul_setIntegral_Iic_of_integrableOn h_fubini)
      (hi_int.mul_const R_e) fun u ↦ mul_le_mul_of_nonneg_left
      ((setIntegral_kernel_le_setIntegral hK_le_one (fun v ↦ (hr_pos v).le) hr_int u).trans
        (setIntegral_le_integral hr_int (Filter.Eventually.of_forall fun v ↦ (hr_pos v).le)))
      (hi_pos u).le
  have hS_nonneg : 0 ≤ S_e := by
    rw [hS_e, endemicS_apply]; exact div_nonneg (by nlinarith) (by nlinarith)
  have hS_le : S_e ≤ 1 / R₀ := (le_div_iff₀' hR₀_pos).mpr (by
    linarith [nonneg_of_mul_nonneg_left
      (by rw [← hJ1]; exact mul_nonneg hR₀_pos.le hJ_nonneg) hI_pos])
  have hI_le : I_e ≤ 1 - 1 / R₀ := by
    have h1 : (1 - R₀ * S_e) * I_e ≤ R₀ * (I_e * R_e) := by
      rw [← hJ1]; exact mul_le_mul_of_nonneg_left hJ_le hR₀_pos.le
    have h2 : 1 - R₀ * S_e ≤ R₀ * R_e := by nlinarith
    linarith [(div_le_iff₀' hR₀_pos).mpr (by nlinarith : 1 ≤ R₀ * (1 - I_e))]
  have hmR : 0 < m + R₀ * I_e := by nlinarith
  have hR_lower : (1 - m - w) / (m + R₀ * I_e) * I_e ≤ R_e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    linarith [mul_le_mul_of_nonneg_left hJ_le hR₀_pos.le]
  have hR_upper : R_e ≤ (1 - m - w) / m * I_e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith [mul_nonneg hR₀_pos.le hJ_nonneg]
  exact ⟨⟨hS_nonneg, hS_le⟩, ⟨hI_pos.le, hI_le⟩, ⟨hR_lower, hR_upper⟩⟩

/-- Strict bounds `R₀ S_e - 1 < 0` and `0 < R₀ (1 - I_e) - 1` when `K > 0` on `(0, ∞)` and
`K` is measurable. -/
theorem travelingPulse_strict_bounds
    {ε c R₀ m w S_e : ℝ} {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hm : 0 < m) (hR₀ : 1 < R₀) (hK_meas : Measurable K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_pos : ∀ z > 0, 0 < K z) (hK_le_one : ∀ z, K z ≤ 1)
    (hi_pos : ∀ u, 0 < i_e u) (hr_pos : ∀ u, 0 < r_e u)
    (hi_int : Integrable i_e) (hi'_int : Integrable i_e') (hi''_int : Integrable i_e'')
    (hr_int : Integrable r_e) (hr'_int : Integrable r_e')
    (h_fubini : IntegrableOn (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * i_e p.1 * r_e p.2)
      {p : ℝ × ℝ | p.2 ≤ p.1})
    (hS_e : S_e = endemicS R₀ m w (∫ u, i_e u)) :
    R₀ * S_e - 1 < 0 ∧ 0 < R₀ * (1 - ∫ u, i_e u) - 1 := by
  let I_e := ∫ u, i_e u; let R_e := ∫ u, r_e u
  have hI_pos := integral_pos_of_forall_pos hi_pos hi_int
  have hR₀_pos := zero_lt_one.trans hR₀
  have hcons := travelingPulse_mass_conservation hpulse hm hR₀_pos.le (fun u ↦ (hi_pos u).le)
    hi_int hi'_int hi''_int hr_int hr'_int h_fubini hS_e
  have ⟨hJ1, _⟩ :=
    travelingPulse_integral_eqs hpulse hi_int hi'_int hi''_int hr_int hr'_int h_fubini
  have hconv_i := integrable_mul_setIntegral_Iic_of_integrableOn h_fubini
  have h_inner_pos : ∀ u, 0 < ∫ v in Set.Iic u, K (u - v) * r_e v := fun u ↦ by
    have h_int : IntegrableOn (fun v ↦ K (u - v) * r_e v) (Set.Iic u) :=
      hr_int.norm.integrableOn.mono'
        (((hK_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          hr_int.aestronglyMeasurable).restrict
        (Filter.Eventually.of_forall fun v ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hK_nonneg (u - v))]
          exact mul_le_of_le_one_left (norm_nonneg _) (hK_le_one (u - v)))
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦
      mul_nonneg (hK_nonneg (u - v)) (hr_pos v).le) h_int]
    exact lt_of_lt_of_le (by simp) (measure_mono fun v (hv : v ∈ Set.Iio u) ↦
      ⟨(mul_pos (hK_pos (u - v) (sub_pos.mpr hv)) (hr_pos v)).ne', hv.le⟩)
  have hJ_pos := integral_pos_of_forall_pos (fun u ↦ mul_pos (hi_pos u) (h_inner_pos u)) hconv_i
  have h_inner_lt : ∀ u, (∫ v in Set.Iic u, K (u - v) * r_e v) < R_e := fun u ↦ by
    have hle := setIntegral_kernel_le_setIntegral hK_le_one (fun v ↦ (hr_pos v).le) hr_int u
    have hIoi_pos : 0 < ∫ v in Set.Ioi u, r_e v := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦
        (hr_pos v).le) hr_int.integrableOn]
      exact lt_of_lt_of_le (by simp) (measure_mono fun v (hv : v ∈ Set.Ioi u) ↦
        ⟨(hr_pos v).ne', hv⟩)
    have hsplit : (∫ v in Set.Iic u, r_e v) + ∫ v in Set.Ioi u, r_e v = R_e := by
      rw [← Set.compl_Iic]; exact integral_add_compl measurableSet_Iic hr_int
    linarith
  have hJ_lt : (∫ u, i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v) < I_e * R_e := by
    have hsub : ∀ u, 0 < i_e u * R_e - i_e u * ∫ v in Set.Iic u, K (u - v) * r_e v := fun u ↦ by
      rw [← mul_sub]; exact mul_pos (hi_pos u) (sub_pos.mpr (h_inner_lt u))
    have hdiff := integral_pos_of_forall_pos hsub ((hi_int.mul_const R_e).sub hconv_i)
    have hsub_int := integral_sub (hi_int.mul_const R_e) hconv_i
    rw [hsub_int, integral_mul_const] at hdiff; linarith
  have h1 : 0 < 1 - R₀ * S_e := by nlinarith [mul_pos hR₀_pos hJ_pos]
  have h2 : (1 - R₀ * S_e) * I_e < R₀ * (I_e * R_e) := by
    rw [← hJ1]; exact mul_lt_mul_of_pos_left hJ_lt hR₀_pos
  have h3 : 1 - R₀ * S_e < R₀ * R_e := by nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-! ### Properties of `g₁` and `g₁'(0)` Bounds -/

private lemma lipschitz_of_bounded_deriv_on_pos {K K' : ℝ → ℝ} {C : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z) (hK_bdd : ∀ z > 0, ‖K' z‖ ≤ C) :
    ∀ x y : ℝ, |K y - K x| ≤ C * |y - x| := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hK_bdd 1 zero_lt_one)
  have h_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |K b - K a| ≤ C * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rcases exists_hasDerivAt_eq_slope K K' hlt hK_cont.continuousOn
          (fun z hz ↦ hK_deriv z (lt_of_le_of_lt ha hz.1)) with ⟨ξ, hξ, hslope⟩
      have hξ_bdd : |K' ξ| ≤ C := by
        simpa only [Real.norm_eq_abs] using hK_bdd ξ (lt_of_le_of_lt ha hξ.1)
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [show K b - K a = K' ξ * (b - a) by field_simp [hne] at hslope ⊢; linarith,
        abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hξ_bdd (sub_nonneg.mpr hab)
  have hK_max : ∀ z : ℝ, K z = K (max z 0) := fun z ↦ by
    rcases le_or_gt z 0 with hz | hz
    · rw [max_eq_right hz, hK_nonpos z hz, hK_nonpos 0 le_rfl]
    · rw [max_eq_left hz.le]
  have hmax_le : ∀ u v : ℝ, max v 0 - max u 0 ≤ |v - u| := fun u v ↦ by
    rcases le_or_gt v 0 with hv | hv
    · rw [max_eq_right hv]; linarith [le_max_right u 0, abs_nonneg (v - u)]
    · rw [max_eq_left hv.le]; linarith [le_max_left u 0, le_abs_self (v - u)]
  intro x y; rw [hK_max x, hK_max y]
  rcases le_total (max x 0) (max y 0) with hxy | hyx
  · exact (h_le _ _ (le_max_right _ _) hxy).trans
      (mul_le_mul_of_nonneg_left (hmax_le x y) hC)
  · rw [abs_sub_comm (K (max y 0)), abs_sub_comm y]
    exact (h_le _ _ (le_max_right _ _) hyx).trans
      (mul_le_mul_of_nonneg_left (hmax_le y x) hC)

private lemma integrableOn_Kderiv_mul_Iio {K K' r_e : ℝ → ℝ} {C : ℝ}
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z) (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hr_int : Integrable r_e) (u : ℝ) :
    IntegrableOn (fun v ↦ K' (u - v) * r_e v) (Set.Iio u) := by
  have heq : Set.EqOn (fun v ↦ K' (u - v) * r_e v) (fun v ↦ deriv K (u - v) * r_e v) (Set.Iio u) :=
    fun v hv ↦ by dsimp only; rw [← (hK_deriv (u - v) (sub_pos.mpr hv)).deriv]
  have hmeas : AEStronglyMeasurable (fun v ↦ K' (u - v) * r_e v) (volume.restrict (Set.Iio u)) :=
    (((measurable_deriv K).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hr_int.aestronglyMeasurable).restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Iio fun v hv ↦ (heq hv).symm)
  refine (hr_int.norm.const_mul C).integrableOn.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Iio]
  exact Filter.Eventually.of_forall fun v hv ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK'_bdd (u - v) (sub_pos.mpr hv)) (norm_nonneg _)

/-- Derivative of `pulseG1`: `g₁'(u) = R₀ ∫_{Iic u} K'(u - v) r_e(v) dv`. -/
theorem hasDerivAt_pulseG1 {R₀ S_e : ℝ} {K K' r_e : ℝ → ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    {M : ℝ} (hK_bdd : ∀ z, ‖K z‖ ≤ M) (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z)
    {C : ℝ} (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C) (hr_int : Integrable r_e) (u : ℝ) :
    HasDerivAt (pulseG1 R₀ S_e K r_e) (R₀ * ∫ v in Set.Iic u, K' (u - v) * r_e v) u := by
  have hI_eq : ∀ w : ℝ, (∫ v in Set.Iic w, K (w - v) * r_e v) = ∫ v, K (w - v) * r_e v := by
    intro w; rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Iic]
    split_ifs with hv
    · rfl
    · rw [hK_nonpos (w - v) (by linarith [not_le.mp hv]), zero_mul]
  have h_int_K : ∀ w : ℝ, Integrable (fun v ↦ K (w - v) * r_e v) := fun w ↦
    (hr_int.norm.const_mul M).mono'
      ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hr_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_bdd (w - v)) (norm_nonneg _))
  have h_conv_deriv : HasDerivAt (fun w ↦ ∫ v in Set.Iic w, K (w - v) * r_e v)
      (∫ v in Set.Iic u, K' (u - v) * r_e v) u := by
    rw [show (fun w ↦ ∫ v in Set.Iic w, K (w - v) * r_e v) = fun w ↦ ∫ v, K (w - v) * r_e v from
      funext hI_eq, hasDerivAt_iff_tendsto_slope_zero]
    let F : ℝ → ℝ → ℝ := fun h v ↦ ((K (u + h - v) - K (u - v)) / h) * r_e v
    let f : ℝ → ℝ := (Set.Iic u).indicator (fun v ↦ K' (u - v) * r_e v)
    have h_slope_eq : (fun h : ℝ ↦ h⁻¹ • ((∫ v, K (u + h - v) * r_e v) -
        ∫ v, K (u - v) * r_e v)) =ᶠ[𝓝[≠] 0] fun h ↦ ∫ v, F h v := by
      refine eventually_of_mem self_mem_nhdsWithin fun h hh ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh; dsimp only
      rw [← integral_sub (h_int_K (u + h)) (h_int_K u), smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by dsimp [F]; field_simp [hh])
    have hF_meas : ∀ᶠ h in 𝓝[≠] 0, AEStronglyMeasurable (F h) :=
      Filter.Eventually.of_forall fun h ↦
        (((hK_cont.comp (continuous_const.sub continuous_id)).sub
          (hK_cont.comp (continuous_const.sub continuous_id))).div_const h).aestronglyMeasurable.mul
          hr_int.aestronglyMeasurable
    have h_bound : ∀ᶠ h in 𝓝[≠] 0, ∀ᵐ v, ‖F h v‖ ≤ C * ‖r_e v‖ :=
      eventually_of_mem self_mem_nhdsWithin fun h hh ↦ Filter.Eventually.of_forall fun v ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
        have hlip := lipschitz_of_bounded_deriv_on_pos hK_nonpos hK_cont hK_deriv hK'_bdd
          (u - v) (u + h - v)
        rw [show (u + h - v) - (u - v) = h by ring] at hlip
        dsimp only [F]; rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (abs_pos.mpr hh)).mpr hlip) (norm_nonneg _)
    have h_lim : ∀ᵐ v, Tendsto (fun h ↦ F h v) (𝓝[≠] 0) (𝓝 (f v)) := by
      filter_upwards [show ∀ᵐ v, v ≠ u by rw [ae_iff]; simp] with v hvu
      rcases lt_or_gt_of_ne hvu with hlt | hgt
      · have huv := sub_pos.mpr hlt
        rw [show f v = K' (u - v) * r_e v by simp [f, hlt.le]]
        have hd : HasDerivAt (fun h ↦ K (u + h - v)) (K' (u - v)) 0 := by
          have hlin : HasDerivAt (fun h : ℝ ↦ u + h - v) 1 0 :=
            ((hasDerivAt_id (0 : ℝ)).const_add u).sub_const v
          have hk : HasDerivAt K (K' (u - v)) (u + 0 - v) := by
            simpa only [add_zero] using hK_deriv (u - v) huv
          simpa only [Function.comp_def, mul_one] using hk.comp 0 hlin
        refine (hd.tendsto_slope_zero.congr' (eventually_of_mem self_mem_nhdsWithin fun h _ ↦ by
          simp [add_zero, smul_eq_mul, div_eq_inv_mul])).mul_const (r_e v)
      · rw [show f v = 0 by simp [f, not_le.mpr hgt]]
        refine tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_of_mem
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (sub_pos.mpr hgt))) fun h hh ↦ ?_))
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        simp [F, hK_nonpos (u + h - v) (by linarith [abs_lt.mp hh]),
          hK_nonpos (u - v) (by linarith)]
    have h_tend := tendsto_integral_filter_of_dominated_convergence (fun v ↦ C * ‖r_e v‖)
      hF_meas h_bound (hr_int.norm.const_mul C) h_lim
    rw [integral_indicator measurableSet_Iic] at h_tend
    exact h_tend.congr' (EventuallyEq.symm h_slope_eq)
  rw [show pulseG1 R₀ S_e K r_e = fun w ↦
      R₀ * ((∫ v in Set.Iic w, K (w - v) * r_e v) + S_e) - 1 from
    funext (pulseG1_apply R₀ S_e K r_e)]
  exact ((h_conv_deriv.add_const S_e).const_mul R₀).sub_const 1

/-- Positivity of `g₁'(u) = R₀ ∫_{Iic u} K'(u - v) r_e(v) dv` for positive `r_e` and
non-degenerate cross-immunity kernels. -/
theorem pulseG1_deriv_pos {R₀ : ℝ} {K K' r_e : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    (hK_pos : ∀ z > 0, 0 < K z) (hK_mono : Monotone K)
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z)
    {C : ℝ} (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hr_pos : ∀ v, 0 < r_e v) (hr_int : Integrable r_e) (u : ℝ) :
    0 < R₀ * ∫ v in Set.Iic u, K' (u - v) * r_e v := by
  have hK'_nonneg : ∀ z > 0, 0 ≤ K' z := fun z hz ↦ by
    rw [← (hK_deriv z hz).deriv]; exact hK_mono.deriv_nonneg
  have hderiv_eq : ∀ z > 0, deriv K z = K' z := fun z hz ↦ (hK_deriv z hz).deriv
  have hderiv_int_Ioo : IntegrableOn (deriv K) (Ioo 0 1) :=
    (integrableOn_const (C := C) measure_Ioo_lt_top.ne (by simp)).mono'
      (measurable_deriv K).aestronglyMeasurable.restrict
      (by rw [ae_restrict_iff' measurableSet_Ioo]
          exact Filter.Eventually.of_forall fun z hz ↦ by
            rw [hderiv_eq z hz.1]; exact hK'_bdd z hz.1)
  have hderiv_int : IntervalIntegrable (deriv K) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hderiv_int_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hftc : (∫ z in (0 : ℝ)..1, deriv K z) = K 1 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hK_cont.continuousOn
      (fun z hz ↦ by rw [hderiv_eq z hz.1]; exact hK_deriv z hz.1) hderiv_int
    rwa [hK_nonpos 0 le_rfl, sub_zero] at h1
  have hprod_int := integrableOn_Kderiv_mul_Iio hK_deriv hK'_bdd hr_int u
  have h_Iio_nonneg : 0 ≤ ∫ v in Set.Iio u, K' (u - v) * r_e v :=
    setIntegral_nonneg measurableSet_Iio fun v hv ↦
      mul_nonneg (hK'_nonneg (u - v) (sub_pos.mpr hv)) (hr_pos v).le
  refine mul_pos hR₀ ?_
  rw [integral_Iic_eq_integral_Iio]
  by_contra hle
  have hzero : ∫ v in Set.Iio u, K' (u - v) * r_e v = 0 := le_antisymm (not_lt.mp hle) h_Iio_nonneg
  have hae : (fun v ↦ K' (u - v) * r_e v) =ᵐ[volume.restrict (Set.Iio u)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Iio fun v hv ↦
      mul_nonneg (hK'_nonneg (u - v) (sub_pos.mpr hv)) (hr_pos v).le) hprod_int).mp hzero
  have hae_Ioo : (fun v ↦ deriv K (u - v)) =ᵐ[volume.restrict (Ioo (u - 1) u)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Iio_self hae,
      ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
        hderiv_eq (u - v) (sub_pos.mpr hv.2)] with v hv hdv
    rw [hdv]; exact (mul_eq_zero.mp hv).resolve_right (hr_pos v).ne'
  have hae_Ioc : (fun v ↦ deriv K (u - v)) =ᵐ[volume.restrict (Ioc (u - 1) u)] 0 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hzero_sub : ∫ v in (u - 1)..u, deriv K (u - v) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]; exact integral_eq_zero_of_ae hae_Ioc
  have hcomp : ∫ v in (u - 1)..u, deriv K (u - v) = ∫ z in (0 : ℝ)..1, deriv K z := by
    rw [intervalIntegral.integral_comp_sub_left]; ring_nf
  linarith [hK_pos 1 zero_lt_one]

/-- Strict monotonicity of `pulseG1`. -/
theorem strictMono_pulseG1 {R₀ S_e : ℝ} {K K' r_e : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    (hK_pos : ∀ z > 0, 0 < K z) (hK_mono : Monotone K)
    {M : ℝ} (hK_bdd : ∀ z, ‖K z‖ ≤ M) (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z)
    {C : ℝ} (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hr_pos : ∀ v, 0 < r_e v) (hr_int : Integrable r_e) :
    StrictMono (pulseG1 R₀ S_e K r_e) :=
  strictMono_of_hasDerivAt_pos
    (hasDerivAt_pulseG1 hK_nonpos hK_cont hK_bdd hK_deriv hK'_bdd hr_int)
    (pulseG1_deriv_pos hR₀ hK_nonpos hK_cont hK_pos hK_mono hK_deriv hK'_bdd hr_pos hr_int)

/-- Backward limit `g₁(u) → R₀ S_e - 1` as `u → -∞`. -/
theorem tendsto_pulseG1_atBot {R₀ S_e : ℝ} {K r_e : ℝ → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_le_one : ∀ z, K z ≤ 1)
    (hr_nonneg : ∀ v, 0 ≤ r_e v) (hr_int : Integrable r_e) :
    Tendsto (pulseG1 R₀ S_e K r_e) atBot (𝓝 (R₀ * S_e - 1)) := by
  have htend_r : Tendsto (fun u ↦ ∫ v in Set.Iic u, r_e v) atBot (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖r_e v‖)
      (Filter.Eventually.of_forall fun u ↦
        (hr_int.indicator measurableSet_Iic).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun v ↦
        norm_indicator_le_norm_self r_e v) hr_int.norm
      (Filter.Eventually.of_forall fun v ↦ tendsto_const_nhds.congr'
        (by filter_upwards [eventually_lt_atBot v] with u hu
            rw [Set.indicator_of_notMem (not_le.mpr hu)]))
    rw [integral_zero] at h
    simpa only [integral_indicator measurableSet_Iic] using h
  have htend_conv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_r
    (fun u ↦ integral_nonneg fun v ↦ mul_nonneg (hK_nonneg (u - v)) (hr_nonneg v))
    (fun u ↦ setIntegral_kernel_le_setIntegral hK_le_one hr_nonneg hr_int u)
  rw [show pulseG1 R₀ S_e K r_e = fun u ↦
      R₀ * ((∫ v in Set.Iic u, K (u - v) * r_e v) + S_e) - 1 from
    funext (pulseG1_apply R₀ S_e K r_e)]
  simpa only [zero_add] using ((htend_conv.add_const S_e).const_mul R₀).sub_const 1

/-- Forward limit `g₁(u) → R₀ (∫ r_e + S_e) - 1` as `u → +∞`. -/
theorem tendsto_pulseG1_atTop {R₀ S_e : ℝ} {K r_e : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_nonneg : ∀ z, 0 ≤ K z) (hK_le_one : ∀ z, K z ≤ 1)
    (hK_top : Tendsto K atTop (𝓝 1)) (hr_int : Integrable r_e) :
    Tendsto (pulseG1 R₀ S_e K r_e) atTop (𝓝 (R₀ * ((∫ v, r_e v) + S_e) - 1)) := by
  let F : ℝ → ℝ → ℝ := fun u v ↦ (Set.Iic u).indicator (fun w ↦ K (u - w) * r_e w) v
  have htend_conv : Tendsto (fun u ↦ ∫ v in Set.Iic u, K (u - v) * r_e v) atTop
      (𝓝 (∫ v, r_e v)) := by
    have hF_meas : ∀ᶠ u in atTop, AEStronglyMeasurable (F u) :=
      Filter.Eventually.of_forall fun u ↦
        ((hK_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hr_int.aestronglyMeasurable).indicator measurableSet_Iic
    have h := tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖r_e v‖) hF_meas
      (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun v ↦ by
        refine (norm_indicator_le_norm_self _ v).trans ?_
        rw [norm_mul, Real.norm_of_nonneg (hK_nonneg (u - v))]
        exact mul_le_of_le_one_left (norm_nonneg _) (hK_le_one (u - v)))
      hr_int.norm
      (Filter.Eventually.of_forall fun v ↦ by
        have hk : Tendsto (fun u ↦ K (u - v) * r_e v) atTop (𝓝 (r_e v)) := by
          have hsub : Tendsto (fun u : ℝ ↦ u - v) atTop atTop :=
            tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + v, fun u hu ↦ by linarith⟩
          simpa only [Function.comp_def, one_mul] using (hK_top.comp hsub).mul_const (r_e v)
        refine hk.congr' ?_
        filter_upwards [eventually_ge_atTop v] with u hu; simp [F, hu])
    simpa only [F, integral_indicator measurableSet_Iic] using h
  rw [show pulseG1 R₀ S_e K r_e = fun u ↦
      R₀ * ((∫ v in Set.Iic u, K (u - v) * r_e v) + S_e) - 1 from
    funext (pulseG1_apply R₀ S_e K r_e)]
  exact ((htend_conv.add_const S_e).const_mul R₀).sub_const 1

/-- Forward limit `g₁(u) → R₀ (1 - I_e) - 1` as `u → +∞` under mass conservation
`S_e + I_e + R_e = 1`. -/
theorem tendsto_pulseG1_atTop_of_mass_eq {R₀ S_e I_e : ℝ} {K r_e : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_nonneg : ∀ z, 0 ≤ K z) (hK_le_one : ∀ z, K z ≤ 1)
    (hK_top : Tendsto K atTop (𝓝 1)) (hr_int : Integrable r_e)
    (hcons : S_e + I_e + ∫ v, r_e v = 1) :
    Tendsto (pulseG1 R₀ S_e K r_e) atTop (𝓝 (R₀ * (1 - I_e) - 1)) := by
  have h := tendsto_pulseG1_atTop (R₀ := R₀) (S_e := S_e) hK_meas hK_nonneg hK_le_one hK_top hr_int
  rwa [show (∫ v, r_e v) + S_e = 1 - I_e by linarith] at h

/-- Unique root existence for `pulseG1` when strictly monotone and continuous with opposite-sign
limits at `±∞`. -/
theorem existsUnique_pulseG1_eq_zero {R₀ S_e L_bot L_top : ℝ} {K r_e : ℝ → ℝ}
    (hg_cont : Continuous (pulseG1 R₀ S_e K r_e)) (hg_mono : StrictMono (pulseG1 R₀ S_e K r_e))
    (hg_bot : Tendsto (pulseG1 R₀ S_e K r_e) atBot (𝓝 L_bot))
    (hg_top : Tendsto (pulseG1 R₀ S_e K r_e) atTop (𝓝 L_top))
    (hL_bot : L_bot < 0) (hL_top : 0 < L_top) :
    ∃! u₀ : ℝ, pulseG1 R₀ S_e K r_e u₀ = 0 := by
  rcases (hg_bot.eventually (gt_mem_nhds hL_bot)).exists with ⟨a, ha⟩
  rcases ((hg_top.eventually (lt_mem_nhds hL_top)).and (eventually_ge_atTop a)).exists
    with ⟨b, hb, hab⟩
  rcases intermediate_value_Icc hab hg_cont.continuousOn ⟨ha.le, hb.le⟩ with ⟨u₀, _, hu₀⟩
  exact ⟨u₀, hu₀, fun u hu ↦ hg_mono.injective (hu.trans hu₀.symm)⟩

/-- Translation equivariance of `pulseG1`. -/
theorem pulseG1_translate (R₀ S_e : ℝ) (K r_e : ℝ → ℝ) (u₀ u : ℝ) :
    pulseG1 R₀ S_e K (fun v ↦ r_e (v + u₀)) u = pulseG1 R₀ S_e K r_e (u + u₀) := by
  rw [pulseG1_apply, pulseG1_apply]; congr 2
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hshift : (fun v ↦ (Set.Iic u).indicator (fun v ↦ K (u - v) * r_e (v + u₀)) v) =
      fun v ↦ (Set.Iic (u + u₀)).indicator (fun w ↦ K (u + u₀ - w) * r_e w) (v + u₀) := by
    ext v; simp only [Set.indicator_apply, Set.mem_Iic, show v ≤ u ↔ v + u₀ ≤ u + u₀ from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    split_ifs <;> ring_nf
  rw [hshift, integral_add_right_eq_self]

/-- Translation invariance of `IsTravelingPulse`: shifting all profiles by `u₀` yields another
traveling pulse solution. -/
theorem isTravelingPulse_translate {ε c R₀ m w S_e : ℝ}
    {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e') (u₀ : ℝ) :
    IsTravelingPulse ε c R₀ m w S_e K (fun u ↦ i_e (u + u₀)) (fun u ↦ i_e' (u + u₀))
      (fun u ↦ i_e'' (u + u₀)) (fun u ↦ r_e (u + u₀)) (fun u ↦ r_e' (u + u₀)) := by
  have hpulse' := (isTravelingPulse_iff ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e').mp hpulse
  rw [isTravelingPulse_iff]; intro u
  have hu := hpulse' (u + u₀)
  have hlin : HasDerivAt (fun x ↦ x + u₀) 1 u := (hasDerivAt_id u).add_const u₀
  have hG2 : pulseG2 R₀ m K (fun v ↦ i_e (v + u₀)) u = pulseG2 R₀ m K i_e (u + u₀) := by
    rw [pulseG2_apply, pulseG2_apply]; congr 2
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
    have hshift : (fun v ↦ (Set.Ici u).indicator (fun v ↦ K (v - u) * i_e (v + u₀)) v) =
        fun v ↦ (Set.Ici (u + u₀)).indicator (fun w ↦ K (w - (u + u₀)) * i_e w) (v + u₀) := by
      ext v; simp only [Set.indicator_apply, Set.mem_Ici, show u ≤ v ↔ u + u₀ ≤ v + u₀ from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
      split_ifs <;> ring_nf
    rw [hshift, integral_add_right_eq_self]
  refine ⟨by simpa only [Function.comp_def, mul_one] using hu.1.comp u hlin,
    by simpa only [Function.comp_def, mul_one] using hu.2.1.comp u hlin,
    by simpa only [Function.comp_def, mul_one] using hu.2.2.1.comp u hlin, ?_, ?_⟩
  · rw [pulseG1_translate]; exact hu.2.2.2.1
  · rw [hG2]; exact hu.2.2.2.2

/-- Bounds `0 < g₁'(0) ≤ R₀ R_e` when `K'(z) ≤ 1` for `z > 0` and `r_e > 0` is integrable. -/
theorem pulseG1_deriv_zero_bounds {R₀ : ℝ} {K K' r_e : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    (hK_pos : ∀ z > 0, 0 < K z) (hK_mono : Monotone K)
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z) (hK'_le_one : ∀ z > 0, K' z ≤ 1)
    (hr_pos : ∀ v, 0 < r_e v) (hr_int : Integrable r_e) :
    0 < R₀ * (∫ v in Set.Iic 0, K' (0 - v) * r_e v) ∧
      R₀ * (∫ v in Set.Iic 0, K' (0 - v) * r_e v) ≤ R₀ * (∫ v, r_e v) := by
  have hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ 1 := fun z hz ↦ by
    rw [Real.norm_of_nonneg (by rw [← (hK_deriv z hz).deriv]; exact hK_mono.deriv_nonneg)]
    exact hK'_le_one z hz
  refine ⟨pulseG1_deriv_pos hR₀ hK_nonpos hK_cont hK_pos hK_mono hK_deriv hK'_bdd hr_pos hr_int 0,
    mul_le_mul_of_nonneg_left ?_ hR₀.le⟩
  rw [integral_Iic_eq_integral_Iio]
  exact (setIntegral_mono_on (integrableOn_Kderiv_mul_Iio hK_deriv hK'_bdd hr_int 0)
    hr_int.integrableOn measurableSet_Iio fun v hv ↦
    mul_le_of_le_one_left (hr_pos v).le (hK'_le_one (0 - v) (sub_pos.mpr hv))).trans
    (setIntegral_le_integral hr_int (Filter.Eventually.of_forall fun v ↦ (hr_pos v).le))

/-- Direct derivative form of `pulseG1_deriv_zero_bounds`: `0 < deriv (pulseG1 R₀ S_e K r_e) 0`
and `deriv (pulseG1 R₀ S_e K r_e) 0 ≤ R₀ * ∫ v, r_e v` when `K` is bounded (`0 ≤ K ≤ 1`) and
`K'(z) ≤ 1` for `z > 0`. -/
theorem deriv_pulseG1_zero_bounds {R₀ S_e : ℝ} {K K' r_e : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K)
    (hK_pos : ∀ z > 0, 0 < K z) (hK_le_one : ∀ z, K z ≤ 1) (hK_mono : Monotone K)
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z) (hK'_le_one : ∀ z > 0, K' z ≤ 1)
    (hr_pos : ∀ v, 0 < r_e v) (hr_int : Integrable r_e) :
    0 < deriv (pulseG1 R₀ S_e K r_e) 0 ∧
      deriv (pulseG1 R₀ S_e K r_e) 0 ≤ R₀ * (∫ v, r_e v) := by
  have hK_bdd : ∀ z, ‖K z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_of_nonneg (by
      rcases le_or_gt z 0 with hz | hz
      · rw [hK_nonpos z hz]
      · exact (hK_pos z hz).le)]
    exact hK_le_one z
  have hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ 1 := fun z hz ↦ by
    rw [Real.norm_of_nonneg (by rw [← (hK_deriv z hz).deriv]; exact hK_mono.deriv_nonneg)]
    exact hK'_le_one z hz
  rw [(hasDerivAt_pulseG1 hK_nonpos hK_cont hK_bdd hK_deriv hK'_bdd hr_int 0).deriv]
  exact pulseG1_deriv_zero_bounds hR₀ hK_nonpos hK_cont hK_pos hK_mono hK_deriv hK'_le_one
    hr_pos hr_int

/-! ### Traveling Pulse Speed Lower Bound -/

/-- The trailing-edge characteristic quadratic `ε^2 γ^2 + c γ + (R₀ S_e - 1) = 0` has a unique
positive real root whenever `ε > 0` and `R₀ S_e - 1 < 0`. -/
theorem existsUnique_pos_root_trailing {ε c R₀ S_e : ℝ}
    (hε : 0 < ε) (hneg : R₀ * S_e - 1 < 0) :
    ∃! γ : ℝ, 0 < γ ∧ ε ^ 2 * γ ^ 2 + c * γ + (R₀ * S_e - 1) = 0 := by
  let Δ : ℝ := c ^ 2 - 4 * ε ^ 2 * (R₀ * S_e - 1)
  have hΔ_gt : c ^ 2 < Δ := by dsimp [Δ]; nlinarith [sq_pos_of_pos hε]
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg c) hΔ_gt
  have hsqrt_gt : |c| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hΔ_gt
  let γ₀ : ℝ := (-c + Real.sqrt Δ) / (2 * ε ^ 2)
  have hγ₀_pos : 0 < γ₀ := div_pos (by linarith [neg_le_abs c, le_abs_self c]) (by positivity)
  have hγ₀_root : ε ^ 2 * γ₀ ^ 2 + c * γ₀ + (R₀ * S_e - 1) = 0 := by
    dsimp [γ₀]; have hsq := Real.sq_sqrt hΔ_pos.le; field_simp [hε.ne']; nlinarith [hsq]
  refine ⟨γ₀, ⟨hγ₀_pos, hγ₀_root⟩, fun γ ⟨hγ_pos, hγ_root⟩ ↦ ?_⟩
  rcases mul_eq_zero.mp (by linarith : (ε ^ 2 * (γ + γ₀) + c) * (γ - γ₀) = 0) with hlin | hdiff
  · have hγ₀_mul : 2 * ε ^ 2 * γ₀ = -c + Real.sqrt Δ := by dsimp [γ₀]; field_simp [hε.ne']
    linarith [mul_pos (sq_pos_of_pos hε) hγ_pos,
      (by linarith [neg_abs_le c, hsqrt_gt] : 0 < c + Real.sqrt Δ)]
  · exact sub_eq_zero.mp hdiff

/-- The leading-edge characteristic quadratic `ε^2 γ^2 + c γ + (R₀ (1 - I_e) - 1) = 0` has a
real root if and only if `c ≥ asySpeed ε R₀ I_e`. -/
theorem exists_root_leading_iff {ε c R₀ I_e : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) (hpos : 0 ≤ R₀ * (1 - I_e) - 1) :
    (∃ γ : ℝ, ε ^ 2 * γ ^ 2 + c * γ + (R₀ * (1 - I_e) - 1) = 0) ↔
      asySpeed ε R₀ I_e ≤ c := by
  rw [asySpeed_apply, minWaveSpeedBase_apply]
  constructor
  · rintro ⟨γ, hγ⟩
    have hdisc : 4 * ε ^ 2 * (R₀ * (1 - I_e) - 1) ≤ c ^ 2 := by
      have hsq : (2 * ε ^ 2 * γ + c) ^ 2 = c ^ 2 - 4 * ε ^ 2 * (R₀ * (1 - I_e) - 1) := by
        linear_combination 4 * ε ^ 2 * hγ
      nlinarith [sq_nonneg (2 * ε ^ 2 * γ + c)]
    have hsq_le : (ε * (2 * Real.sqrt (R₀ * (1 - I_e) - 1))) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos]; linarith
    exact (abs_le_of_sq_le_sq' hsq_le hc).2
  · intro hc_ge
    have hsq_le : (ε * (2 * Real.sqrt (R₀ * (1 - I_e) - 1))) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc_ge 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos] at hsq_le
    let Δ : ℝ := c ^ 2 - 4 * ε ^ 2 * (R₀ * (1 - I_e) - 1)
    refine ⟨(-c - Real.sqrt Δ) / (2 * ε ^ 2), ?_⟩
    have hsq := Real.sq_sqrt (by dsimp [Δ]; linarith : 0 ≤ Δ)
    field_simp [hε.ne']; nlinarith [hsq]

/-- When `c > 0` and `R₀ (1 - I_e) - 1 > 0`, the leading-edge characteristic quadratic has a
negative real root if and only if `c ≥ asySpeed ε R₀ I_e`. -/
theorem exists_neg_root_leading_iff {ε c R₀ I_e : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hpos : 0 < R₀ * (1 - I_e) - 1) :
    (∃ γ : ℝ, γ < 0 ∧ ε ^ 2 * γ ^ 2 + c * γ + (R₀ * (1 - I_e) - 1) = 0) ↔
      asySpeed ε R₀ I_e ≤ c := by
  refine ⟨fun ⟨γ, _, hγ⟩ ↦ (exists_root_leading_iff hε hc.le hpos.le).mp ⟨γ, hγ⟩, fun hc_ge ↦ ?_⟩
  rcases (exists_root_leading_iff hε hc.le hpos.le).mpr hc_ge with ⟨γ, hγ⟩
  have hcγ : c * γ < 0 := by nlinarith [sq_nonneg γ, sq_nonneg ε]
  exact ⟨γ, (mul_neg_iff.mp hcγ).elim (fun h ↦ h.2) (fun h ↦ (not_lt.mpr h.1.le hc).elim), hγ⟩

/-- Rescaled marginal wave speed `minWaveSpeedBase R₀` is strictly decreasing on `[0, 1 - 1 / R₀]`
for `R₀ > 0`. -/
theorem strictAntiOn_minWaveSpeedBase {R₀ : ℝ} (hR₀ : 0 < R₀) :
    StrictAntiOn (minWaveSpeedBase R₀) (Set.Icc 0 (1 - 1 / R₀)) := fun x hx y hy hxy ↦ by
  rw [minWaveSpeedBase_apply, minWaveSpeedBase_apply]
  have hy_nonneg : 0 ≤ R₀ * (1 - y) - 1 := by
    linarith [(div_le_iff₀' hR₀).mp (by linarith [hy.2] : 1 / R₀ ≤ 1 - y)]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hy_nonneg (by nlinarith)) two_pos

/-- Marginal stability speed `asySpeed ε R₀` is strictly decreasing on `[0, 1 - 1 / R₀]` for
`ε > 0` and `R₀ > 0`. -/
theorem strictAntiOn_asySpeed {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀) :
    StrictAntiOn (asySpeed ε R₀) (Set.Icc 0 (1 - 1 / R₀)) := fun x hx y hy hxy ↦ by
  rw [asySpeed_apply, asySpeed_apply]
  exact mul_lt_mul_of_pos_left (strictAntiOn_minWaveSpeedBase hR₀ hx hy hxy) hε

end

end Papers.arxiv_2609_30515
