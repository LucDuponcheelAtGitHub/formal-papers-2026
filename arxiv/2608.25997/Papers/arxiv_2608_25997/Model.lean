module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.MeasureTheory.OptimalTransport.QuantileCovering
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import PaperLib.Probability.Density.Convolution
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Local Differential Privacy, Laplace Convolution Model, and NPMLE Existence

Formalizes Section 2 and the 1D $W_1$-CDF identity (Eq. (8)) of Yifei Xiong, Nianqiao Phyllis Ju,
and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise"
(`arXiv:2608.25997`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **LDP (Eq. (1), Proposition 2.2)**: `SatisfiesLDP`,
   `satisfiesLDP_of_density_le`, `laplaceMechanism_satisfiesLDP`,
   `laplaceMechanism_isDifferentiallyPrivate`.
2. **Laplace convolution model (Eq. (2), Eq. (3))**:
   `laplaceKernel`, `mixtureDensity`, `mixtureMeasure`, `mixtureCdf` on
   `MeasureTheory.WassersteinIcc 1 (-a) a`.
3. **1D $W_1$ identity (Eq. (8))**:
   `wassersteinDist_eq_lintegral_enorm_cdf_sub`, `wassersteinDist_eq_integral_abs_cdf_sub`.
4. **NPMLE (Eq. (4))**: `finsetMixture`, `laplaceLogLik`, `IsNPMLE`,
   `exists_isNPMLE_finsetMixture`, `exists_isNPMLE` via Hahn–Banach separation and Carathéodory.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Local differential privacy and the Laplace mechanism -/

section LocalDifferentialPrivacy

/-- A mechanism `K : Θ → Measure X` satisfies `ε`-local differential privacy (`ε`-LDP) if `K θ₁`
and `K θ₂` are `(ε, 0)`-indistinguishable for all `θ₁ θ₂ : Θ`. -/
def SatisfiesLDP {Θ X : Type*} [MeasurableSpace X] (ε : ℝ) (K : Θ → Measure X) : Prop :=
  ∀ θ₁ θ₂ : Θ, InformationTheory.IsApproxIndistinguishable ε 0 (K θ₁) (K θ₂)

/-- Definitional unfolding of `SatisfiesLDP`. -/
theorem satisfiesLDP_def {Θ X : Type*} [MeasurableSpace X] (ε : ℝ) (K : Θ → Measure X) :
    SatisfiesLDP ε K =
      ∀ θ₁ θ₂ : Θ, InformationTheory.IsApproxIndistinguishable ε 0 (K θ₁) (K θ₂) := by rfl

/-- Characterization of `SatisfiesLDP` via finiteness and likelihood-ratio bounds on events. -/
theorem satisfiesLDP_iff_measure_ne_top {Θ X : Type*} [MeasurableSpace X] (ε : ℝ)
    (K : Θ → Measure X) :
    SatisfiesLDP ε K ↔ (∀ θ : Θ, K θ Set.univ ≠ ⊤) ∧
      ∀ θ₁ θ₂ : Θ, ∀ S : Set X, MeasurableSet S → (K θ₁).real S ≤ Real.exp ε * (K θ₂).real S := by
  refine ⟨fun h ↦ ⟨fun θ ↦ (h θ θ).measure_univ_ne_top_left, fun θ₁ θ₂ S hS ↦ ?_⟩, ?_⟩
  · simpa using ((h θ₁ θ₂).approxIndistinguishableReal hS).1
  · rintro ⟨hfin, hle⟩ θ₁ θ₂
    rw [InformationTheory.isApproxIndistinguishable_iff]
    refine ⟨hfin θ₁, hfin θ₂, fun S hS ↦ ?_⟩
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨hle θ₁ θ₂ S hS, hle θ₂ θ₁ S hS⟩

/-- Eventwise probability-ratio characterization of `SatisfiesLDP` for finite-measure mechanisms. -/
@[simp]
theorem satisfiesLDP_iff {Θ X : Type*} [MeasurableSpace X] (ε : ℝ) (K : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (K θ)] :
    SatisfiesLDP ε K ↔
      ∀ θ₁ θ₂ : Θ, ∀ S : Set X, MeasurableSet S → (K θ₁).real S ≤ Real.exp ε * (K θ₂).real S := by
  rw [satisfiesLDP_iff_measure_ne_top]
  exact and_iff_right fun θ ↦ measure_ne_top (K θ) Set.univ

/-- Monotonicity of `SatisfiesLDP` in the privacy budget `ε`. -/
theorem SatisfiesLDP.mono {Θ X : Type*} [MeasurableSpace X] {ε₁ ε₂ : ℝ} {K : Θ → Measure X}
    (h : SatisfiesLDP ε₁ K) (hε : ε₁ ≤ ε₂) : SatisfiesLDP ε₂ K :=
  fun θ₁ θ₂ ↦ (h θ₁ θ₂).mono hε le_rfl

/-- Pointwise density-ratio sufficient condition for `ε`-local differential privacy. -/
theorem satisfiesLDP_of_density_le {Θ X : Type*} [MeasurableSpace X]
    (ν : Measure X) {K : Θ → Measure X} (q : Θ → X → ℝ) {ε : ℝ}
    (hfin : ∀ θ, IsFiniteMeasure (K θ))
    (hK : ∀ θ, K θ = ν.withDensity (fun x ↦ ENNReal.ofReal (q θ x)))
    (hq : ∀ θ₁ θ₂ x, q θ₁ x ≤ Real.exp ε * q θ₂ x) : SatisfiesLDP ε K := by
  have : ∀ θ, IsFiniteMeasure (K θ) := hfin
  rw [satisfiesLDP_iff]; intro θ₁ θ₂ S _
  have hle : K θ₁ ≤ ENNReal.ofReal (Real.exp ε) • K θ₂ := by
    rw [hK θ₁, hK θ₂, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    exact withDensity_mono (ae_of_all ν fun x ↦
      (ENNReal.ofReal_le_ofReal (hq θ₁ θ₂ x)).trans_eq (ENNReal.ofReal_mul (Real.exp_nonneg ε)))
  have hS_le : K θ₁ S ≤ ENNReal.ofReal (Real.exp ε) * K θ₂ S := by
    simpa [smul_apply, smul_eq_mul] using hle S
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (K θ₂) S)) hS_le

/-- Adding location `θ` to centered `Lap(0, b)` noise yields `Lap(θ, b)`. -/
theorem laplaceMeasure_map_add_left (θ b : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 b).map (fun z ↦ θ + z) =
      TauCeti.Probability.laplaceMeasure θ b := by
  rw [show (fun z : ℝ ↦ θ + z) = (· + θ) from funext fun z ↦ add_comm θ z,
    TauCeti.Probability.laplaceMeasure_map_add_const, zero_add]

/-- The additive Laplace mechanism `θ ↦ Lap(θ, b)` on `[-a, a]` satisfies `(2 * a / b)`-LDP. -/
theorem laplaceMechanism_satisfiesLDP {a b : ℝ} (hb : 0 < b) :
    SatisfiesLDP (2 * a / b)
      (fun θ : Set.Icc (-a) a ↦ TauCeti.Probability.laplaceMeasure (θ : ℝ) b) := fun θ₁ θ₂ ↦ by
  have habs : |(θ₁ : ℝ) - (θ₂ : ℝ)| ≤ 2 * a :=
    abs_sub_le_iff.mpr ⟨by linarith [θ₁.2.2, θ₂.2.1], by linarith [θ₂.2.2, θ₁.2.1]⟩
  exact (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb (θ₁ : ℝ) (θ₂ : ℝ)).mono
    (div_le_div_of_nonneg_right habs hb.le) le_rfl

/-- Pushforward formulation `θ ↦ θ + Z` (`Z ~ Lap(0, b)`) of the `(2 * a / b)`-LDP guarantee. -/
theorem laplaceMechanism_map_satisfiesLDP {a b : ℝ} (hb : 0 < b) :
    SatisfiesLDP (2 * a / b) (fun θ : Set.Icc (-a) a ↦
      (TauCeti.Probability.laplaceMeasure 0 b).map (fun z ↦ (θ : ℝ) + z)) := by
  simpa [laplaceMeasure_map_add_left] using laplaceMechanism_satisfiesLDP (a := a) hb

/-- Differential privacy formulation for `n = 1` of the scalar Laplace mechanism on `[-a, a]`. -/
theorem laplaceMechanism_isDifferentiallyPrivate {a b : ℝ} (hb : 0 < b) :
    InformationTheory.IsDifferentiallyPrivate
      (fun θ : Fin 1 → Set.Icc (-a) a ↦ TauCeti.Probability.laplaceMeasure (θ 0 : ℝ) b)
      (2 * a / b) 0 := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  exact fun θ₁ θ₂ _ ↦ laplaceMechanism_satisfiesLDP hb (θ₁ 0) (θ₂ 0)

end LocalDifferentialPrivacy

/-! ### 2. Laplace kernel, mixture density, mixture measure, and mixture CDF -/

section LaplaceMixtureModel

/-- Centered Laplace density kernel `f_b(z) = (2b)⁻¹ exp(-|z|/b)` for `b > 0` (`0` for `b ≤ 0`). -/
def laplaceKernel (b z : ℝ) : ℝ := TauCeti.Probability.laplacePDFReal 0 b z

/-- Definitional unfolding of `laplaceKernel`. -/
theorem laplaceKernel_def (b z : ℝ) :
    laplaceKernel b z = TauCeti.Probability.laplacePDFReal 0 b z := by rfl

/-- Explicit formula for `laplaceKernel` at positive scale `b > 0`. -/
@[simp]
theorem laplaceKernel_of_pos {b : ℝ} (hb : 0 < b) (z : ℝ) :
    laplaceKernel b z = (2 * b)⁻¹ * Real.exp (-|z| / b) := by simp [laplaceKernel, hb]

/-- Degeneration of `laplaceKernel` for nonpositive scale `b ≤ 0`. -/
@[simp]
theorem laplaceKernel_of_nonpos {b : ℝ} (hb : b ≤ 0) (z : ℝ) : laplaceKernel b z = 0 := by
  simp [laplaceKernel, hb]

/-- Nonnegativity of `laplaceKernel`. -/
theorem laplaceKernel_nonneg (b z : ℝ) : 0 ≤ laplaceKernel b z :=
  TauCeti.Probability.laplacePDFReal_nonneg 0 b z

/-- Strict positivity of `laplaceKernel` when `b > 0`. -/
theorem laplaceKernel_pos {b : ℝ} (hb : 0 < b) (z : ℝ) : 0 < laplaceKernel b z :=
  TauCeti.Probability.laplacePDFReal_pos hb 0 z

/-- Symmetry of `laplaceKernel` around `0`. -/
@[simp]
theorem laplaceKernel_neg (b z : ℝ) : laplaceKernel b (-z) = laplaceKernel b z := by
  by_cases hb : 0 < b <;> [simp [hb]; simp [not_lt.mp hb]]

/-- Translating `laplaceKernel b` recovers the shifted Laplace density `laplacePDFReal θ b x`. -/
theorem laplaceKernel_sub (b x θ : ℝ) :
    laplaceKernel b (x - θ) = TauCeti.Probability.laplacePDFReal θ b x := by
  by_cases hb : 0 < b <;> [simp [hb]; simp [not_lt.mp hb]]

/-- Global upper bound `laplaceKernel b z ≤ (2 * b)⁻¹` for `b > 0`. -/
theorem laplaceKernel_le {b : ℝ} (hb : 0 < b) (z : ℝ) : laplaceKernel b z ≤ (2 * b)⁻¹ := by
  rw [laplaceKernel_of_pos hb]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg z)) hb.le))

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v with H
  · rw [abs_sub_comm (Real.exp (-u)), abs_sub_comm u v]; exact H hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
    abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
  have h5 : 0 ≤ 1 - Real.exp (-(v - u)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv)))
  rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)) h1 h5 zero_le_one).trans_eq
    (one_mul _)

/-- Global Lipschitz bound for `laplaceKernel b` at scale `b > 0`. -/
theorem laplaceKernel_lipschitz {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |laplaceKernel b x - laplaceKernel b y| ≤ (2 * b ^ 2)⁻¹ * |x - y| := by
  rw [laplaceKernel_of_pos hb, laplaceKernel_of_pos hb, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * b))]
  have hexp : |Real.exp (-|x| / b) - Real.exp (-|y| / b)| ≤ |(|x| / b) - (|y| / b)| := by
    simpa [neg_div] using abs_exp_neg_sub_exp_neg_le
      (div_nonneg (abs_nonneg x) hb.le) (div_nonneg (abs_nonneg y) hb.le)
  have hdiv : |(|x| / b) - (|y| / b)| ≤ |x - y| / b := by
    rw [← sub_div, abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) hb.le
  exact (mul_le_mul_of_nonneg_left (hexp.trans hdiv) (by positivity)).trans_eq
    (by field_simp [hb.ne'])

/-- Continuity of `laplaceKernel b` on `ℝ`. -/
theorem continuous_laplaceKernel (b : ℝ) : Continuous (laplaceKernel b) := by
  by_cases hb : 0 < b
  · rw [show laplaceKernel b = fun z ↦ (2 * b)⁻¹ * Real.exp (-|z| / b) from
      funext (laplaceKernel_of_pos hb)]; fun_prop
  · rw [show laplaceKernel b = fun _ ↦ (0 : ℝ) from funext (laplaceKernel_of_nonpos (not_lt.mp hb))]
    exact continuous_const

/-- Measurability of `laplaceKernel b`. -/
@[fun_prop]
theorem measurable_laplaceKernel (b : ℝ) : Measurable (laplaceKernel b) :=
  (continuous_laplaceKernel b).measurable

/-- Lebesgue integrability of `laplaceKernel b`. -/
theorem integrable_laplaceKernel (b : ℝ) : Integrable (laplaceKernel b) :=
  TauCeti.Probability.integrable_laplacePDFReal (b := b) 0

/-- Total integral of `laplaceKernel b` equals `1` when `b > 0`. -/
theorem integral_laplaceKernel {b : ℝ} (hb : 0 < b) : ∫ z, laplaceKernel b z = 1 :=
  TauCeti.Probability.integral_laplacePDFReal hb 0

/-- Mixture density `m_g(x) = ∫ θ, f_b(x - θ) ∂g` induced by a latent distribution `g` on
`[-a, a]`. -/
def mixtureDensity {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) : ℝ :=
  ∫ θ, laplaceKernel b (x - θ) ∂g.toMeasure

/-- Definitional unfolding of `mixtureDensity`. -/
theorem mixtureDensity_def {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureDensity b g x = ∫ θ, laplaceKernel b (x - θ) ∂g.toMeasure := by rfl

/-- Set-integral representation of `mixtureDensity` over `Set.Icc (-a) a`. -/
theorem mixtureDensity_eq_setIntegral {a : ℝ} (b : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureDensity b g x = ∫ θ in Set.Icc (-a) a, laplaceKernel b (x - θ) ∂g.toMeasure := by
  rw [mixtureDensity_def, ← setIntegral_univ]
  exact setIntegral_congr_set (ae_eq_univ.mpr (ae_iff.mp g.ae_mem_Icc)).symm

/-- For nonpositive noise scale `b ≤ 0`, `mixtureDensity` vanishes identically. -/
theorem mixtureDensity_of_nonpos {a b : ℝ} (hb : b ≤ 0)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) : mixtureDensity b g x = 0 := by
  simp [mixtureDensity_def, hb]

private lemma integrable_laplaceKernel_sub {a : ℝ} (b : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    Integrable (fun θ ↦ laplaceKernel b (x - θ)) g.toMeasure := by
  by_cases hb : 0 < b
  · refine Integrable.of_bound
      ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (2 * b)⁻¹ (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _
  · simp_rw [laplaceKernel_of_nonpos (not_lt.mp hb)]; exact integrable_zero _ _ _

/-- Nonnegativity of `mixtureDensity`. -/
theorem mixtureDensity_nonneg {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a)
    (x : ℝ) : 0 ≤ mixtureDensity b g x :=
  integral_nonneg fun θ ↦ laplaceKernel_nonneg b (x - θ)

/-- Explicit uniform-in-`g` pointwise lower bound on `mixtureDensity` for `b > 0`. -/
theorem mixtureDensity_ge {a b : ℝ} (hb : 0 < b) (g : MeasureTheory.WassersteinIcc 1 (-a) a)
    (x : ℝ) : (2 * b)⁻¹ * Real.exp (-(|x| + a) / b) ≤ mixtureDensity b g x := by
  have hae : ∀ᵐ θ ∂g.toMeasure,
      (2 * b)⁻¹ * Real.exp (-(|x| + a) / b) ≤ laplaceKernel b (x - θ) := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    rw [laplaceKernel_of_pos hb]
    have hθ_abs : |x - θ| ≤ |x| + a := (abs_sub x θ).trans (add_le_add le_rfl (abs_le.mpr hθ))
    gcongr
  simpa [mixtureDensity_def] using integral_mono_ae
    (integrable_const ((2 * b)⁻¹ * Real.exp (-(|x| + a) / b)))
    (integrable_laplaceKernel_sub b g x) hae

/-- Strict positivity of `mixtureDensity` everywhere when `b > 0`. -/
theorem mixtureDensity_pos {a b : ℝ} (hb : 0 < b) (g : MeasureTheory.WassersteinIcc 1 (-a) a)
    (x : ℝ) : 0 < mixtureDensity b g x :=
  lt_of_lt_of_le (by positivity) (mixtureDensity_ge hb g x)

/-- Global upper bound `mixtureDensity b g x ≤ (2 * b)⁻¹` when `b > 0`. -/
theorem mixtureDensity_le {a b : ℝ} (hb : 0 < b) (g : MeasureTheory.WassersteinIcc 1 (-a) a)
    (x : ℝ) : mixtureDensity b g x ≤ (2 * b)⁻¹ := by
  simpa [mixtureDensity_def] using integral_mono (integrable_laplaceKernel_sub b g x)
    (integrable_const ((2 * b)⁻¹)) fun θ ↦ laplaceKernel_le hb (x - θ)

/-- Global Lipschitz bound for `mixtureDensity b g` at positive scale `b > 0`. -/
theorem mixtureDensity_lipschitz {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x y : ℝ) :
    |mixtureDensity b g x - mixtureDensity b g y| ≤ (2 * b ^ 2)⁻¹ * |x - y| := by
  rw [mixtureDensity_def, mixtureDensity_def,
    ← integral_sub (integrable_laplaceKernel_sub b g x) (integrable_laplaceKernel_sub b g y)]
  have hnorm : |∫ θ, (laplaceKernel b (x - θ) - laplaceKernel b (y - θ)) ∂g.toMeasure| ≤
      ∫ θ, |laplaceKernel b (x - θ) - laplaceKernel b (y - θ)| ∂g.toMeasure := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun θ ↦ laplaceKernel b (x - θ) - laplaceKernel b (y - θ))
  refine hnorm.trans ?_
  have hc : ∫ _ : ℝ, (2 * b ^ 2)⁻¹ * |x - y| ∂g.toMeasure = (2 * b ^ 2)⁻¹ * |x - y| := by simp
  rw [← hc]
  refine integral_mono
    ((integrable_laplaceKernel_sub b g x).sub (integrable_laplaceKernel_sub b g y)).norm
    (integrable_const _) fun θ ↦ ?_
  simpa [sub_sub_sub_cancel_right] using laplaceKernel_lipschitz hb (x - θ) (y - θ)

/-- Continuity of `mixtureDensity b g` on `ℝ`. -/
theorem continuous_mixtureDensity {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Continuous (mixtureDensity b g) := by
  by_cases hb : 0 < b
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε * (2 * b ^ 2), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hpos : (0 : ℝ) < 2 * b ^ 2 := by positivity
    calc |mixtureDensity b g y - mixtureDensity b g x| ≤ (2 * b ^ 2)⁻¹ * |y - x| :=
          mixtureDensity_lipschitz hb g y x
      _ < (2 * b ^ 2)⁻¹ * (ε * (2 * b ^ 2)) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hpos)
      _ = ε := by field_simp [hpos.ne']
  · rw [show mixtureDensity b g = 0 from funext (mixtureDensity_of_nonpos (not_lt.mp hb) g)]
    exact continuous_zero

/-- Measurability of `mixtureDensity b g`. -/
@[fun_prop]
theorem measurable_mixtureDensity {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Measurable (mixtureDensity b g) :=
  (continuous_mixtureDensity b g).measurable

/-- Privatized observation measure `g ∗ Lap(0, b)` on `ℝ`. -/
def mixtureMeasure {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) : Measure ℝ :=
  g.toMeasure ∗ TauCeti.Probability.laplaceMeasure 0 b

/-- Definitional unfolding of `mixtureMeasure`. -/
theorem mixtureMeasure_def {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    mixtureMeasure b g = g.toMeasure ∗ TauCeti.Probability.laplaceMeasure 0 b := by rfl

/-- When `b > 0`, `mixtureMeasure b g` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mixtureMeasure {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : IsProbabilityMeasure (mixtureMeasure b g) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [mixtureMeasure_def]; infer_instance

/-- `mixtureMeasure b g` has Lebesgue density `x ↦ ENNReal.ofReal (mixtureDensity b g x)`. -/
theorem mixtureMeasure_eq_withDensity {a : ℝ} (b : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    mixtureMeasure b g = volume.withDensity (fun x ↦ ENNReal.ofReal (mixtureDensity b g x)) := by
  have hfin : IsFiniteMeasure (TauCeti.Probability.laplaceMeasure 0 b) := by
    by_cases hb : 0 < b
    · have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0; infer_instance
    · rw [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]; infer_instance
  rw [mixtureMeasure_def, Measure.conv_comm, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    ProbabilityTheory.conv_withDensity_measure_eq
      (TauCeti.Probability.measurable_laplacePDF 0 b).aemeasurable g.toMeasure]
  congr 1; ext x
  rw [mixtureDensity_def, ofReal_integral_eq_lintegral_ofReal (integrable_laplaceKernel_sub b g x)
    (ae_of_all _ fun θ ↦ laplaceKernel_nonneg b (x - θ))]
  exact lintegral_congr fun θ ↦ by rw [TauCeti.Probability.laplacePDF_eq_ofReal, laplaceKernel_def]

/-- Radon–Nikodym derivative of `mixtureMeasure b g` with respect to Lebesgue measure. -/
theorem rnDeriv_mixtureMeasure {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    (mixtureMeasure b g).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (mixtureDensity b g x) := by
  rw [mixtureMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_mixtureDensity b g).ennreal_ofReal

/-- Lebesgue integrability of `mixtureDensity b g` on `ℝ`. -/
theorem integrable_mixtureDensity {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (mixtureDensity b g) := by
  by_cases hb : 0 < b
  · have := isProbabilityMeasure_mixtureMeasure hb g
    exact TauCeti.Probability.integrable_of_eq_withDensity (mixtureMeasure_eq_withDensity b g)
      (measurable_mixtureDensity b g).aemeasurable (ae_of_all _ (mixtureDensity_nonneg b g))
  · rw [show mixtureDensity b g = 0 from funext (mixtureDensity_of_nonpos (not_lt.mp hb) g)]
    exact integrable_zero _ _ _

/-- Total Lebesgue integral of `mixtureDensity b g` equals `1` when `b > 0`. -/
theorem integral_mixtureDensity {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : ∫ x, mixtureDensity b g x = 1 := by
  have := isProbabilityMeasure_mixtureMeasure hb g
  rw [← show ∫ _ : ℝ, (1 : ℝ) ∂mixtureMeasure b g = 1 from by simp, mixtureMeasure_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal (measurable_mixtureDensity b g).aemeasurable
      (ae_of_all _ (mixtureDensity_nonneg b g))]
  simp

/-- Cumulative distribution function `M_g` of `mixtureMeasure b g`. -/
def mixtureCdf {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (mixtureMeasure b g) x

/-- Definitional unfolding of `mixtureCdf`. -/
theorem mixtureCdf_def {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureCdf b g x = ProbabilityTheory.cdf (mixtureMeasure b g) x := by rfl

/-- `mixtureCdf b g` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_mixtureCdf {a : ℝ} (b : ℝ) (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    ProbabilityTheory.IsCdf (mixtureCdf b g) :=
  ProbabilityTheory.isCdf_cdf (mixtureMeasure b g)

/-- Continuity of `mixtureCdf b g` when `b > 0`. -/
theorem continuous_mixtureCdf {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : Continuous (mixtureCdf b g) := by
  have := isProbabilityMeasure_mixtureMeasure hb g
  have hac : mixtureMeasure b g ≪ volume := by
    rw [mixtureMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have : NullSingletonClass (mixtureMeasure b g) := ⟨fun x ↦ hac (measure_singleton x)⟩
  exact Measure.continuous_cdf_of_noAtoms (mixtureMeasure b g)

/-- Integral against the latent measure `g`: `M_g(x) = ∫ θ, F_b(x - θ) dg(θ)`. -/
theorem mixtureCdf_eq_integral_cdf_laplace {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureCdf b g x =
      ∫ θ, ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b) (x - θ) ∂g.toMeasure := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [mixtureCdf_def, mixtureMeasure_def, Measure.cdf_conv]

/-- Convolution formula `M_g(x) = ∫ y, G(x - y) * f_b(y) dy` for the privatized CDF. -/
theorem mixtureCdf_eq_integral_cdf {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureCdf b g x = ∫ y, g.cdf (x - y) * laplaceKernel b y := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [mixtureCdf_def, mixtureMeasure_def, Measure.conv_comm,
    Measure.cdf_conv (TauCeti.Probability.laplaceMeasure 0 b) g.toMeasure x,
    TauCeti.Probability.integral_laplaceMeasure_eq]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm, laplaceKernel_def, g.cdf_apply])

/-- Half-line density integral representation `M_g(x) = ∫ t in Set.Iic x, m_g(t) dt`. -/
theorem mixtureCdf_eq_setIntegral_Iic {a b : ℝ} (hb : 0 < b)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureCdf b g x = ∫ t in Set.Iic x, mixtureDensity b g t := by
  have := isProbabilityMeasure_mixtureMeasure hb g
  rw [mixtureCdf_def, cdf_eq_real, mixtureMeasure_eq_withDensity, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mixtureDensity b g).integrableOn
      (ae_of_all _ fun t ↦ mixtureDensity_nonneg b g t),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ mixtureDensity_nonneg b g t)]

end LaplaceMixtureModel

/-! ### 3. One-dimensional 1-Wasserstein CDF identity -/

section WassersteinOneCdfIdentity

/-- For `μ : WassersteinIcc p a b` and `b ≤ x`, `μ.cdf x = 1`. -/
theorem wassersteinIcc_cdf_eq_one_of_le {p : ℝ≥0∞} {a b : ℝ}
    (μ : MeasureTheory.WassersteinIcc p a b) {x : ℝ} (hx : b ≤ x) : μ.cdf x = 1 :=
  le_antisymm (μ.isCdf_cdf.le_one x) (μ.cdf_right_eq_one ▸ μ.isCdf_cdf.monotone hx)

/-- The difference `g₁.cdf - g₂.cdf` of two laws supported on `[-a, a]` is Lebesgue integrable. -/
theorem integrable_cdf_sub {a : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ g₁.cdf x - g₂.cdf x) := by
  have hmeas := g₁.isCdf_cdf.monotone.measurable.sub g₂.isCdf_cdf.monotone.measurable
  have hsupp : IntegrableOn (fun x : ℝ ↦ g₁.cdf x - g₂.cdf x) (Set.Icc (-a) a) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Icc]) hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]; constructor <;> linarith [g₁.isCdf_cdf.nonneg x,
      g₁.isCdf_cdf.le_one x, g₂.isCdf_cdf.nonneg x, g₂.isCdf_cdf.le_one x]
  rw [show (fun x : ℝ ↦ g₁.cdf x - g₂.cdf x) =
      (Set.Icc (-a) a).indicator (fun x : ℝ ↦ g₁.cdf x - g₂.cdf x) from by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rcases not_and_or.mp (Set.mem_Icc.not.mp hx) with h | h
      · rw [g₁.cdf_eq_zero_of_lt (not_le.mp h), g₂.cdf_eq_zero_of_lt (not_le.mp h), sub_self]
      · rw [wassersteinIcc_cdf_eq_one_of_le g₁ (not_le.mp h).le,
          wassersteinIcc_cdf_eq_one_of_le g₂ (not_le.mp h).le, sub_self]]
  exact hsupp.integrable_indicator measurableSet_Icc

/-- The absolute CDF difference `x ↦ |g₁.cdf x - g₂.cdf x|` is Lebesgue integrable. -/
theorem integrable_abs_cdf_sub {a : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Integrable (fun x : ℝ ↦ |g₁.cdf x - g₂.cdf x|) :=
  (integrable_cdf_sub g₁ g₂).abs

/-- Extended 1-Wasserstein distance identity `edist g₁ g₂ = ∫⁻ x, ‖g₁.cdf x - g₂.cdf x‖ₑ`. -/
theorem wassersteinEDist_eq_lintegral_enorm_cdf_sub {a : ℝ}
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    edist g₁ g₂ = ∫⁻ x : ℝ, ‖g₁.cdf x - g₂.cdf x‖ₑ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [MeasureTheory.WassersteinIcc.edist_def, TauCeti.WassersteinSpace.edist_def]
  exact TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub g₁.toMeasure g₂.toMeasure

/-- Real 1-Wasserstein distance as `.toReal` of the CDF `lintegral`. -/
theorem wassersteinDist_eq_lintegral_enorm_cdf_sub {a : ℝ}
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    dist g₁ g₂ = (∫⁻ x : ℝ, ‖g₁.cdf x - g₂.cdf x‖ₑ).toReal := by
  rw [← wassersteinEDist_eq_lintegral_enorm_cdf_sub, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- One-dimensional Kantorovich–Vallender identity `W₁(g₁, g₂) = ∫ x, |G₁(x) - G₂(x)| dx` on
`MeasureTheory.WassersteinIcc 1 (-a) a`. -/
theorem wassersteinDist_eq_integral_abs_cdf_sub {a : ℝ}
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    dist g₁ g₂ = ∫ x : ℝ, |g₁.cdf x - g₂.cdf x| := by
  have hof : ENNReal.ofReal (∫ x : ℝ, |g₁.cdf x - g₂.cdf x|) =
      ∫⁻ x : ℝ, ‖g₁.cdf x - g₂.cdf x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_cdf_sub g₁ g₂)
      (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs _).symm
  rw [wassersteinDist_eq_lintegral_enorm_cdf_sub, ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

end WassersteinOneCdfIdentity

/-! ### 4. Finite mixtures, NPMLE definition, and existence -/

section NPMLEExistence

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (E : Set ℝ) : (∑ j ∈ s, μ j) E = ∑ j ∈ s, μ j E := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

private lemma integral_finset_sum_dirac {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w θ : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (f : ℝ → E) :
    ∫ x, f x ∂(∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (θ j)) =
      ∑ j : Fin m, w j • f (θ j) := by
  suffices hrec : ∀ s : Finset (Fin m),
      Integrable f (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (θ j)) ∧
        ∫ x, f x ∂(∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (θ j)) =
          ∑ j ∈ s, w j • f (θ j) from (hrec Finset.univ).2
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (θ a)) :=
      (integrable_dirac (f := f) (a := θ a) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert ha]; refine ⟨ha_int.add_measure ih.1, ?_⟩
    rw [integral_add_measure ha_int ih.1, ih.2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw0 a), Finset.sum_insert ha]

private def finsetMixtureProba {m : ℕ} (θ w : Fin m → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) : ProbabilityMeasure ℝ :=
  ⟨∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (θ j), ⟨by
    rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw0 j), hw1, ENNReal.ofReal_one]⟩⟩

/-- Finite discrete mixture `∑ j, w_j δ_{θ_j}` in `MeasureTheory.WassersteinIcc 1 (-a) a`. -/
def finsetMixture {m : ℕ} {a : ℝ} (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) : MeasureTheory.WassersteinIcc 1 (-a) a :=
  let pμ : ProbabilityMeasure ℝ := finsetMixtureProba (fun j ↦ (θ j : ℝ)) w hw0 hw1
  have hcompl : (pμ : Measure ℝ) (Set.Icc (-a) a)ᶜ = 0 := by
    change (∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (θ j : ℝ)) (Set.Icc (-a) a)ᶜ = 0
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (θ j).2), mul_zero]
  have hmom := TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (-a)
    (Metric.isBounded_Icc (-a) a) (ae_iff.mpr hcompl)
  MeasureTheory.WassersteinIcc.mk (TauCeti.WassersteinSpace.mk pμ hmom) <| by
    rw [MeasureTheory.mem_wassersteinIccSet_iff,
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk pμ hmom)]
    exact hcompl

/-- Underlying Borel measure of `finsetMixture`. -/
@[simp]
theorem toMeasure_finsetMixture {m : ℕ} {a : ℝ} (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    (finsetMixture θ w hw0 hw1).toMeasure =
      ∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (θ j : ℝ) := by
  dsimp only [finsetMixture]
  rw [MeasureTheory.WassersteinIcc.toMeasure_mk, TauCeti.WassersteinSpace.coe_mk]; rfl

/-- Expectation of any real-valued function under `finsetMixture`. -/
theorem integral_finsetMixture {m : ℕ} {a : ℝ} (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(finsetMixture θ w hw0 hw1).toMeasure = ∑ j : Fin m, w j * f (θ j : ℝ) := by
  rw [toMeasure_finsetMixture]
  simpa [smul_eq_mul] using integral_finset_sum_dirac w (fun j ↦ (θ j : ℝ)) hw0 f

/-- Mixture density induced by `finsetMixture`. -/
@[simp]
theorem mixtureDensity_finsetMixture {m : ℕ} {a : ℝ} (b : ℝ) (θ : Fin m → Set.Icc (-a) a)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (x : ℝ) :
    mixtureDensity b (finsetMixture θ w hw0 hw1) x =
      ∑ j : Fin m, w j * laplaceKernel b (x - (θ j : ℝ)) := by
  rw [mixtureDensity_def, integral_finsetMixture]

/-- Cumulative distribution function of `finsetMixture`. -/
@[simp]
theorem cdf_finsetMixture {m : ℕ} {a : ℝ} (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (x : ℝ) :
    (finsetMixture θ w hw0 hw1).cdf x =
      ∑ j : Fin m, w j * (if (θ j : ℝ) ≤ x then 1 else 0) := by
  rw [MeasureTheory.WassersteinIcc.cdf_apply, cdf_eq_real, measureReal_def,
    toMeasure_finsetMixture, finset_sum_measure_apply]
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ w j * (if (θ j : ℝ) ≤ x then (1 : ℝ) else 0) :=
    fun j _ ↦ mul_nonneg (hw0 j) (by split_ifs <;> norm_num)
  have hsum : (∑ j : Fin m, (ENNReal.ofReal (w j) • Measure.dirac (θ j : ℝ)) (Set.Iic x)) =
      ENNReal.ofReal (∑ j : Fin m, w j * (if (θ j : ℝ) ≤ x then 1 else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : (θ j : ℝ) ≤ x <;> simp [h]
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- Laplace convolution log-likelihood `ℓ_n(g) = ∑ i, log m_g(X_i)`. -/
def laplaceLogLik {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : ℝ :=
  ∑ i : Fin n, Real.log (mixtureDensity b g (X i))

/-- Definitional unfolding of `laplaceLogLik`. -/
theorem laplaceLogLik_def {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    laplaceLogLik b X g = ∑ i : Fin n, Real.log (mixtureDensity b g (X i)) := by rfl

/-- Laplace log-likelihood of a finite discrete mixture `finsetMixture`. -/
theorem laplaceLogLik_finsetMixture {n m : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    laplaceLogLik b X (finsetMixture θ w hw0 hw1) =
      ∑ i : Fin n, Real.log (∑ j : Fin m, w j * laplaceKernel b (X i - (θ j : ℝ))) := by
  simp [laplaceLogLik_def]

/-- Predicate asserting that `g` is an NPMLE over `MeasureTheory.WassersteinIcc 1 (-a) a`. -/
def IsNPMLE {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : Prop :=
  ∀ g' : MeasureTheory.WassersteinIcc 1 (-a) a, laplaceLogLik b X g' ≤ laplaceLogLik b X g

/-- Definitional unfolding of `IsNPMLE`. -/
theorem isNPMLE_def {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsNPMLE b X g =
      ∀ g' : MeasureTheory.WassersteinIcc 1 (-a) a, laplaceLogLik b X g' ≤ laplaceLogLik b X g := by
  rfl

/-- Characterization of `IsNPMLE`. -/
@[simp]
theorem isNPMLE_iff {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsNPMLE b X g ↔
      ∀ g' : MeasureTheory.WassersteinIcc 1 (-a) a, laplaceLogLik b X g' ≤ laplaceLogLik b X g := by
  exact Iff.rfl

private lemma hasDerivAt_log_combo {n : ℕ} (yStar y : Fin n → ℝ) (hyStar : ∀ i, 0 < yStar i) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.log ((1 - t) * yStar i + t * y i))
      (∑ i : Fin n, (yStar i)⁻¹ * y i - ∑ i : Fin n, (yStar i)⁻¹ * yStar i) 0 := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) * yStar i + t * y i))
      ((yStar i)⁻¹ * y i - (yStar i)⁻¹ * yStar i) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * yStar i) (-yStar i) 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (yStar i)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * y i) (y i) 0 := by
      simpa using (hasDerivAt_id 0).mul_const (y i)
    have hl : HasDerivAt (fun t : ℝ ↦ (1 - t) * yStar i + t * y i) (y i - yStar i) 0 := by
      convert h1.add h2 using 1; ring
    have hval : (1 - (0 : ℝ)) * yStar i + (0 : ℝ) * y i = yStar i := by ring
    convert hl.log (by rw [hval]; exact (hyStar i).ne') using 1
    rw [hval]; field_simp [(hyStar i).ne']
  simpa using HasDerivAt.fun_sum fun i _ ↦ hterm i

private lemma deriv_nonpos_of_isMaxOn_unit {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) : d ≤ 0 := by
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ ne_of_gt (by positivity)⟩
  have hten : Filter.Tendsto (fun k : ℕ ↦ (f (1 / ((k : ℝ) + 1)) - f 0) / (1 / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).comp ht0).congr fun k ↦ by
      simp [Function.comp_apply, slope_def_field]
  refine le_of_tendsto hten (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ ⟨hk_pos.le, hk_le⟩)) hk_pos.le

/-- Existence of a discrete NPMLE supported on at most `max 1 n` points in `[-a, a]`. -/
theorem exists_isNPMLE_finsetMixture {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) :
    ∃ (m : ℕ) (θ : Fin m → Set.Icc (-a) a) (w : Fin m → ℝ)
      (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1),
      1 ≤ m ∧ m ≤ max 1 n ∧ IsNPMLE b X (finsetMixture θ w hw0 hw1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun _ ↦ ⟨0, neg_nonpos.mpr ha, ha⟩, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp,
      le_rfl, le_rfl, fun g' ↦ by simp [laplaceLogLik_def]⟩
  let v : ℝ → (Fin n → ℝ) := fun θ i ↦ laplaceKernel b (X i - θ)
  let K : Set (Fin n → ℝ) := v '' Set.Icc (-a) a; let C : Set (Fin n → ℝ) := convexHull ℝ K
  have hv_cont : Continuous v :=
    continuous_pi fun i ↦ (continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)
  have hC_comp : IsCompact C := (isCompact_Icc.image hv_cont).convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ K
  have hC_pos : ∀ y ∈ C, ∀ i : Fin n, 0 < y i := convexHull_min
    (by rintro _ ⟨θ, _, rfl⟩ i; exact laplaceKernel_pos hb _)
    (show Convex ℝ {y : Fin n → ℝ | ∀ i : Fin n, 0 < y i} from fun x hx y hy c d hc hd hcd i ↦ by
      rcases lt_or_eq_of_le hc with hc_pos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos hc_pos (hx i)) (mul_nonneg hd (hy i).le)
      · rw [zero_add] at hcd; rw [hcd, zero_smul, one_smul, zero_add]; exact hy i)
  have hm_mem : ∀ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      (fun i : Fin n ↦ mixtureDensity b g (X i)) ∈ C := by
    intro g; by_contra hnot
    obtain ⟨L, u, hL1, hL2⟩ := geometric_hahn_banach_point_closed hC_conv hC_comp.isClosed hnot
    have hv_int : Integrable v g.toMeasure :=
      Integrable.of_bound hv_cont.measurable.aestronglyMeasurable (2 * b)⁻¹
        (ae_of_all _ fun θ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
    have hL_eq : L (fun i : Fin n ↦ mixtureDensity b g (X i)) = ∫ θ, L (v θ) ∂g.toMeasure := by
      rw [← show ∫ θ, v θ ∂g.toMeasure = fun i : Fin n ↦ mixtureDensity b g (X i) from by
        ext i; rw [MeasureTheory.eval_integral (integrable_pi_iff.mp hv_int) i, mixtureDensity_def]]
      exact (L.integral_comp_comm hv_int).symm
    have hae_le : ∀ᵐ θ ∂g.toMeasure, u ≤ L (v θ) := by
      filter_upwards [g.ae_mem_Icc] with θ hθ
      exact (hL2 (v θ) (subset_convexHull ℝ K ⟨θ, hθ, rfl⟩)).le
    linarith [hL_eq, hL1, show u ≤ ∫ θ, L (v θ) ∂g.toMeasure from by
      simpa using integral_mono_ae (integrable_const u) (L.integrable_comp hv_int) hae_le]
  let ℓ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, Real.log (y i)
  have hℓ_cont : ContinuousOn ℓ C := by
    suffices h : ∀ s : Finset (Fin n), ContinuousOn (fun y : Fin n → ℝ ↦ ∑ i ∈ s, Real.log (y i)) C
      from h Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_apply i).continuousOn.log fun y hy ↦ (hC_pos y hy i).ne').add ih
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := hC_comp.exists_isMaxOn
    (Set.Nonempty.convexHull ⟨v 0, ⟨0, ⟨neg_nonpos.mpr ha, ha⟩, rfl⟩⟩) hℓ_cont
  have hyStar_pos : ∀ i : Fin n, 0 < yStar i := hC_pos yStar hyStar_mem
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, (yStar i)⁻¹ • LinearMap.proj i
  have hφ_apply : ∀ y : Fin n → ℝ, φ y = ∑ i : Fin n, (yStar i)⁻¹ * y i := fun y ↦ by
    simp [φ, LinearMap.sum_apply, smul_eq_mul]
  have hφ_le : ∀ y ∈ C, φ y ≤ φ yStar := fun y hy ↦ by
    have hcomb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ ((1 - t) • yStar + t • y) ≤ ℓ yStar := fun t ht ↦
      hyStar_max (hC_conv hyStar_mem hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    have hle0 := deriv_nonpos_of_isMaxOn_unit (hasDerivAt_log_combo yStar y hyStar_pos)
      (by simpa [ℓ] using hcomb)
    rw [hφ_apply, hφ_apply]; linarith
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hyStar_mem
  have hz_φ : ∀ j : ι, φ (z j) = φ yStar := by
    have hsum_zero : ∑ j : ι, w j * (φ yStar - φ (z j)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      rw [← hw_eq]; simp [smul_eq_mul]
    have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * (φ yStar - φ (z j)) := fun j _ ↦
      mul_nonneg (hw_pos j).le
        (sub_nonneg.mpr (hφ_le (z j) (subset_convexHull ℝ K (hz_range (mem_range_self j)))))
    intro j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hw_pos j).ne')).symm
  have hvec_le : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro d ⟨_, ⟨j₁, rfl⟩, _, ⟨j₂, rfl⟩, hd⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hd]
    change φ (z j₁ -ᵥ z j₂) = 0; rw [vsub_eq_sub, map_sub, hz_φ j₁, hz_φ j₂, sub_self]
  have hφ0_ne : φ (Pi.single ⟨0, hn⟩ 1) ≠ 0 := fun h0 ↦ by
    rw [hφ_apply, Finset.sum_eq_single ⟨0, hn⟩] at h0
    · simp only [Pi.single_eq_same, mul_one] at h0; exact (inv_ne_zero (hyStar_pos ⟨0, hn⟩).ne') h0
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hfin_range : 0 < Module.finrank ℝ (LinearMap.range φ) := by
    have : Nontrivial (LinearMap.range φ) := ⟨⟨⟨_, LinearMap.mem_range_self φ
      (Pi.single ⟨0, hn⟩ 1)⟩, 0, fun h ↦ hφ0_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hfin_sum := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fin_fun] at hfin_sum
  have hcard_le : Fintype.card ι ≤ n := by
    have h1 := hz_aff.card_le_finrank_succ; have h2 := Submodule.finrank_mono hvec_le; omega
  have hcard_pos : 1 ≤ Fintype.card ι := by
    by_contra hlt; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [Finset.univ_eq_empty] at hw_sum
  let m : ℕ := Fintype.card ι; let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  have hmem_K : ∀ j : Fin m, ∃ θj ∈ Set.Icc (-a) a, v θj = z (e j) :=
    fun j ↦ hz_range (mem_range_self (e j))
  let θ : Fin m → Set.Icc (-a) a := fun j ↦ ⟨(hmem_K j).choose, (hmem_K j).choose_spec.1⟩
  let w' : Fin m → ℝ := fun j ↦ w (e j)
  have hw0' : ∀ j, 0 ≤ w' j := fun j ↦ (hw_pos (e j)).le
  have hw1' : ∑ j : Fin m, w' j = 1 := (Fintype.sum_equiv e w' w (fun _ ↦ rfl)).trans hw_sum
  have hm_eq : ∀ i : Fin n, mixtureDensity b (finsetMixture θ w' hw0' hw1') (X i) = yStar i := by
    intro i; rw [mixtureDensity_finsetMixture]
    have hterm : ∀ j : Fin m, w' j * laplaceKernel b (X i - (θ j : ℝ)) = w (e j) * z (e j) i :=
      fun j ↦ by change w (e j) * v (θ j : ℝ) i = w (e j) * z (e j) i; rw [(hmem_K j).choose_spec.2]
    simp_rw [hterm]
    calc ∑ j : Fin m, w (e j) * z (e j) i
        = ∑ j : ι, w j * z j i :=
          Fintype.sum_equiv e (fun j ↦ w (e j) * z (e j) i) (fun j ↦ w j * z j i) (fun _ ↦ rfl)
      _ = yStar i := by simp [← hw_eq]
  refine ⟨m, θ, w', hw0', hw1', hcard_pos, hcard_le.trans (le_max_right 1 n), fun g' ↦ ?_⟩
  rw [show laplaceLogLik b X (finsetMixture θ w' hw0' hw1') = ℓ yStar from by
    simp only [laplaceLogLik_def, ℓ]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_eq i]]
  exact hyStar_max (hm_mem g')

/-- Existence of an NPMLE over `MeasureTheory.WassersteinIcc 1 (-a) a` for `a ≥ 0`, `b > 0`. -/
theorem exists_isNPMLE {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (X : Fin n → ℝ) :
    ∃ gHat : MeasureTheory.WassersteinIcc 1 (-a) a, IsNPMLE b X gHat := by
  obtain ⟨m, θ, w, hw0, hw1, _, _, hnpmle⟩ := exists_isNPMLE_finsetMixture ha hb X
  exact ⟨finsetMixture θ w hw0 hw1, hnpmle⟩

end NPMLEExistence

end Papers.arxiv_2608_25997
