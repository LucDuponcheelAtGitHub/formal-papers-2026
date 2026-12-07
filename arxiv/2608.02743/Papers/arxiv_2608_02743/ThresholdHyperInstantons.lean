module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2608_02743.DressedOscillations

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Thermal Partition Function: Threshold Effects and Hyper-Instantons

Formalization of Section 3.3 (`erratic_draft_revised.tex:2032-2123`,
`arXiv:2608.02743v2`):

* Thermal partition function decomposition `Z̃(β) = Z̄(β) + Z_osc(β) + Z_forb(β)`.
* Threshold Case 1 (`ρ̄(E₀) > 0`, eq 3.29): exact closed-form evaluation for constant density,
  integration-by-parts decomposition on `(E₀, ∞)`, rapid-oscillation asymptotic limit, and
  erratum disproof & sharp repair for the omitted `-1/π` prefactor.
* Threshold Case 2 (`ρ̄(E₀) = 0, ρ̄'(E₀) > 0`, eq 3.30): improper Fresnel integral evaluation,
  damped stationary-phase limit as `ρ̄'(E₀) → ∞` (and `β → 0⁺`), and erratum disproof & sharp
  repair for the omitted `-1/π` prefactor.
* Threshold Case 3 (integrable power-law singularity `f(E) = c₀ (E - E₀)^(ν - 1)`, `ν ∈ (0, 1)`):
  integrability on `(E₀, ∞)` and exact `ρ₀^(-ν)` scaling.
* Section 3.3.2 Hyper-instantons: saddle-point / Riemann
  surface node equivalence `λ'(E_s) = 0 ↔ ρ_+(E_s) = 0 ↔ R̄(E_s) = R̄^{(2)}(E_s)`, exact
  Gaussian saddle-point evaluation, exponential suppression self-consistency
  `Re λ(E_s) < 0 ↔ ‖e^{λ(E_s)}‖ < 1`, and non-vacuity witnesses.

All proofs use only standard Lean axioms.

## Source correspondence

* `erratic_draft_revised.tex`: `\label{thPar}`, eqs 3.29–3.30, `\label{z1pa1}` (Sec. 3.3).
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

* Section 3.3.1 eq (3.29) (`erratic_draft_revised.tex:2080`) prints
  `e^{-β E₀} f(E₀) sin(2φ) / (2π ρ̄(E₀))`, omitting the overall factor `-1/π` from eq (3.27);
  the true leading term is `-e^{-β E₀} f(E₀) sin(2φ) / (2π² ρ̄(E₀))`.
  Formalized in `threshold_eq_3_29_erratum` and verified by `zOsc_eq_boundary_add_remainder`
  and `tendsto_mul_zOsc_atTop`.
* Section 3.3.1 eq (3.30) (`erratic_draft_revised.tex:2085`) prints
  `e^{-β E₀} f(E₀) cos(π/4 - 2φ) / (2 √(ρ̄'(E₀)))`, likewise omitting `-1/π` from eq (3.27);
  the true leading term is `-e^{-β E₀} f(E₀) cos(π/4 - 2φ) / (2π √(ρ̄'(E₀)))`.
  Formalized in `threshold_eq_3_30_erratum` and verified by `tendsto_fresnel_threshold_improper`
  and `tendsto_sqrt_mul_zOsc_quadratic_atTop`.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3.3: Thermal Partition Function Decomposition -/

section PartitionDecomposition

/-- Smooth-density contribution `Z̄(β) = ∫_{E₀}^∞ e^{-β E} ρ̄(E) dE` to the thermal partition
function. -/
noncomputable def zBar (β E₀ : ℝ) (ρbar : ℝ → ℝ) : ℝ :=
  ∫ E in Ioi E₀, Real.exp (-β * E) * ρbar E

theorem zBar_def :
    zBar = fun β E₀ ρbar ↦ ∫ E in Ioi E₀, Real.exp (-β * E) * ρbar E := by rfl

@[simp]
theorem zBar_apply (β E₀ : ℝ) (ρbar : ℝ → ℝ) :
    zBar β E₀ ρbar = ∫ E in Ioi E₀, Real.exp (-β * E) * ρbar E := by rfl

/-- Rapid macroscopic oscillation contribution `Z_osc(β)` to the thermal partition function. -/
noncomputable def zOsc (β E₀ phi : ℝ) (f Nbar : ℝ → ℝ) : ℝ :=
  -(Real.pi⁻¹) *
    ∫ E in Ioi E₀, Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)

theorem zOsc_def :
    zOsc = fun β E₀ phi f Nbar ↦
      -(Real.pi⁻¹) *
        ∫ E in Ioi E₀, Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi) := by
  rfl

@[simp]
theorem zOsc_apply (β E₀ phi : ℝ) (f Nbar : ℝ → ℝ) :
    zOsc β E₀ phi f Nbar =
      -(Real.pi⁻¹) *
        ∫ E in Ioi E₀, Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi) := by
  rfl

/-- Forbidden-region contribution `Z_forb(β) = π⁻¹ ∫_{C₁} e^{-β E} ℰ(E) e^{λ(E)} dE` for real
`ℰ` and `λ`. -/
noncomputable def zForb (β : ℝ) (C₁ : Set ℝ) (E_pref lam : ℝ → ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ E in C₁, Real.exp (-β * E) * E_pref E * Real.exp (lam E)

theorem zForb_def :
    zForb = fun β C₁ E_pref lam ↦
      Real.pi⁻¹ * ∫ E in C₁, Real.exp (-β * E) * E_pref E * Real.exp (lam E) := by rfl

@[simp]
theorem zForb_apply (β : ℝ) (C₁ : Set ℝ) (E_pref lam : ℝ → ℝ) :
    zForb β C₁ E_pref lam =
      Real.pi⁻¹ * ∫ E in C₁, Real.exp (-β * E) * E_pref E * Real.exp (lam E) := by rfl

/-- Total dressed thermal partition function `Z̃(β) = ∫_{(E₀, ∞) ∪ C₁} e^{-β E} ρ̃(E) dE`. -/
noncomputable def zTilde (β E₀ : ℝ) (C₁ : Set ℝ) (ρTilde : ℝ → ℝ) : ℝ :=
  ∫ E in Ioi E₀ ∪ C₁, Real.exp (-β * E) * ρTilde E

theorem zTilde_def :
    zTilde = fun β E₀ C₁ ρTilde ↦ ∫ E in Ioi E₀ ∪ C₁, Real.exp (-β * E) * ρTilde E := by rfl

@[simp]
theorem zTilde_apply (β E₀ : ℝ) (C₁ : Set ℝ) (ρTilde : ℝ → ℝ) :
    zTilde β E₀ C₁ ρTilde = ∫ E in Ioi E₀ ∪ C₁, Real.exp (-β * E) * ρTilde E := by rfl

/-- With `f(E) = exp(ĝ(E) - c(E))`, the Laplace transform of `dressedDOSCorr` equals `zOsc`. -/
theorem zOsc_eq_integral_dressedDOSCorr (β E₀ phi : ℝ) (gHat c Nbar : ℝ → ℝ) :
    ∫ E in Ioi E₀, Real.exp (-β * E) * dressedDOSCorr (gHat E) (c E) (Nbar E) phi =
      zOsc β E₀ phi (fun E ↦ Real.exp (gHat E - c E)) Nbar := by
  rw [zOsc_apply, ← integral_const_mul]
  congr 1
  ext E
  rw [dressedDOSCorr_apply]
  ring

/-- Additive decomposition `Z̃(β) = Z̄(β) + Z_osc(β) + Z_forb(β)` over `(E₀, ∞) ∪ C₁`. -/
theorem zTilde_eq_zBar_add_zOsc_add_zForb {β E₀ phi : ℝ} {C₁ : Set ℝ}
    {ρTilde ρbar f Nbar E_pref lam : ℝ → ℝ}
    (hC₁ : MeasurableSet C₁) (hdisj : Disjoint (Ioi E₀) C₁)
    (hsupp : ∀ E ∈ Ioi E₀,
      ρTilde E = ρbar E + -(Real.pi⁻¹) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi))
    (hforb : ∀ E ∈ C₁, ρTilde E = Real.pi⁻¹ * E_pref E * Real.exp (lam E))
    (hintBar : IntegrableOn (fun E ↦ Real.exp (-β * E) * ρbar E) (Ioi E₀))
    (hintOsc : IntegrableOn
      (fun E ↦ Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)) (Ioi E₀))
    (hintForb : IntegrableOn (fun E ↦ Real.exp (-β * E) * E_pref E * Real.exp (lam E)) C₁) :
    zTilde β E₀ C₁ ρTilde =
      zBar β E₀ ρbar + zOsc β E₀ phi f Nbar + zForb β C₁ E_pref lam := by
  have hintOsc' : IntegrableOn
      (fun E ↦ -(Real.pi⁻¹) *
        (Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi))) (Ioi E₀) :=
    hintOsc.const_mul _
  have hintForb' : IntegrableOn
      (fun E ↦ Real.pi⁻¹ * (Real.exp (-β * E) * E_pref E * Real.exp (lam E))) C₁ :=
    hintForb.const_mul _
  have hEqIoi : EqOn (fun E ↦ Real.exp (-β * E) * ρTilde E)
      (fun E ↦ Real.exp (-β * E) * ρbar E +
        -(Real.pi⁻¹) * (Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)))
      (Ioi E₀) := by
    intro E hE
    dsimp only
    rw [hsupp E hE]
    ring
  have hEqC₁ : EqOn (fun E ↦ Real.exp (-β * E) * ρTilde E)
      (fun E ↦ Real.pi⁻¹ * (Real.exp (-β * E) * E_pref E * Real.exp (lam E))) C₁ := by
    intro E hE
    dsimp only
    rw [hforb E hE]
    ring
  have hintIoi : IntegrableOn (fun E ↦ Real.exp (-β * E) * ρTilde E) (Ioi E₀) :=
    (hintBar.add hintOsc').congr_fun hEqIoi.symm measurableSet_Ioi
  have hintC₁ : IntegrableOn (fun E ↦ Real.exp (-β * E) * ρTilde E) C₁ :=
    hintForb'.congr_fun hEqC₁.symm hC₁
  rw [zTilde_apply, setIntegral_union hdisj hC₁ hintIoi hintC₁]
  rw [setIntegral_congr_fun measurableSet_Ioi hEqIoi, setIntegral_congr_fun hC₁ hEqC₁]
  rw [integral_add hintBar hintOsc', integral_const_mul, integral_const_mul]
  simp only [zBar_apply, zOsc_apply, zForb_apply]

end PartitionDecomposition

/-! ### Section 3.3.1 Case 1: Non-Vanishing Threshold Density (`ρ̄(E₀) > 0`) -/

section ThresholdCase1

/-- Leading threshold formula printed in the paper for `ρ̄(E₀) ≠ 0`, missing the overall factor
`-1/π` from the definition of `Z_osc`. -/
noncomputable def thresholdCase1Printed (β E₀ f₀ ρ₀ phi : ℝ) : ℝ :=
  Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi * ρ₀)

theorem thresholdCase1Printed_def :
    thresholdCase1Printed = fun β E₀ f₀ ρ₀ phi ↦
      Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi * ρ₀) := by rfl

@[simp]
theorem thresholdCase1Printed_apply (β E₀ f₀ ρ₀ phi : ℝ) :
    thresholdCase1Printed β E₀ f₀ ρ₀ phi =
      Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi * ρ₀) := by rfl

/-- Repaired leading threshold formula for `ρ̄(E₀) ≠ 0`, restoring the overall `-1/π` factor
from `Z_osc`. -/
noncomputable def thresholdCase1Repaired (β E₀ f₀ ρ₀ phi : ℝ) : ℝ :=
  -Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi ^ 2 * ρ₀)

theorem thresholdCase1Repaired_def :
    thresholdCase1Repaired = fun β E₀ f₀ ρ₀ phi ↦
      -Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi ^ 2 * ρ₀) := by rfl

@[simp]
theorem thresholdCase1Repaired_apply (β E₀ f₀ ρ₀ phi : ℝ) :
    thresholdCase1Repaired β E₀ f₀ ρ₀ phi =
      -Real.exp (-β * E₀) * f₀ * Real.sin (2 * phi) / (2 * Real.pi ^ 2 * ρ₀) := by rfl

private lemma integrableOn_Ioi_mul_trig_bound {a : ℝ} {g θ : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi a)) (hθ : ContinuousOn θ (Ioi a)) :
    IntegrableOn (fun x ↦ g x * Real.cos (θ x)) (Ioi a) ∧
      IntegrableOn (fun x ↦ g x * Real.sin (θ x)) (Ioi a) := by
  have hcos : IntegrableOn (fun x ↦ g x * Real.cos (θ x)) (Ioi a) := by
    refine Integrable.mono' hg.norm ?_ ?_
    · exact hg.aestronglyMeasurable.mul
        ((Real.continuous_cos.comp_continuousOn hθ).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin : IntegrableOn (fun x ↦ g x * Real.sin (θ x)) (Ioi a) := by
    refine Integrable.mono' hg.norm ?_ ?_
    · exact hg.aestronglyMeasurable.mul
        ((Real.continuous_sin.comp_continuousOn hθ).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  exact ⟨hcos, hsin⟩

private lemma tendsto_mul_bounded_zero {u b : ℝ → ℝ} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hb : ∀ x, |b x| ≤ C) :
    Tendsto (fun x ↦ u x * b x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  have hC : 0 < C + 1 := by
    have := le_trans (abs_nonneg (b 0)) (hb 0)
    linarith
  obtain ⟨N, hN⟩ := hu (ε / (C + 1)) (div_pos hε hC)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_mul]
  calc
    |u n| * |b n| ≤ |u n| * C := mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)
    _ ≤ |u n| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right h1 hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

private lemma integral_Ioi_ibp_zero {a : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ x ∈ Ici a, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Ici a, HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (fun x ↦ u x * v' x) (Ioi a))
    (hu'v : IntegrableOn (fun x ↦ u' x * v x) (Ioi a))
    (hlim : Tendsto (fun x ↦ u x * v x) atTop (𝓝 0)) :
    ∫ x in Ioi a, u x * v' x = -u a * v a - ∫ x in Ioi a, u' x * v x := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t ↦ u t * v t) (u' x * v x + u x * v' x) x :=
    fun x hx ↦ (hu x hx).mul (hv x hx)
  have htot := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hu'v.add huv') hlim
  rw [integral_add hu'v huv'] at htot
  linarith

/-- Exact closed-form evaluation of `zOsc` for constant density `ρ̄(E) = ρ₀`, `N̄(E) = ρ₀ (E - E₀)`,
`f(E) = 1`, and `β > 0`. -/
theorem zOsc_const_density {β : ℝ} (hβ : 0 < β) (E₀ phi ρ₀ : ℝ) :
    zOsc β E₀ phi (fun _ ↦ 1) (fun E ↦ ρ₀ * (E - E₀)) =
      -Real.exp (-β * E₀) * (β * Real.cos (2 * phi) + 2 * Real.pi * ρ₀ * Real.sin (2 * phi)) /
        (Real.pi * (β ^ 2 + (2 * Real.pi * ρ₀) ^ 2)) := by
  set ω : ℝ := 2 * Real.pi * ρ₀
  set D : ℝ := β ^ 2 + ω ^ 2
  have hD : 0 < D := by positivity
  set F : ℝ → ℝ := fun E ↦
    Real.exp (-β * E) * (-β * Real.cos (ω * (E - E₀) - 2 * phi) +
      ω * Real.sin (ω * (E - E₀) - 2 * phi)) / D
  have hderiv : ∀ E ∈ Ici E₀,
      HasDerivAt F (Real.exp (-β * E) * Real.cos (ω * (E - E₀) - 2 * phi)) E := by
    intro E _
    have hθ : HasDerivAt (fun t ↦ ω * (t - E₀) - 2 * phi) ω E := by
      simpa using ((hasDerivAt_id E).sub_const E₀).const_mul ω |>.sub_const (2 * phi)
    have hexp : HasDerivAt (fun t ↦ Real.exp (-β * t)) (-β * Real.exp (-β * E)) E := by
      have h1 : HasDerivAt (fun t ↦ -β * t) (-β) E := by
        simpa using (hasDerivAt_id E).const_mul (-β)
      simpa [mul_comm] using h1.exp
    have htrig : HasDerivAt
        (fun t ↦ -β * Real.cos (ω * (t - E₀) - 2 * phi) +
          ω * Real.sin (ω * (t - E₀) - 2 * phi))
        (-β * (-Real.sin (ω * (E - E₀) - 2 * phi) * ω) +
          ω * (Real.cos (ω * (E - E₀) - 2 * phi) * ω)) E :=
      ((hθ.cos.const_mul (-β)).add (hθ.sin.const_mul ω))
    have hprod := (hexp.mul htrig).div_const D
    convert hprod using 1
    have hDne : D ≠ 0 := hD.ne'
    dsimp only [D] at hDne ⊢
    field_simp [hDne]
    ring
  have hintExp : IntegrableOn (fun E ↦ Real.exp (-β * E)) (Ioi E₀) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) E₀
  have hcontθ : ContinuousOn (fun E ↦ ω * (E - E₀) - 2 * phi) (Ioi E₀) := by fun_prop
  have hint : IntegrableOn
      (fun E ↦ Real.exp (-β * E) * Real.cos (ω * (E - E₀) - 2 * phi)) (Ioi E₀) :=
    (integrableOn_Ioi_mul_trig_bound hintExp hcontθ).1
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have hexpLim : Tendsto (fun E ↦ Real.exp (-β * E)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id)
    have hF_eq : F = fun E ↦ Real.exp (-β * E) *
        ((-β * Real.cos (ω * (E - E₀) - 2 * phi) +
          ω * Real.sin (ω * (E - E₀) - 2 * phi)) / D) := by
      ext E; dsimp only [F]; ring
    rw [hF_eq]
    refine tendsto_mul_bounded_zero hexpLim (C := (|β| + |ω|) / D) (fun E ↦ ?_)
    rw [abs_div, abs_of_pos hD]
    gcongr
    calc
      |-β * Real.cos (ω * (E - E₀) - 2 * phi) + ω * Real.sin (ω * (E - E₀) - 2 * phi)|
        ≤ |-β * Real.cos (ω * (E - E₀) - 2 * phi)| + |ω * Real.sin (ω * (E - E₀) - 2 * phi)| :=
          abs_add_le _ _
      _ = |β| * |Real.cos (ω * (E - E₀) - 2 * phi)| +
            |ω| * |Real.sin (ω * (E - E₀) - 2 * phi)| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |β| * 1 + |ω| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |β| + |ω| := by ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hFlim
  rw [zOsc_apply]
  have harg : (fun E ↦ Real.exp (-β * E) * 1 * Real.cos (2 * Real.pi * (ρ₀ * (E - E₀)) - 2 * phi)) =
      fun E ↦ Real.exp (-β * E) * Real.cos (ω * (E - E₀) - 2 * phi) := by
    ext E; simp only [ω]; ring_nf
  rw [harg, hval]
  dsimp only [F, D, ω]
  simp only [sub_self, mul_zero, zero_sub, Real.cos_neg, Real.sin_neg]
  field_simp [Real.pi_ne_zero, hD.ne']
  ring

/-- Large-density asymptotic limit of `ρ₀ * zOsc` for constant density `ρ̄ = ρ₀ → ∞`. -/
theorem tendsto_mul_zOsc_const_density {β : ℝ} (hβ : 0 < β) (E₀ phi : ℝ) :
    Tendsto (fun ρ₀ : ℝ ↦ ρ₀ * zOsc β E₀ phi (fun _ ↦ 1) (fun E ↦ ρ₀ * (E - E₀)))
      atTop (𝓝 (-Real.exp (-β * E₀) * Real.sin (2 * phi) / (2 * Real.pi ^ 2))) := by
  have heq : ∀ᶠ ρ₀ : ℝ in atTop,
      ρ₀ * zOsc β E₀ phi (fun _ ↦ 1) (fun E ↦ ρ₀ * (E - E₀)) =
        -Real.exp (-β * E₀) * (β * ρ₀⁻¹ * Real.cos (2 * phi) + 2 * Real.pi * Real.sin (2 * phi)) /
          (Real.pi * (β ^ 2 * (ρ₀ ^ 2)⁻¹ + (2 * Real.pi) ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ₀ hρ₀
    rw [zOsc_const_density hβ E₀ phi ρ₀]
    have hρne : ρ₀ ≠ 0 := hρ₀.ne'
    have hD1 : β ^ 2 + (2 * Real.pi * ρ₀) ^ 2 ≠ 0 := by positivity
    have hD2 : β ^ 2 * (ρ₀ ^ 2)⁻¹ + (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hρne, hD1, hD2]
  rw [tendsto_congr' heq]
  have hinv1 : Tendsto (fun ρ₀ : ℝ ↦ ρ₀⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun ρ₀ : ℝ ↦ (ρ₀ ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hnum : Tendsto
      (fun ρ₀ : ℝ ↦ -Real.exp (-β * E₀) *
        (β * ρ₀⁻¹ * Real.cos (2 * phi) + 2 * Real.pi * Real.sin (2 * phi)))
      atTop (𝓝 (-Real.exp (-β * E₀) * (β * 0 * Real.cos (2 * phi) +
        2 * Real.pi * Real.sin (2 * phi)))) :=
    (((tendsto_const_nhds.mul hinv1).mul tendsto_const_nhds).add tendsto_const_nhds).const_mul _
  have hden : Tendsto
      (fun ρ₀ : ℝ ↦ Real.pi * (β ^ 2 * (ρ₀ ^ 2)⁻¹ + (2 * Real.pi) ^ 2))
      atTop (𝓝 (Real.pi * (β ^ 2 * 0 + (2 * Real.pi) ^ 2))) :=
    ((tendsto_const_nhds.mul hinv2).add tendsto_const_nhds).const_mul _
  have hden_ne : Real.pi * (β ^ 2 * 0 + (2 * Real.pi) ^ 2) ≠ 0 := by positivity
  convert hnum.div hden hden_ne using 1
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact integration-by-parts decomposition of `zOsc` on `(E₀, ∞)` for `C¹` `f` and `N̄` with
`N̄(E₀) = 0`, `N̄' = ρ̄`, and `ρ̄(E) ≠ 0` on `[E₀, ∞)`. -/
theorem zOsc_eq_boundary_add_remainder {β E₀ phi : ℝ} {f Nbar ρbar h' : ℝ → ℝ}
    (hN0 : Nbar E₀ = 0)
    (hNderiv : ∀ E ∈ Ici E₀, HasDerivAt Nbar (ρbar E) E)
    (hρne : ∀ E ∈ Ici E₀, ρbar E ≠ 0)
    (hhderiv : ∀ E ∈ Ici E₀, HasDerivAt (fun t ↦ Real.exp (-β * t) * f t / ρbar t) (h' E) E)
    (hhlim : Tendsto (fun t ↦ Real.exp (-β * t) * f t / ρbar t) atTop (𝓝 0))
    (hintf : IntegrableOn (fun E ↦ Real.exp (-β * E) * f E) (Ioi E₀))
    (hinth' : IntegrableOn h' (Ioi E₀)) :
    zOsc β E₀ phi f Nbar =
      thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi +
        (2 * Real.pi ^ 2)⁻¹ * ∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * Nbar E - 2 * phi) := by
  set u : ℝ → ℝ := fun E ↦ Real.exp (-β * E) * f E / ρbar E
  set v : ℝ → ℝ := fun E ↦ Real.sin (2 * Real.pi * Nbar E - 2 * phi) / (2 * Real.pi)
  have hNcont : ContinuousOn Nbar (Ioi E₀) := fun E hE ↦
    (hNderiv E (le_of_lt hE)).continuousAt.continuousWithinAt
  have hθcont : ContinuousOn (fun E ↦ 2 * Real.pi * Nbar E - 2 * phi) (Ioi E₀) :=
    (continuousOn_const.mul hNcont).sub continuousOn_const
  have hvderiv : ∀ E ∈ Ici E₀,
      HasDerivAt v (ρbar E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)) E := by
    intro E hE
    have hθ : HasDerivAt (fun t ↦ 2 * Real.pi * Nbar t - 2 * phi) (2 * Real.pi * ρbar E) E := by
      simpa using ((hNderiv E hE).const_mul (2 * Real.pi)).sub_const (2 * phi)
    have hs := (hθ.sin).div_const (2 * Real.pi)
    convert hs using 1
    field_simp [Real.pi_ne_zero]
  have huv'_eq : EqOn (fun E ↦ u E * (ρbar E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)))
      (fun E ↦ Real.exp (-β * E) * f E * Real.cos (2 * Real.pi * Nbar E - 2 * phi)) (Ioi E₀) := by
    intro E hE
    have hρ : ρbar E ≠ 0 := hρne E (le_of_lt hE)
    dsimp only [u]
    field_simp [hρ]
  have hintuv' : IntegrableOn
      (fun E ↦ u E * (ρbar E * Real.cos (2 * Real.pi * Nbar E - 2 * phi))) (Ioi E₀) :=
    (integrableOn_Ioi_mul_trig_bound hintf hθcont).1.congr_fun huv'_eq.symm measurableSet_Ioi
  have hintu'v : IntegrableOn (fun E ↦ h' E * v E) (Ioi E₀) := by
    have h1 := (integrableOn_Ioi_mul_trig_bound hinth' hθcont).2.div_const (2 * Real.pi)
    exact MeasureTheory.Integrable.congr h1
      (Filter.Eventually.of_forall fun E ↦ by dsimp only [v]; ring)
  have hlim : Tendsto (fun E ↦ u E * v E) atTop (𝓝 0) :=
    tendsto_mul_bounded_zero hhlim (C := (2 * Real.pi)⁻¹) (fun E ↦ by
      dsimp only [v]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_eq_mul_inv]
      calc
        |Real.sin (2 * Real.pi * Nbar E - 2 * phi)| * (2 * Real.pi)⁻¹
          ≤ 1 * (2 * Real.pi)⁻¹ :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = (2 * Real.pi)⁻¹ := one_mul _)
  have hibp := integral_Ioi_ibp_zero hhderiv hvderiv hintuv' hintu'v hlim
  rw [setIntegral_congr_fun measurableSet_Ioi huv'_eq] at hibp
  have hrem : ∫ E in Ioi E₀, h' E * v E =
      (2 * Real.pi)⁻¹ * ∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * Nbar E - 2 * phi) := by
    rw [← integral_const_mul]
    congr 1; ext E; dsimp only [v]; ring
  rw [hrem] at hibp
  rw [zOsc_apply, hibp, thresholdCase1Repaired_apply]
  dsimp only [u, v]
  rw [hN0]
  simp only [mul_zero, zero_sub, Real.sin_neg]
  have hρ0 : ρbar E₀ ≠ 0 := hρne E₀ le_rfl
  field_simp [Real.pi_ne_zero, hρ0]
  ring

/-- Rapid-oscillation asymptotic theorem (`N̄_λ(E) = λ N̄(E)` as `λ → ∞`): for `C²` data,
`λ * zOsc β E₀ phi f (λ • N̄)` converges to `thresholdCase1Repaired β E₀ (f E₀) (ρ̄ E₀) phi`. -/
theorem tendsto_mul_zOsc_atTop {β E₀ phi : ℝ} {f Nbar ρbar h' g' : ℝ → ℝ}
    (hN0 : Nbar E₀ = 0)
    (hNderiv : ∀ E ∈ Ici E₀, HasDerivAt Nbar (ρbar E) E)
    (hρne : ∀ E ∈ Ici E₀, ρbar E ≠ 0)
    (hhderiv : ∀ E ∈ Ici E₀, HasDerivAt (fun t ↦ Real.exp (-β * t) * f t / ρbar t) (h' E) E)
    (hhlim : Tendsto (fun t ↦ Real.exp (-β * t) * f t / ρbar t) atTop (𝓝 0))
    (hgderiv : ∀ E ∈ Ici E₀, HasDerivAt (fun t ↦ h' t / ρbar t) (g' E) E)
    (hglim : Tendsto (fun t ↦ h' t / ρbar t) atTop (𝓝 0))
    (hintf : IntegrableOn (fun E ↦ Real.exp (-β * E) * f E) (Ioi E₀))
    (hinth' : IntegrableOn h' (Ioi E₀))
    (hintg' : IntegrableOn g' (Ioi E₀)) :
    Tendsto (fun l : ℝ ↦ l * zOsc β E₀ phi f (fun E ↦ l * Nbar E))
      atTop (𝓝 (thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi)) := by
  have hNcont : ContinuousOn Nbar (Ioi E₀) := fun E hE ↦
    (hNderiv E (le_of_lt hE)).continuousAt.continuousWithinAt
  have hbound : ∀ l : ℝ, 0 < l →
      |l * zOsc β E₀ phi f (fun E ↦ l * Nbar E) -
        thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi| ≤
        (4 * Real.pi ^ 3 * l)⁻¹ *
          (|h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E|) := by
    intro l hl
    have hlne : l ≠ 0 := hl.ne'
    have hN0l : l * Nbar E₀ = 0 := by rw [hN0, mul_zero]
    have hNderivl : ∀ E ∈ Ici E₀, HasDerivAt (fun t ↦ l * Nbar t) (l * ρbar E) E :=
      fun E hE ↦ (hNderiv E hE).const_mul l
    have hρnel : ∀ E ∈ Ici E₀, l * ρbar E ≠ 0 :=
      fun E hE ↦ mul_ne_zero hlne (hρne E hE)
    have hhderivl : ∀ E ∈ Ici E₀,
        HasDerivAt (fun t ↦ Real.exp (-β * t) * f t / (l * ρbar t)) (h' E / l) E := by
      intro E hE
      have h1 := (hhderiv E hE).div_const l
      convert h1 using 1
      ext t; ring
    have hhliml : Tendsto (fun t ↦ Real.exp (-β * t) * f t / (l * ρbar t)) atTop (𝓝 0) := by
      have h1 : (fun t ↦ Real.exp (-β * t) * f t / (l * ρbar t)) =
          fun t ↦ (Real.exp (-β * t) * f t / ρbar t) / l := by ext t; ring
      rw [h1]
      simpa using hhlim.div_const l
    have hibp1 := zOsc_eq_boundary_add_remainder (phi := phi) (Nbar := fun t ↦ l * Nbar t)
      hN0l hNderivl hρnel hhderivl hhliml hintf (hinth'.div_const l)
    have hdiff : l * zOsc β E₀ phi f (fun E ↦ l * Nbar E) -
        thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi =
        (2 * Real.pi ^ 2)⁻¹ *
          ∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi) := by
      rw [hibp1]
      have h1 : l * thresholdCase1Repaired β E₀ (f E₀) (l * ρbar E₀) phi =
          thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi := by
        simp only [thresholdCase1Repaired_apply]
        have hρ0 : ρbar E₀ ≠ 0 := hρne E₀ le_rfl
        field_simp [Real.pi_ne_zero, hlne, hρ0]
      have h2 : ∫ E in Ioi E₀, h' E / l * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi) =
          l⁻¹ * ∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi) := by
        rw [← integral_const_mul]
        congr 1; ext E; ring
      rw [mul_add, h1, h2]
      field_simp [hlne]
      ring
    -- Second integration by parts on `∫ h'(E) sin(2π l N̄(E) - 2φ) dE`.
    set g : ℝ → ℝ := fun E ↦ h' E / ρbar E
    set w : ℝ → ℝ := fun E ↦ -Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi) / (2 * Real.pi * l)
    have hθcont : ContinuousOn (fun E ↦ 2 * Real.pi * (l * Nbar E) - 2 * phi) (Ioi E₀) :=
      (continuousOn_const.mul (continuousOn_const.mul hNcont)).sub continuousOn_const
    have hwderiv : ∀ E ∈ Ici E₀,
        HasDerivAt w (ρbar E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi)) E := by
      intro E hE
      have hθ : HasDerivAt (fun t ↦ 2 * Real.pi * (l * Nbar t) - 2 * phi)
          (2 * Real.pi * (l * ρbar E)) E := by
        simpa using (((hNderiv E hE).const_mul l).const_mul (2 * Real.pi)).sub_const (2 * phi)
      have hc := (hθ.cos.neg).div_const (2 * Real.pi * l)
      convert hc using 1
      field_simp [Real.pi_ne_zero, hlne]
    have hgw'_eq : EqOn (fun E ↦ g E * (ρbar E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi)))
        (fun E ↦ h' E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi)) (Ioi E₀) := by
      intro E hE
      have hρ : ρbar E ≠ 0 := hρne E (le_of_lt hE)
      dsimp only [g]
      field_simp [hρ]
    have hintgw' : IntegrableOn
        (fun E ↦ g E * (ρbar E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi))) (Ioi E₀) :=
      (integrableOn_Ioi_mul_trig_bound hinth' hθcont).2.congr_fun hgw'_eq.symm measurableSet_Ioi
    have hintg'w : IntegrableOn (fun E ↦ g' E * w E) (Ioi E₀) := by
      have h1 := ((integrableOn_Ioi_mul_trig_bound hintg' hθcont).1.neg).div_const (2 * Real.pi * l)
      exact MeasureTheory.Integrable.congr h1
        (Filter.Eventually.of_forall fun E ↦ by simp only [w, Pi.neg_apply]; ring)
    have hgwlim : Tendsto (fun E ↦ g E * w E) atTop (𝓝 0) :=
      tendsto_mul_bounded_zero hglim (C := (2 * Real.pi * l)⁻¹) (fun E ↦ by
        dsimp only [w]
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * l),
          div_eq_mul_inv]
        calc
          |Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)| * (2 * Real.pi * l)⁻¹
            ≤ 1 * (2 * Real.pi * l)⁻¹ :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
          _ = (2 * Real.pi * l)⁻¹ := one_mul _)
    have hibp2 := integral_Ioi_ibp_zero hgderiv hwderiv hintgw' hintg'w hgwlim
    rw [setIntegral_congr_fun measurableSet_Ioi hgw'_eq] at hibp2
    have hrem2 : ∫ E in Ioi E₀, g' E * w E =
        -(2 * Real.pi * l)⁻¹ *
          ∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi) := by
      rw [← integral_const_mul]
      congr 1; ext E; dsimp only [w]; ring
    rw [hrem2] at hibp2
    have hintBound :
        |∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)| ≤
          ∫ E in Ioi E₀, |g' E| := by
      calc
        |∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)|
          ≤ ∫ E in Ioi E₀, |g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (f := fun E ↦ g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi))
        _ ≤ ∫ E in Ioi E₀, |g' E| := by
            refine setIntegral_mono_on ?_ hintg'.abs measurableSet_Ioi (fun E _ ↦ ?_)
            · exact (integrableOn_Ioi_mul_trig_bound hintg' hθcont).1.abs
            · rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsinBound :
        |∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi)| ≤
          (2 * Real.pi * l)⁻¹ * (|h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E|) := by
      rw [hibp2]
      dsimp only [g, w]
      rw [hN0, mul_zero, mul_zero, zero_sub, Real.cos_neg]
      have hrew : -(h' E₀ / ρbar E₀) * (-Real.cos (2 * phi) / (2 * Real.pi * l)) -
          -(2 * Real.pi * l)⁻¹ *
            ∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi) =
          (2 * Real.pi * l)⁻¹ * ((h' E₀ / ρbar E₀) * Real.cos (2 * phi) +
            ∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)) := by
        ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi * l)⁻¹)]
      gcongr
      calc
        |(h' E₀ / ρbar E₀) * Real.cos (2 * phi) +
            ∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)|
          ≤ |(h' E₀ / ρbar E₀) * Real.cos (2 * phi)| +
            |∫ E in Ioi E₀, g' E * Real.cos (2 * Real.pi * (l * Nbar E) - 2 * phi)| :=
              abs_add_le _ _
        _ ≤ |h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E| := by
            refine add_le_add ?_ hintBound
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi ^ 2)⁻¹)]
    calc
      (2 * Real.pi ^ 2)⁻¹ *
          |∫ E in Ioi E₀, h' E * Real.sin (2 * Real.pi * (l * Nbar E) - 2 * phi)|
        ≤ (2 * Real.pi ^ 2)⁻¹ *
            ((2 * Real.pi * l)⁻¹ * (|h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E|)) := by
          gcongr
      _ = (4 * Real.pi ^ 3 * l)⁻¹ * (|h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E|) := by
          field_simp [Real.pi_ne_zero, hlne]
          ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := |h' E₀ / ρbar E₀| + ∫ E in Ioi E₀, |g' E|
  have hCnonneg : 0 ≤ C := by
    have h1 : 0 ≤ ∫ E in Ioi E₀, |g' E| :=
      setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ abs_nonneg _)
    positivity
  refine ⟨max 1 ((C + 1) / (4 * Real.pi ^ 3 * ε)), fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hlpos : 0 < l := lt_of_lt_of_le zero_lt_one hl1
  have hl2 : (C + 1) / (4 * Real.pi ^ 3 * ε) ≤ l := le_trans (le_max_right _ _) hl
  rw [Real.dist_eq]
  calc
    |l * zOsc β E₀ phi f (fun E ↦ l * Nbar E) -
        thresholdCase1Repaired β E₀ (f E₀) (ρbar E₀) phi|
      ≤ (4 * Real.pi ^ 3 * l)⁻¹ * C := hbound l hlpos
    _ < (4 * Real.pi ^ 3 * l)⁻¹ * (C + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one C) (by positivity)
    _ ≤ ε := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi ^ 3 * ε)).mp hl2
        linarith

/-- Erratum disproof for Section 3.3.1 eq (3.29): the paper's printed formula differs from the
repaired leading coefficient by the exact factor `-π⁻¹`, and is strictly unequal with opposite sign
whenever `f₀ ≠ 0`, `ρ₀ ≠ 0`, and `sin(2φ) ≠ 0`. -/
theorem threshold_eq_3_29_erratum (β E₀ f₀ ρ₀ phi : ℝ) :
    thresholdCase1Repaired β E₀ f₀ ρ₀ phi =
        -Real.pi⁻¹ * thresholdCase1Printed β E₀ f₀ ρ₀ phi ∧
      (f₀ ≠ 0 → ρ₀ ≠ 0 → Real.sin (2 * phi) ≠ 0 →
        thresholdCase1Printed β E₀ f₀ ρ₀ phi ≠ thresholdCase1Repaired β E₀ f₀ ρ₀ phi ∧
          thresholdCase1Printed β E₀ f₀ ρ₀ phi *
            thresholdCase1Repaired β E₀ f₀ ρ₀ phi < 0) := by
  have hrel : thresholdCase1Repaired β E₀ f₀ ρ₀ phi =
      -Real.pi⁻¹ * thresholdCase1Printed β E₀ f₀ ρ₀ phi := by
    simp only [thresholdCase1Repaired_apply, thresholdCase1Printed_apply]
    ring
  refine ⟨hrel, fun hf hρ hsin ↦ ?_⟩
  have hpr_ne : thresholdCase1Printed β E₀ f₀ ρ₀ phi ≠ 0 := by
    rw [thresholdCase1Printed_apply]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hf) hsin)
      (mul_ne_zero (by positivity) hρ)
  have hprod : thresholdCase1Printed β E₀ f₀ ρ₀ phi *
      thresholdCase1Repaired β E₀ f₀ ρ₀ phi < 0 := by
    rw [hrel]
    have hsq : 0 < thresholdCase1Printed β E₀ f₀ ρ₀ phi ^ 2 := sq_pos_of_ne_zero hpr_ne
    have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    nlinarith
  exact ⟨fun heq ↦ by
      rw [heq] at hprod
      linarith [sq_nonneg (thresholdCase1Repaired β E₀ f₀ ρ₀ phi)],
    hprod⟩

/-- Concrete non-vacuity witness for `threshold_eq_3_29_erratum`. -/
theorem threshold_eq_3_29_erratum_witness :
    0 < thresholdCase1Printed 1 0 1 1 (Real.pi / 4) ∧
      thresholdCase1Repaired 1 0 1 1 (Real.pi / 4) < 0 ∧
      thresholdCase1Printed 1 0 1 1 (Real.pi / 4) ≠
        thresholdCase1Repaired 1 0 1 1 (Real.pi / 4) := by
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hpr : thresholdCase1Printed 1 0 1 1 (Real.pi / 4) = (2 * Real.pi)⁻¹ := by
    simp [thresholdCase1Printed_apply, hsin]
  have hrep : thresholdCase1Repaired 1 0 1 1 (Real.pi / 4) = -(2 * Real.pi ^ 2)⁻¹ := by
    simp [thresholdCase1Repaired_apply, hsin]
    ring
  rw [hpr, hrep]
  have h1 : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have h2 : -(2 * Real.pi ^ 2)⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (by positivity)
  exact ⟨h1, h2, ne_of_gt (lt_trans h2 h1)⟩

end ThresholdCase1

/-! ### Section 3.3.1 Case 2: Linearly Vanishing Threshold Density (`ρ̄(E₀) = 0, ρ̄'(E₀) > 0`) -/

section ThresholdCase2

/-- Leading threshold formula printed in the paper for `ρ̄(E₀) = 0, ρ̄'(E₀) > 0`, missing the
overall factor `-1/π` from the definition of `Z_osc`. -/
noncomputable def thresholdCase2Printed (β E₀ f₀ ρ'₀ phi : ℝ) : ℝ :=
  Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.sqrt ρ'₀)

theorem thresholdCase2Printed_def :
    thresholdCase2Printed = fun β E₀ f₀ ρ'₀ phi ↦
      Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.sqrt ρ'₀) := by rfl

@[simp]
theorem thresholdCase2Printed_apply (β E₀ f₀ ρ'₀ phi : ℝ) :
    thresholdCase2Printed β E₀ f₀ ρ'₀ phi =
      Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.sqrt ρ'₀) := by rfl

/-- Repaired leading threshold formula for `ρ̄(E₀) = 0, ρ̄'(E₀) > 0`, restoring the overall `-1/π`
factor from `Z_osc`. -/
noncomputable def thresholdCase2Repaired (β E₀ f₀ ρ'₀ phi : ℝ) : ℝ :=
  -Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.pi * Real.sqrt ρ'₀)

theorem thresholdCase2Repaired_def :
    thresholdCase2Repaired = fun β E₀ f₀ ρ'₀ phi ↦
      -Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) /
        (2 * Real.pi * Real.sqrt ρ'₀) := by rfl

@[simp]
theorem thresholdCase2Repaired_apply (β E₀ f₀ ρ'₀ phi : ℝ) :
    thresholdCase2Repaired β E₀ f₀ ρ'₀ phi =
      -Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) /
        (2 * Real.pi * Real.sqrt ρ'₀) := by rfl

private lemma cos_pi_div_four_sub_eq (phi : ℝ) :
    Real.cos (Real.pi / 4 - 2 * phi) =
      (Real.cos (2 * phi) + Real.sin (2 * phi)) / Real.sqrt 2 := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2]
  rw [hsq]

private lemma tendsto_integral_exp_mul_deriv_neg {F f : ℝ → ℝ}
    (hF : ∀ y, HasDerivAt F (-f y) y)
    (hf_cont : Continuous f)
    (hf_bdd : ∃ B, ∀ y, |f y| ≤ B)
    (hF_lim : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * f y)
      (𝓝[>] 0) (𝓝 (F 0)) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ (hF y).continuousAt
  obtain ⟨B, hB⟩ := hf_bdd
  -- First prove `F` is bounded on `[0, ∞)`.
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hF_lim) 1 zero_lt_one
  have hF_bdd_Icc : ∃ M₀ ≥ 0, ∀ y ∈ Icc (0 : ℝ) (max 0 R₀), |F y| ≤ M₀ := by
    have hcomp : IsCompact (Icc (0 : ℝ) (max 0 R₀)) := isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hF_cont.continuousOn
    exact ⟨max M₀ 0, le_max_right _ _, fun y hy ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM₀ y hy) (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hF_bdd_Icc
  have hF_bdd : ∀ y ∈ Ici (0 : ℝ), |F y| ≤ max M₀ 1 := by
    intro y hy
    by_cases hle : y ≤ max 0 R₀
    · exact le_trans (hM₀ y ⟨hy, hle⟩) (le_max_left _ _)
    · have hyR : R₀ ≤ y := le_trans (le_max_right 0 R₀) (le_of_not_ge hle)
      have h1 := hR₀ y hyR
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans h1.le (le_max_right _ _)
  -- Exact IBP identity for `ε > 0`.
  have hibp_eq : ∀ ε : ℝ, 0 < ε →
      ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * f y =
        F 0 - ε * ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * F y := by
    intro ε hε
    have hintExp : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
    have hintf : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * f y) (Ioi 0) := by
      refine Integrable.mono' (hintExp.const_mul (max B 0)) ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cont
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hBy : |f y| ≤ max B 0 := le_trans (hB y) (le_max_left _ _)
        nlinarith [Real.exp_pos (-ε * y)]
    have hintF : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * F y) (Ioi 0) := by
      refine Integrable.mono' (hintExp.const_mul (max M₀ 1)) ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hF_cont
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hFy := hF_bdd y (le_of_lt hy)
        nlinarith [Real.exp_pos (-ε * y)]
    have hu : ∀ y ∈ Ici (0 : ℝ),
        HasDerivAt (fun t ↦ Real.exp (-ε * t)) (-ε * Real.exp (-ε * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t ↦ -ε * t) (-ε) y := by
        simpa using (hasDerivAt_id y).const_mul (-ε)
      simpa [mul_comm] using h1.exp
    have hv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -F t) (f y) y := fun y _ ↦ by
      simpa only [Pi.neg_def, neg_neg] using (hF y).neg
    have hlim : Tendsto (fun y ↦ Real.exp (-ε * y) * (-F y)) atTop (𝓝 0) := by
      have hexpLim : Tendsto (fun y ↦ Real.exp (-ε * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_id)
      simpa using hexpLim.mul hF_lim.neg
    have hintu'v : IntegrableOn (fun y ↦ (-ε * Real.exp (-ε * y)) * (-F y)) (Ioi 0) := by
      have h1 := hintF.const_mul ε
      exact MeasureTheory.Integrable.congr h1 (Filter.Eventually.of_forall fun y ↦ by ring)
    have hres := integral_Ioi_ibp_zero hu hv hintf hintu'v hlim
    have hrem : ∫ y in Ioi (0 : ℝ), (-ε * Real.exp (-ε * y)) * (-F y) =
        ε * ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * F y := by
      rw [← integral_const_mul]
      congr 1; ext y; ring
    rw [hrem] at hres
    simp only [mul_zero, Real.exp_zero, neg_mul, one_mul, neg_neg] at hres
    simpa [neg_mul] using hres
  -- Show `ε * ∫_0^∞ exp(-ε y) F(y) dy → 0` as `ε → 0⁺`.
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨A₀, hA₀⟩ := (Metric.tendsto_atTop.mp hF_lim) (δ / 2) (half_pos hδ)
  set A : ℝ := max 1 A₀
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left 1 A₀)
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  refine ⟨δ / (2 * M * A), by positivity, fun ε hεpos hεdist ↦ ?_⟩
  rw [Set.mem_Ioi] at hεpos
  rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεdist
  rw [Real.dist_eq, hibp_eq ε hεpos, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hεpos]
  have hintExp : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hεpos) 0
  have hintF : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * F y) (Ioi 0) := by
    refine Integrable.mono' (hintExp.const_mul M) ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hF_cont
        ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-ε * y), hF_bdd y (le_of_lt hy)]
  have hunion : Ioi (0 : ℝ) = Ioc 0 A ∪ Ioi A := (Ioc_union_Ioi_eq_Ioi hApos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) A) (Ioi A) := Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * F y) (Ioc 0 A) :=
    hintF.mono_set (by rw [hunion]; exact subset_union_left)
  have hint2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * F y) (Ioi A) :=
    hintF.mono_set (by rw [hunion]; exact subset_union_right)
  have hsplit : ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * F y =
      (∫ y in Ioc 0 A, Real.exp (-ε * y) * F y) + (∫ y in Ioi A, Real.exp (-ε * y) * F y) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hb1 : |∫ y in Ioc 0 A, Real.exp (-ε * y) * F y| ≤ M * A := by
    calc
      |∫ y in Ioc 0 A, Real.exp (-ε * y) * F y|
        ≤ ∫ y in Ioc 0 A, |Real.exp (-ε * y) * F y| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ Real.exp (-ε * y) * F y)
      _ ≤ ∫ _ in Ioc 0 A, M := by
          refine setIntegral_mono_on hint1.abs (integrableOn_const (by simp))
            measurableSet_Ioc (fun y hy ↦ ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
          have hFy : |F y| ≤ M := hF_bdd y (le_of_lt hy.1)
          nlinarith [Real.exp_pos (-ε * y), abs_nonneg (F y)]
      _ = M * A := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hApos.le, sub_zero,
            mul_comm]
  have hb2 : |∫ y in Ioi A, Real.exp (-ε * y) * F y| ≤ (δ / 2) / ε := by
    have hintExpA : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y)) (Ioi A) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hεpos) A
    have hvalExp : ∫ y in Ioi A, Real.exp (-ε * y) = Real.exp (-ε * A) / ε := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hεpos) A
      rw [h]; ring
    calc
      |∫ y in Ioi A, Real.exp (-ε * y) * F y|
        ≤ ∫ y in Ioi A, |Real.exp (-ε * y) * F y| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ Real.exp (-ε * y) * F y)
      _ ≤ ∫ y in Ioi A, (δ / 2) * Real.exp (-ε * y) := by
          refine setIntegral_mono_on hint2.abs (hintExpA.const_mul _) measurableSet_Ioi
            (fun y hy ↦ ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hFy : |F y| ≤ δ / 2 := by
            have hyA0 : A₀ ≤ y := le_trans (le_max_right 1 A₀) (le_of_lt hy)
            have h1 := hA₀ y hyA0
            rw [Real.dist_eq, sub_zero] at h1
            exact h1.le
          nlinarith [Real.exp_pos (-ε * y)]
      _ = (δ / 2) * (Real.exp (-ε * A) / ε) := by rw [integral_const_mul, hvalExp]
      _ ≤ (δ / 2) * (1 / ε) := by
          have hexp1 : Real.exp (-ε * A) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          gcongr
      _ = (δ / 2) / ε := by ring
  calc
    ε * |∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * F y|
      ≤ ε * (|∫ y in Ioc 0 A, Real.exp (-ε * y) * F y| +
          |∫ y in Ioi A, Real.exp (-ε * y) * F y|) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hεpos.le
    _ ≤ ε * (M * A + (δ / 2) / ε) := by gcongr
    _ = ε * (M * A) + δ / 2 := by field_simp [hεpos.ne']
    _ < (δ / (2 * M * A)) * (M * A) + δ / 2 := by gcongr
    _ = δ := by field_simp [hMpos.ne', hApos.ne']; ring

/-- Exact improper Fresnel integral for Threshold Case 2 (`a = ρ̄'(E₀) > 0`). -/
theorem tendsto_fresnel_threshold_improper {a : ℝ} (ha : 0 < a) (E₀ phi : ℝ) :
    Tendsto
      (fun R : ℝ ↦ -(Real.pi⁻¹) * ∫ E in E₀..R, Real.cos (Real.pi * a * (E - E₀) ^ 2 - 2 * phi))
      atTop (𝓝 (-Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.pi * Real.sqrt a))) := by
  set s : ℝ := Real.sqrt (Real.pi * a)
  have hspos : 0 < s := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ha)
  have hssq : s ^ 2 = Real.pi * a := Real.sq_sqrt (mul_pos Real.pi_pos ha).le
  have hsub : ∀ R : ℝ,
      ∫ E in E₀..R, Real.cos (Real.pi * a * (E - E₀) ^ 2 - 2 * phi) =
        s⁻¹ * (Real.cos (2 * phi) * (∫ y in (0 : ℝ)..(s * (R - E₀)), Real.cos (y ^ 2)) +
          Real.sin (2 * phi) * (∫ y in (0 : ℝ)..(s * (R - E₀)), Real.sin (y ^ 2))) := by
    intro R
    have hcomp : ∫ y in (0 : ℝ)..(s * (R - E₀)), Real.cos (y ^ 2 - 2 * phi) =
        s * ∫ E in E₀..R, Real.cos ((s * (E - E₀)) ^ 2 - 2 * phi) := by
      have h1 := intervalIntegral.integral_comp_mul_sub
        (fun y ↦ Real.cos (y ^ 2 - 2 * phi)) (a := E₀) (b := R) hspos.ne' (s * E₀)
      have hmul : ∀ x, s * x - s * E₀ = s * (x - E₀) := fun x ↦ by ring
      simp only [hmul, sub_self, mul_zero, smul_eq_mul] at h1
      rw [h1, mul_inv_cancel_left₀ hspos.ne']
    have harg : ∀ E, Real.pi * a * (E - E₀) ^ 2 - 2 * phi = (s * (E - E₀)) ^ 2 - 2 * phi := by
      intro E; rw [mul_pow, hssq]
    have hstep : ∫ E in E₀..R, Real.cos (Real.pi * a * (E - E₀) ^ 2 - 2 * phi) =
        s⁻¹ * ∫ y in (0 : ℝ)..(s * (R - E₀)), Real.cos (y ^ 2 - 2 * phi) := by
      simp_rw [harg]
      rw [hcomp, inv_mul_cancel_left₀ hspos.ne']
    rw [hstep]
    congr 1
    have hcos_sub : (fun y : ℝ ↦ Real.cos (y ^ 2 - 2 * phi)) =
        fun y : ℝ ↦ Real.cos (2 * phi) * Real.cos (y ^ 2) +
          Real.sin (2 * phi) * Real.sin (y ^ 2) := by
      ext y; rw [Real.cos_sub]; ring
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ Real.cos (2 * phi) * Real.cos (y ^ 2))
        volume 0 (s * (R - E₀)) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (s * (R - E₀))
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ Real.sin (2 * phi) * Real.sin (y ^ 2))
        volume 0 (s * (R - E₀)) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (s * (R - E₀))
    rw [hcos_sub, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hsub]
  have hB : Tendsto (fun R : ℝ ↦ s * (R - E₀)) atTop atTop :=
    Tendsto.const_mul_atTop hspos (tendsto_id.atTop_add tendsto_const_nhds)
  have hC := (Real.tendsto_intervalIntegral_cos_sq_atTop 0).comp hB
  have hS := (Real.tendsto_intervalIntegral_sin_sq_atTop 0).comp hB
  have hlim := (((hC.const_mul (Real.cos (2 * phi))).add
    (hS.const_mul (Real.sin (2 * phi)))).const_mul s⁻¹).const_mul (-(Real.pi⁻¹))
  dsimp only [Function.comp_apply] at hlim
  convert hlim using 1
  congr 1
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, cos_pi_div_four_sub_eq]
  have hsqrt_div : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  have hs_eq : s = Real.sqrt Real.pi * Real.sqrt a := Real.sqrt_mul Real.pi_pos.le a
  rw [hsqrt_div, hs_eq]
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsa : Real.sqrt a ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hspi, hsa, hs2]

private lemma zOsc_quadratic_eq_scaled_fresnel {a : ℝ} (ha : 0 < a) (β E₀ phi f₀ : ℝ) :
    zOsc β E₀ phi (fun _ ↦ f₀) (fun E ↦ (a / 2) * (E - E₀) ^ 2) =
      -(Real.pi⁻¹) * f₀ * Real.exp (-β * E₀) * (Real.sqrt (Real.pi * a))⁻¹ *
        ∫ y in Ioi (0 : ℝ), Real.exp (-(β / Real.sqrt (Real.pi * a)) * y) *
          Real.cos (y ^ 2 - 2 * phi) := by
  set s : ℝ := Real.sqrt (Real.pi * a)
  have hspos : 0 < s := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ha)
  have hssq : s ^ 2 = Real.pi * a := Real.sq_sqrt (mul_pos Real.pi_pos ha).le
  rw [zOsc_apply]
  have hshift :
      ∫ E in Ioi E₀, Real.exp (-β * E) * f₀ *
          Real.cos (2 * Real.pi * ((a / 2) * (E - E₀) ^ 2) - 2 * phi) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-β * (u + E₀)) * f₀ *
          Real.cos (Real.pi * a * u ^ 2 - 2 * phi) := by
    have h1 := (MeasureTheory.measurePreserving_add_right volume E₀).setIntegral_preimage_emb
      (measurableEmbedding_addRight E₀)
      (fun E ↦ Real.exp (-β * E) * f₀ *
        Real.cos (2 * Real.pi * ((a / 2) * (E - E₀) ^ 2) - 2 * phi))
      (Ioi E₀)
    rw [Set.preimage_add_const_Ioi, sub_self] at h1
    rw [← h1]
    congr 1; ext u
    have htrig : 2 * Real.pi * ((a / 2) * (u + E₀ - E₀) ^ 2) - 2 * phi =
        Real.pi * a * u ^ 2 - 2 * phi := by ring
    rw [htrig]
  rw [hshift]
  have hscale :
      ∫ u in Ioi (0 : ℝ), Real.exp (-β * (u + E₀)) * f₀ *
          Real.cos (Real.pi * a * u ^ 2 - 2 * phi) =
        s⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-β * (s⁻¹ * y + E₀)) * f₀ *
          Real.cos (y ^ 2 - 2 * phi) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u ↦ Real.exp (-β * (u + E₀)) * f₀ * Real.cos (Real.pi * a * u ^ 2 - 2 * phi))
      (0 : ℝ) (inv_pos.mpr hspos)
    simp only [mul_zero, smul_eq_mul, inv_inv] at h1
    have harg : ∀ y : ℝ, Real.pi * a * (s⁻¹ * y) ^ 2 - 2 * phi = y ^ 2 - 2 * phi := by
      intro y
      rw [mul_pow, inv_pow, hssq]
      field_simp [(mul_pos Real.pi_pos ha).ne']
    simp_rw [harg] at h1
    rw [h1, inv_mul_cancel_left₀ hspos.ne']
  rw [hscale]
  have hfactor :
      ∫ y in Ioi (0 : ℝ), Real.exp (-β * (s⁻¹ * y + E₀)) * f₀ * Real.cos (y ^ 2 - 2 * phi) =
        f₀ * Real.exp (-β * E₀) *
          ∫ y in Ioi (0 : ℝ), Real.exp (-(β / s) * y) * Real.cos (y ^ 2 - 2 * phi) := by
    rw [← integral_const_mul]
    congr 1; ext y
    have hexp : Real.exp (-β * (s⁻¹ * y + E₀)) = Real.exp (-β * E₀) * Real.exp (-(β / s) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfactor]
  ring

private lemma tendsto_damped_fresnel_nhdsGT_zero (phi : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * Real.cos (y ^ 2 - 2 * phi))
      (𝓝[>] 0) (𝓝 (Real.sqrt (Real.pi / 2) / 2 * (Real.cos (2 * phi) + Real.sin (2 * phi)))) := by
  have hcos := tendsto_integral_exp_mul_deriv_neg
    Real.hasDerivAt_fresnelCosTail
    (Real.continuous_cos.comp (continuous_pow 2))
    ⟨1, fun y ↦ Real.abs_cos_le_one _⟩
    Real.tendsto_fresnelCosTail_atTop
  have hsin := tendsto_integral_exp_mul_deriv_neg
    Real.hasDerivAt_fresnelSinTail
    (Real.continuous_sin.comp (continuous_pow 2))
    ⟨1, fun y ↦ Real.abs_sin_le_one _⟩
    Real.tendsto_fresnelSinTail_atTop
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * Real.cos (y ^ 2 - 2 * phi) =
        Real.cos (2 * phi) * (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * Real.cos (y ^ 2)) +
          Real.sin (2 * phi) * (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * Real.sin (y ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hintExp : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ 2) (Ioi 0) := (continuous_pow 2).continuousOn
    have hb := integrableOn_Ioi_mul_trig_bound hintExp hcont
    have hpt : (fun y : ℝ ↦ Real.exp (-ε * y) * Real.cos (y ^ 2 - 2 * phi)) =
        fun y : ℝ ↦ Real.cos (2 * phi) * (Real.exp (-ε * y) * Real.cos (y ^ 2)) +
          Real.sin (2 * phi) * (Real.exp (-ε * y) * Real.sin (y ^ 2)) := by
      ext y; rw [Real.cos_sub]; ring
    rw [hpt, integral_add (hb.1.const_mul _) (hb.2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [tendsto_congr' heq]
  have hlim := (hcos.const_mul (Real.cos (2 * phi))).add (hsin.const_mul (Real.sin (2 * phi)))
  convert hlim using 1
  congr 1
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]
  ring

/-- Rigorous stationary-phase asymptotic theorem for Threshold Case 2: for `β > 0`, as
`a = ρ̄'(E₀) → ∞`, `√a * zOsc β E₀ phi (fun _ ↦ f₀) (fun E ↦ (a / 2) * (E - E₀)^2)` converges
to `-e^{-β E₀} f₀ cos(π/4 - 2φ) / (2π)`. -/
theorem tendsto_sqrt_mul_zOsc_quadratic_atTop {β : ℝ} (hβ : 0 < β) (E₀ phi f₀ : ℝ) :
    Tendsto
      (fun a : ℝ ↦ Real.sqrt a * zOsc β E₀ phi (fun _ ↦ f₀) (fun E ↦ (a / 2) * (E - E₀) ^ 2))
      atTop (𝓝 (-Real.exp (-β * E₀) * f₀ * Real.cos (Real.pi / 4 - 2 * phi) / (2 * Real.pi))) := by
  have heq : ∀ᶠ a : ℝ in atTop,
      Real.sqrt a * zOsc β E₀ phi (fun _ ↦ f₀) (fun E ↦ (a / 2) * (E - E₀) ^ 2) =
        -(Real.pi⁻¹) * f₀ * Real.exp (-β * E₀) * (Real.sqrt Real.pi)⁻¹ *
          ∫ y in Ioi (0 : ℝ), Real.exp (-(β / Real.sqrt (Real.pi * a)) * y) *
            Real.cos (y ^ 2 - 2 * phi) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [zOsc_quadratic_eq_scaled_fresnel ha β E₀ phi f₀, Real.sqrt_mul Real.pi_pos.le a]
    have hsa : Real.sqrt a ≠ 0 := by positivity
    field_simp [hsa]
  rw [tendsto_congr' heq]
  have hε : Tendsto (fun a : ℝ ↦ β / Real.sqrt (Real.pi * a)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun a : ℝ ↦ Real.sqrt (Real.pi * a)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul β
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact div_pos hβ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ha))
  have hlim := ((tendsto_damped_fresnel_nhdsGT_zero phi).comp hε).const_mul
    (-(Real.pi⁻¹) * f₀ * Real.exp (-β * E₀) * (Real.sqrt Real.pi)⁻¹)
  dsimp only [Function.comp_apply] at hlim
  convert hlim using 1
  congr 1
  rw [cos_pi_div_four_sub_eq, Real.sqrt_div Real.pi_pos.le 2]
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hspi, hs2]

/-- Erratum disproof for Section 3.3.1 eq (3.30): the paper's printed formula differs from the
repaired leading coefficient by the exact factor `-π⁻¹`, and is strictly unequal with opposite sign
whenever `f₀ ≠ 0`, `ρ'₀ > 0`, and `cos(π/4 - 2φ) ≠ 0`. -/
theorem threshold_eq_3_30_erratum (β E₀ f₀ ρ'₀ phi : ℝ) :
    thresholdCase2Repaired β E₀ f₀ ρ'₀ phi =
        -Real.pi⁻¹ * thresholdCase2Printed β E₀ f₀ ρ'₀ phi ∧
      (f₀ ≠ 0 → 0 < ρ'₀ → Real.cos (Real.pi / 4 - 2 * phi) ≠ 0 →
        thresholdCase2Printed β E₀ f₀ ρ'₀ phi ≠ thresholdCase2Repaired β E₀ f₀ ρ'₀ phi ∧
          thresholdCase2Printed β E₀ f₀ ρ'₀ phi *
            thresholdCase2Repaired β E₀ f₀ ρ'₀ phi < 0) := by
  have hrel : thresholdCase2Repaired β E₀ f₀ ρ'₀ phi =
      -Real.pi⁻¹ * thresholdCase2Printed β E₀ f₀ ρ'₀ phi := by
    simp only [thresholdCase2Repaired_apply, thresholdCase2Printed_apply]
    ring
  refine ⟨hrel, fun hf hρ' hcos ↦ ?_⟩
  have hpr_ne : thresholdCase2Printed β E₀ f₀ ρ'₀ phi ≠ 0 := by
    rw [thresholdCase2Printed_apply]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hf) hcos)
      (mul_ne_zero (by positivity) (Real.sqrt_pos.mpr hρ').ne')
  have hprod : thresholdCase2Printed β E₀ f₀ ρ'₀ phi *
      thresholdCase2Repaired β E₀ f₀ ρ'₀ phi < 0 := by
    rw [hrel]
    have hsq : 0 < thresholdCase2Printed β E₀ f₀ ρ'₀ phi ^ 2 := sq_pos_of_ne_zero hpr_ne
    have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    nlinarith
  exact ⟨fun heq ↦ by
      rw [heq] at hprod
      linarith [sq_nonneg (thresholdCase2Repaired β E₀ f₀ ρ'₀ phi)],
    hprod⟩

/-- Concrete non-vacuity witness for `threshold_eq_3_30_erratum`. -/
theorem threshold_eq_3_30_erratum_witness :
    0 < thresholdCase2Printed 1 0 1 1 (Real.pi / 8) ∧
      thresholdCase2Repaired 1 0 1 1 (Real.pi / 8) < 0 ∧
      thresholdCase2Printed 1 0 1 1 (Real.pi / 8) ≠
        thresholdCase2Repaired 1 0 1 1 (Real.pi / 8) := by
  have hcos : Real.cos (Real.pi / 4 - 2 * (Real.pi / 8)) = 1 := by
    rw [show Real.pi / 4 - 2 * (Real.pi / 8) = 0 by ring, Real.cos_zero]
  have hpr : thresholdCase2Printed 1 0 1 1 (Real.pi / 8) = 2⁻¹ := by
    simp [thresholdCase2Printed_apply, hcos]
  have hrep : thresholdCase2Repaired 1 0 1 1 (Real.pi / 8) = -(2 * Real.pi)⁻¹ := by
    simp [thresholdCase2Repaired_apply, hcos]
    ring
  rw [hpr, hrep]
  have h1 : (0 : ℝ) < 2⁻¹ := by positivity
  have h2 : -(2 * Real.pi)⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (by positivity)
  exact ⟨h1, h2, ne_of_gt (lt_trans h2 h1)⟩

end ThresholdCase2

/-! ### Section 3.3.1 Case 3: Integrable Power-Law Singularity -/

section ThresholdCase3

/-- Integrability of the oscillatory partition integrand on `(E₀, ∞)` for an integrable power-law
singularity `f(E) = c₀ (E - E₀)^(ν - 1)` with `ν ∈ (0, 1)` and `β > 0`. -/
theorem integrableOn_zOsc_powerLaw {β ν : ℝ} (hβ : 0 < β) (hν0 : 0 < ν) (hν1 : ν < 1)
    (E₀ phi c₀ : ℝ) {Nbar : ℝ → ℝ} (hNcont : ContinuousOn Nbar (Ioi E₀)) :
    IntegrableOn
      (fun E ↦ Real.exp (-β * E) * (c₀ * (E - E₀) ^ (ν - 1)) *
        Real.cos (2 * Real.pi * Nbar E - 2 * phi)) (Ioi E₀) := by
  have hunion : Ioi E₀ = Ioc E₀ (E₀ + 1) ∪ Ioi (E₀ + 1) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hbase : IntegrableOn (fun E ↦ Real.exp (-β * E) * (E - E₀) ^ (ν - 1)) (Ioi E₀) := by
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · -- On `(E₀, E₀ + 1]`, `exp(-β E) ≤ exp(-β E₀)` and `(E - E₀)^(ν - 1)` is integrable.
      have hrpow0 : IntegrableOn (fun u : ℝ ↦ u ^ (ν - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
      have hrpow : IntegrableOn (fun E : ℝ ↦ (E - E₀) ^ (ν - 1)) (Ioc E₀ (E₀ + 1)) := by
        have hcomp :=
          (MeasureTheory.measurePreserving_sub_right volume E₀).integrableOn_comp_preimage
            (measurableEmbedding_subRight E₀) (f := fun u : ℝ ↦ u ^ (ν - 1)) (s := Ioc 0 1)
        rw [Set.preimage_sub_const_Ioc, zero_add, add_comm 1 E₀] at hcomp
        exact hcomp.mpr hrpow0
      refine Integrable.mono' (hrpow.const_mul (Real.exp (-β * E₀))) ?_ ?_
      · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ?_).aestronglyMeasurable measurableSet_Ioc
        refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) (fun E hE ↦ ?_)
        left; linarith [hE.1]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
        have hpos : 0 < E - E₀ := sub_pos.mpr hE.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        have hexp : Real.exp (-β * E) ≤ Real.exp (-β * E₀) :=
          Real.exp_le_exp.mpr (by nlinarith [hE.1])
        exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hpos.le _)
    · -- On `(E₀ + 1, ∞)`, `(E - E₀)^(ν - 1) ≤ 1` and `exp(-β E)` is integrable.
      have hintExp : IntegrableOn (fun E : ℝ ↦ Real.exp (-β * E)) (Ioi (E₀ + 1)) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) (E₀ + 1)
      refine Integrable.mono' hintExp ?_ ?_
      · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ?_).aestronglyMeasurable measurableSet_Ioi
        refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) (fun E hE ↦ ?_)
        left; linarith [mem_Ioi.mp hE]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
        have hgt1 : 1 < E - E₀ := by linarith [mem_Ioi.mp hE]
        have hpos : 0 < E - E₀ := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        have hr1 : (E - E₀) ^ (ν - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith)
        exact mul_le_of_le_one_right (Real.exp_pos _).le hr1
  have hθcont : ContinuousOn (fun E ↦ 2 * Real.pi * Nbar E - 2 * phi) (Ioi E₀) :=
    (continuousOn_const.mul hNcont).sub continuousOn_const
  have h1 := (integrableOn_Ioi_mul_trig_bound (hbase.const_mul c₀) hθcont).1
  refine h1.congr_fun (fun E _ ↦ by ring) measurableSet_Ioi

/-- Exact `ρ₀^(-ν)` scaling identity for Threshold Case 3 via the substitution `u = ρ₀ (E - E₀)`. -/
theorem zOsc_powerLaw_scaling {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (β E₀ phi c₀ ν : ℝ) :
    zOsc β E₀ phi (fun E ↦ c₀ * (E - E₀) ^ (ν - 1)) (fun E ↦ ρ₀ * (E - E₀)) =
      Real.exp (-β * E₀) * ρ₀ ^ (-ν) *
        zOsc (β / ρ₀) 0 phi (fun u ↦ c₀ * u ^ (ν - 1)) id := by
  rw [zOsc_apply, zOsc_apply]
  have hshift :
      ∫ E in Ioi E₀, Real.exp (-β * E) * (c₀ * (E - E₀) ^ (ν - 1)) *
          Real.cos (2 * Real.pi * (ρ₀ * (E - E₀)) - 2 * phi) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-β * (t + E₀)) * (c₀ * t ^ (ν - 1)) *
          Real.cos (2 * Real.pi * (ρ₀ * t) - 2 * phi) := by
    have h1 := (MeasureTheory.measurePreserving_add_right volume E₀).setIntegral_preimage_emb
      (measurableEmbedding_addRight E₀)
      (fun E ↦ Real.exp (-β * E) * (c₀ * (E - E₀) ^ (ν - 1)) *
        Real.cos (2 * Real.pi * (ρ₀ * (E - E₀)) - 2 * phi))
      (Ioi E₀)
    rw [Set.preimage_add_const_Ioi, sub_self] at h1
    rw [← h1]
    congr 1; ext t
    simp only [add_sub_cancel_right]
  rw [hshift]
  have hscale :
      ∫ t in Ioi (0 : ℝ), Real.exp (-β * (t + E₀)) * (c₀ * t ^ (ν - 1)) *
          Real.cos (2 * Real.pi * (ρ₀ * t) - 2 * phi) =
        ρ₀⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-β * (ρ₀⁻¹ * u + E₀)) *
          (c₀ * (ρ₀⁻¹ * u) ^ (ν - 1)) * Real.cos (2 * Real.pi * u - 2 * phi) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t ↦ Real.exp (-β * (t + E₀)) * (c₀ * t ^ (ν - 1)) *
        Real.cos (2 * Real.pi * (ρ₀ * t) - 2 * phi))
      (0 : ℝ) (inv_pos.mpr hρ₀)
    simp only [mul_zero, smul_eq_mul, inv_inv] at h1
    have hmul : ∀ u : ℝ, ρ₀ * (ρ₀⁻¹ * u) = u := fun u ↦ mul_inv_cancel_left₀ hρ₀.ne' u
    simp_rw [hmul] at h1
    rw [h1, inv_mul_cancel_left₀ hρ₀.ne']
  rw [hscale]
  have hcongr :
      ∫ u in Ioi (0 : ℝ), Real.exp (-β * (ρ₀⁻¹ * u + E₀)) * (c₀ * (ρ₀⁻¹ * u) ^ (ν - 1)) *
          Real.cos (2 * Real.pi * u - 2 * phi) =
        Real.exp (-β * E₀) * ρ₀ ^ (1 - ν) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(β / ρ₀) * u) * (c₀ * u ^ (ν - 1)) *
            Real.cos (2 * Real.pi * u - 2 * phi) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ?_)
    have hexp : Real.exp (-β * (ρ₀⁻¹ * u + E₀)) =
        Real.exp (-β * E₀) * Real.exp (-(β / ρ₀) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow : (ρ₀⁻¹ * u) ^ (ν - 1) = ρ₀ ^ (1 - ν) * u ^ (ν - 1) := by
      rw [Real.mul_rpow (inv_pos.mpr hρ₀).le (le_of_lt hu), Real.inv_rpow hρ₀.le,
        ← Real.rpow_neg hρ₀.le, neg_sub]
    rw [hexp, hrpow]; ring
  rw [hcongr]
  have hpow : ρ₀⁻¹ * ρ₀ ^ (1 - ν) = ρ₀ ^ (-ν) := by
    rw [← Real.rpow_neg_one ρ₀, ← Real.rpow_add hρ₀]
    congr 1; ring
  calc
    -(Real.pi⁻¹) * (ρ₀⁻¹ * (Real.exp (-β * E₀) * ρ₀ ^ (1 - ν) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-(β / ρ₀) * u) * (c₀ * u ^ (ν - 1)) *
          Real.cos (2 * Real.pi * u - 2 * phi)))
      = Real.exp (-β * E₀) * (ρ₀⁻¹ * ρ₀ ^ (1 - ν)) *
          (-(Real.pi⁻¹) * ∫ u in Ioi (0 : ℝ), Real.exp (-(β / ρ₀) * u) * (c₀ * u ^ (ν - 1)) *
            Real.cos (2 * Real.pi * u - 2 * phi)) := by ring
    _ = Real.exp (-β * E₀) * ρ₀ ^ (-ν) *
          (-(Real.pi⁻¹) * ∫ u in Ioi (0 : ℝ), Real.exp (-(β / ρ₀) * u) * (c₀ * u ^ (ν - 1)) *
            Real.cos (2 * Real.pi * u - 2 * phi)) := by rw [hpow]

/-- Rescaled power-law scaling corollary (`β = b * ρ₀`), isolating the exact `ρ₀^(-ν)` factor. -/
theorem zOsc_powerLaw_rescaled {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (b E₀ phi c₀ ν : ℝ) :
    zOsc (b * ρ₀) E₀ phi (fun E ↦ c₀ * (E - E₀) ^ (ν - 1)) (fun E ↦ ρ₀ * (E - E₀)) =
      Real.exp (-b * ρ₀ * E₀) * ρ₀ ^ (-ν) *
        zOsc b 0 phi (fun u ↦ c₀ * u ^ (ν - 1)) id := by
  rw [zOsc_powerLaw_scaling hρ₀ (b * ρ₀) E₀ phi c₀ ν, mul_div_cancel_right₀ b hρ₀.ne']
  ring_nf

end ThresholdCase3

/-! ### Section 3.3.2: Hyper-Instantons -/

section HyperInstantons

/-- Gaussian saddle-point integral for `Z_forb` around a saddle `E_s`. -/
noncomputable def zForbGaussian (β Es E_pref lam0 lam2 : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ E : ℝ, Real.exp (-β * Es) * E_pref *
    Real.exp (lam0 + (1 / 2) * lam2 * (E - Es) ^ 2)

theorem zForbGaussian_def :
    zForbGaussian = fun β Es E_pref lam0 lam2 ↦
      Real.pi⁻¹ * ∫ E : ℝ, Real.exp (-β * Es) * E_pref *
        Real.exp (lam0 + (1 / 2) * lam2 * (E - Es) ^ 2) := by rfl

@[simp]
theorem zForbGaussian_apply (β Es E_pref lam0 lam2 : ℝ) :
    zForbGaussian β Es E_pref lam0 lam2 =
      Real.pi⁻¹ * ∫ E : ℝ, Real.exp (-β * Es) * E_pref *
        Real.exp (lam0 + (1 / 2) * lam2 * (E - Es) ^ 2) := by rfl

/-- Closed-form hyper-instanton saddle value `π⁻¹ e^{-β E_s} ℰ(E_s) √(2π / (-λ''(E_s)))
e^{λ(E_s)}`. -/
noncomputable def hyperInstantonVal (β Es E_pref lam0 lam2 : ℝ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-β * Es) * E_pref * Real.sqrt (2 * Real.pi / (-lam2)) * Real.exp lam0

theorem hyperInstantonVal_def :
    hyperInstantonVal = fun β Es E_pref lam0 lam2 ↦
      Real.pi⁻¹ * Real.exp (-β * Es) * E_pref *
        Real.sqrt (2 * Real.pi / (-lam2)) * Real.exp lam0 := by rfl

@[simp]
theorem hyperInstantonVal_apply (β Es E_pref lam0 lam2 : ℝ) :
    hyperInstantonVal β Es E_pref lam0 lam2 =
      Real.pi⁻¹ * Real.exp (-β * Es) * E_pref *
        Real.sqrt (2 * Real.pi / (-lam2)) * Real.exp lam0 := by rfl

/-- Saddle-point / Riemann surface node equivalence (`\label{z1pa1}` and `\label{reSh}`):
if `λ'(E_s) = -2π i ρ_+(E_s)` and `R̄^{(2)}(E_s) = R̄(E_s) + 2π i ρ_+(E_s)`, then
`λ'(E_s) = 0 ↔ ρ_+(E_s) = 0 ↔ R̄(E_s) = R̄^{(2)}(E_s)`. -/
theorem hyperInstanton_saddle_iff_node {lam ρPlus Rbar Rbar2 : ℂ → ℂ} {Es : ℂ}
    (hderiv : HasDerivAt lam (-2 * (Real.pi : ℂ) * Complex.I * ρPlus Es) Es)
    (hsheet : Rbar2 Es = Rbar Es + 2 * (Real.pi : ℂ) * Complex.I * ρPlus Es) :
    (deriv lam Es = 0 ↔ ρPlus Es = 0) ∧
      (ρPlus Es = 0 ↔ Rbar Es = Rbar2 Es) ∧
      (deriv lam Es = 0 ↔ Rbar Es = Rbar2 Es) := by
  have hc_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : deriv lam Es = 0 ↔ ρPlus Es = 0 := by
    rw [hderiv.deriv]
    have hneg : (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * ρPlus Es =
        -((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ρPlus Es) := by ring
    rw [hneg, neg_eq_zero, mul_eq_zero, or_iff_right hc_ne]
  have h2 : ρPlus Es = 0 ↔ Rbar Es = Rbar2 Es := by
    rw [hsheet]
    constructor
    · intro h; simp [h]
    · intro h
      have h0 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ρPlus Es = 0 := by
        have := sub_eq_zero.mpr h.symm
        simpa using this
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
  exact ⟨h1, h2, h1.trans h2⟩

/-- Integral representation `\label{oenw}`: if `λ(E) = -2π i ∫_{E₀}^E ρ_+(E') dE'` for continuous
`ρ_+ : ℝ → ℂ`, then `HasDerivAt λ (-2π i ρ_+(E_s)) E_s` and `λ'(E_s) = 0 ↔ ρ_+(E_s) = 0`. -/
theorem hyperInstanton_saddle_of_integral {ρPlus : ℝ → ℂ} (hcont : Continuous ρPlus) (E₀ Es : ℝ) :
    HasDerivAt (fun E : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ∫ E' in E₀..E, ρPlus E')
        (-2 * (Real.pi : ℂ) * Complex.I * ρPlus Es) Es ∧
      (deriv (fun E : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ∫ E' in E₀..E, ρPlus E') Es = 0 ↔
        ρPlus Es = 0) := by
  have hftc : HasDerivAt (fun E : ℝ ↦ ∫ E' in E₀..E, ρPlus E') (ρPlus Es) Es :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable E₀ Es)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 Es)) hcont.continuousAt
  have hd : HasDerivAt (fun E : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ∫ E' in E₀..E, ρPlus E')
      (-2 * (Real.pi : ℂ) * Complex.I * ρPlus Es) Es :=
    hftc.const_mul (-2 * (Real.pi : ℂ) * Complex.I)
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  have hc_ne : (-2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_eq_zero, or_iff_right hc_ne]

/-- Exact Gaussian saddle-point evaluation for hyper-instantons:
for `λ''(E_s) < 0`, `zForbGaussian β E_s ℰ λ₀ λ₂ = hyperInstantonVal β E_s ℰ λ₀ λ₂`. -/
theorem zForbGaussian_eq_hyperInstantonVal {lam2 : ℝ} (hlam2 : lam2 < 0)
    (β Es E_pref lam0 : ℝ) :
    zForbGaussian β Es E_pref lam0 lam2 = hyperInstantonVal β Es E_pref lam0 lam2 := by
  rw [zForbGaussian_apply, hyperInstantonVal_apply]
  have hfactor :
      (fun E : ℝ ↦ Real.exp (-β * Es) * E_pref *
        Real.exp (lam0 + (1 / 2) * lam2 * (E - Es) ^ 2)) =
      fun E : ℝ ↦ (Real.exp (-β * Es) * E_pref * Real.exp lam0) *
        Real.exp (-((-lam2) / 2) * (E - Es) ^ 2) := by
    ext E
    rw [Real.exp_add]
    have hexp : Real.exp ((1 / 2) * lam2 * (E - Es) ^ 2) =
        Real.exp (-((-lam2) / 2) * (E - Es) ^ 2) := by
      congr 1; ring
    rw [hexp]; ring
  rw [hfactor, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (f := fun x : ℝ ↦ Real.exp (-((-lam2) / 2) * x ^ 2)) Es,
    integral_gaussian ((-lam2) / 2)]
  have hdiv : Real.pi / (-lam2 / 2) = 2 * Real.pi / (-lam2) := by
    have hne : -lam2 ≠ 0 := (neg_pos.mpr hlam2).ne'
    field_simp [hne]
  rw [hdiv]
  ring

/-- Exponential suppression self-consistency condition at a saddle `E_s`:
`Re λ(E_s) < 0 ↔ 0 < -Re λ(E_s) ↔ ‖e^{λ(E_s)}‖ < 1`, while `Re λ(E_s) > 0 ↔ 1 < ‖e^{λ(E_s)}‖`. -/
theorem hyperInstanton_suppression_iff (z : ℂ) :
    (z.re < 0 ↔ 0 < -z.re) ∧
      (z.re < 0 ↔ ‖Complex.exp z‖ < 1) ∧
      (0 < z.re ↔ 1 < ‖Complex.exp z‖) := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  exact ⟨⟨neg_pos.mpr, neg_pos.mp⟩, Iff.rfl, Iff.rfl⟩

/-- Concrete non-vacuity witness for a suppressed hyper-instanton saddle (`E_s = -1`,
`λ(E) = -1 - (E + 1)^2`, `λ''(E_s) = -2 < 0`, `Re λ(E_s) = -1 < 0`). -/
theorem hyperInstanton_witness :
    let lam : ℂ → ℂ := fun E ↦ -1 - (E + 1) ^ 2
    let ρPlus : ℂ → ℂ := fun E ↦ -(Complex.I / (Real.pi : ℂ)) * (E + 1)
    let Rbar : ℂ → ℂ := fun E ↦ E
    let Rbar2 : ℂ → ℂ := fun E ↦ Rbar E + 2 * (Real.pi : ℂ) * Complex.I * ρPlus E
    HasDerivAt lam (-2 * (Real.pi : ℂ) * Complex.I * ρPlus (-1)) (-1) ∧
      deriv lam (-1) = 0 ∧
      ρPlus (-1) = 0 ∧
      Rbar (-1) = Rbar2 (-1) ∧
      ‖Complex.exp (lam (-1))‖ < 1 ∧
      0 < zForbGaussian 1 (-1) 1 (-1) (-2) := by
  intro lam ρPlus Rbar Rbar2
  have hderiv : HasDerivAt lam (-2 * (Real.pi : ℂ) * Complex.I * ρPlus (-1)) (-1) := by
    have h1 : HasDerivAt (fun E : ℂ ↦ -1 - (E + 1) ^ 2)
        (-(2 * ((-1 : ℂ) + 1) ^ (2 - 1) * 1)) (-1) :=
      (((hasDerivAt_id (-1 : ℂ)).add_const 1).pow 2).const_sub (-1)
    convert h1 using 1
    dsimp only [ρPlus]
    simp
  have hiff := hyperInstanton_saddle_iff_node hderiv (by rfl : Rbar2 (-1) = _)
  have hρ0 : ρPlus (-1) = 0 := by simp [ρPlus]
  have hd0 : deriv lam (-1) = 0 := hiff.1.mpr hρ0
  have hR : Rbar (-1) = Rbar2 (-1) := hiff.2.1.mp hρ0
  have hsupp : ‖Complex.exp (lam (-1))‖ < 1 := by
    rw [← (hyperInstanton_suppression_iff (lam (-1))).2.1]
    simp [lam]
  have hpos : 0 < zForbGaussian 1 (-1) 1 (-1) (-2) := by
    rw [zForbGaussian_eq_hyperInstantonVal (by norm_num : (-2 : ℝ) < 0), hyperInstantonVal_apply]
    positivity
  exact ⟨hderiv, hd0, hρ0, hR, hsupp, hpos⟩

end HyperInstantons

end Papers.arxiv_2608_02743
