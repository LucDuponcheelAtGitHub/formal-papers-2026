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

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2609_30515.AsymptoticPulse

/-!
# Large-`m` Regime Asymptotics (`arXiv:2609.30515v1`)

Formalizes the distinguished long-infection parameter regime `m ≫ √ε` for the traveling pulse
closure system of the eco-evolutionary SIR model: closed-form large-`m` solution `(I_asy, σ_asy²,
c_asy)`, uniqueness of the reduced system, hyperbola identity `c_asy * σ_asy² = 8 * ε²`,
comparative statics in `(m, w, R₀, ε)`, erfc/Laplace asymptotics for `r_asy`, and dominated-
convergence outer Gaussian integral limits.

## Main declarations

* `Papers.arxiv_2609_30515.largeMI`, `largeMSigmaSq`, `largeMC`:
  Closed-form large-`m` leading-order prevalence, variance, and pulse speed.
* `Papers.arxiv_2609_30515.solvesLargeMSystem_iff`, `existsUnique_largeMSystem`,
  `largeMC_mul_largeMSigmaSq`:
  Equivalence, unique solvability, and speed-variance hyperbola identity.
* `Papers.arxiv_2609_30515.strictMono_largeMI_m`, `strictMonoOn_largeMI_w`,
  `strictMonoOn_largeMI_r0`, `strictAntiOn_largeMC_m`, `strictMonoOn_largeMSigmaSq_m`,
  `strictAntiOn_largeMC_w`, `strictMonoOn_largeMSigmaSq_w`, `strictMonoOn_largeMC_r0`,
  `strictAntiOn_largeMSigmaSq_r0`, `strictMono_largeMC_eps`, `strictMono_largeMSigmaSq_eps`:
  Comparative statics of prevalence, speed, and antigenic variance.
* `Papers.arxiv_2609_30515.tendsto_erfc_div_erfcAsympSum_one`,
  `tendsto_recoveredAsy_div_largeM_nonneg`:
  Large-`m` complementary-error-function asymptotic ratio on `u ≥ 0`.
* `Papers.arxiv_2609_30515.recoveredAsyOuter`, `recoveredAsy_scale_eq`,
  `tendsto_recoveredAsy_scale_div_outer`, `isEquivalent_integral_mul_recoveredAsyOuter`,
  `isEquivalent_integral_deriv_mul_recoveredAsyOuter`:
  Outer Gaussian approximation `r_asy_outer` and closure integral asymptotics as `σ_asy → 0⁺`.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§2.4 and Appendix A, Eq. (25) and Eq. (32),
lines 434–443 and 693–731, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Private Measure-Theoretic and Kernel Helpers -/

private lemma integral_Ioi_add_left (g : ℝ → ℝ) (a : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), g (a + t) = ∫ v in Set.Ioi a, g v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_left_eq_self (fun v : ℝ ↦ (Set.Ioi a).indicator g v)
      (μ := volume) a]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : (0 : ℝ) < t
  · simp [Set.mem_Ioi.mpr ht, show a + t ∈ Set.Ioi a by simp [Set.mem_Ioi, ht]]
  · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
      Set.indicator_of_notMem (show a + t ∉ Set.Ioi a by simp [Set.mem_Ioi, ht])]

private lemma integral_Ioi_mul_add (g : ℝ → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), b * g (a + b * t) = ∫ v in Set.Ioi a, g v := by
  rw [integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi (fun x ↦ g (a + x)) 0 hb]
  simp only [smul_eq_mul, mul_zero, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  exact integral_Ioi_add_left g a

private lemma tendsto_mul_const_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ σ * c) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mul_const c)),
      eventually_of_mem self_mem_nhdsWithin fun σ (hσ : (0 : ℝ) < σ) ↦ mul_pos hσ hc⟩

private lemma isCrossImmunityKernel_continuousAt_zero {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : ContinuousAt K 0 := by
  rw [ContinuousAt, hK.eq_zero_of_nonpos le_rfl, Metric.tendsto_nhds]
  intro ε hε
  have hball := hK.tendsto_slope.eventually (gt_mem_nhds (by linarith [hK.a_pos] : a < a + 1))
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hball)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ (ε / (a + 1)), lt_min hδ₁ (div_pos hε (by linarith [hK.a_pos])), fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hz ⊢
  rcases le_or_gt z 0 with hz0 | hz0
  · rwa [hK.eq_zero_of_nonpos hz0, abs_zero]
  · have hK_lt : K z < (a + 1) * z := (div_lt_iff₀ hz0).mp
      (hδ₁_prop (by simpa [Real.dist_eq] using hz.trans_le (min_le_left _ _)) hz0)
    have hz_eps : z < ε / (a + 1) := by
      simpa [abs_of_pos hz0] using hz.trans_le (min_le_right _ _)
    rw [abs_of_pos (hK.pos_of_pos hz0)]
    exact hK_lt.trans ((lt_div_iff₀' (by linarith [hK.a_pos])).mp hz_eps)

private lemma isCrossImmunityKernel_slope_bound {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : ∃ M : ℝ, 0 < M ∧ ∀ z > 0, K z ≤ M * z := by
  have hball := hK.tendsto_slope.eventually (gt_mem_nhds (by linarith [hK.a_pos] : a < a + 1))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hball)
  refine ⟨max (a + 1) (1 / δ), by positivity, fun z hz ↦ ?_⟩
  rcases lt_or_ge z δ with hzd | hzd
  · exact (div_le_iff₀ hz).mp ((hδ_prop (by simpa [Real.dist_eq, abs_of_pos hz] using hzd)
      hz).le.trans (le_max_left _ _))
  · have h2 : 1 ≤ (1 / δ) * z := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    exact (hK.le_one z).trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le))

private lemma half_gaussian_integral :
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have hmul := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) 0 (Real.sqrt_pos.mpr zero_lt_two)
  have hid : (fun t : ℝ ↦ Real.exp (-(Real.sqrt 2 * t) ^ 2 / 2)) = fun t ↦ Real.exp (-t ^ 2) := by
    ext t; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring_nf
  rw [hid, mul_zero, smul_eq_mul] at hmul
  have hscale : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2 / 2) =
      Real.sqrt 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_mul]
  rw [hscale, TauCeti.Real.integral_Ioi_exp_neg_sq 0, TauCeti.Real.erfc_zero, mul_one,
    ← mul_div_assoc, ← Real.sqrt_mul zero_le_two]

private lemma integrableOn_id_mul_exp_half_sq :
    IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z ^ 2 / 2)) (Set.Ioi 0) ∧
      ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (-z ^ 2 / 2) = 1 := by
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (z * Real.exp (-z ^ 2 / 2)) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
      convert ((hasDerivAt_pow 2 z).neg.div_const 2) using 1; norm_num; ring
    exact h1.exp.neg.congr_deriv (by ring)
  have htop : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (n := 2) (by norm_num))).atBot_div_const zero_lt_two)).neg
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun z hz ↦ mul_nonneg (le_of_lt (Set.mem_Ioi.mp hz)) (Real.exp_pos _).le) htop
  exact ⟨hint, by rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]; simp⟩

private lemma tendsto_kernel_div_nhdsGT_zero {K : ℝ → ℝ} (hK : IsCrossImmunityKernel K 1)
    {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun σ : ℝ ↦ K (σ * c * z) / (σ * c)) (𝓝[>] 0) (𝓝 z) := by
  have hσz : Tendsto (fun σ : ℝ ↦ σ * c * z) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_mul_const_nhdsGT_zero (mul_pos hc hz)).congr (fun σ ↦ by ring)
  have h1 := (hK.tendsto_slope.comp hσz).mul_const z
  rw [one_mul] at h1
  refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : (0 : ℝ) < σ) ↦ ?_)
  have hσc : 0 < σ * c := mul_pos hσ hc
  rw [Function.comp_apply]; field_simp [hσc.ne', hz.ne']

private lemma tendsto_kernel_zero_nhdsGT_zero {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) (z : ℝ) :
    Tendsto (fun σ : ℝ ↦ K (σ * z)) (𝓝[>] 0) (𝓝 0) := by
  have h0 := isCrossImmunityKernel_continuousAt_zero hK
  rw [ContinuousAt, hK.eq_zero_of_nonpos le_rfl] at h0
  exact h0.comp (tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (continuousAt_id (x := (0 : ℝ))).tendsto.mul_const z))

private lemma tendsto_m_div_m_add_kernel {K : ℝ → ℝ} (hK : IsCrossImmunityKernel K 1)
    {R₀ m I_asy z : ℝ} (hm : 0 < m) :
    Tendsto (fun σ : ℝ ↦ m / (m + R₀ * I_asy * K (σ * z))) (𝓝[>] 0) (𝓝 1) := by
  convert tendsto_const_nhds.div
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_kernel_zero_nhdsGT_zero hK z)))
    (by simpa using hm.ne') using 2
  simp [hm.ne']

/-! ### Large-`m` Regime (`m ≫ √ε`): Closed-Form Solution, Statics, and Asymptotics -/

/-- Leading-order large-`m` endemic infected proportion `I_asy = m / (1 - w) * (1 - 1 / R₀)`. -/
noncomputable def largeMI (R₀ m w : ℝ) : ℝ := m / (1 - w) * (1 - 1 / R₀)

/-- Unfolding formula for `largeMI`. -/
theorem largeMI_def : largeMI = fun R₀ m w ↦ m / (1 - w) * (1 - 1 / R₀) := by rfl

/-- Pointwise evaluation formula for `largeMI`. -/
@[simp] theorem largeMI_apply (R₀ m w : ℝ) : largeMI R₀ m w = m / (1 - w) * (1 - 1 / R₀) := by rfl

/-- Leading-order large-`m` infected antigenic variance
`σ_asy² = 4 * ε * √((1 - w) / ((R₀ - 1) * (1 - m - w)))`. -/
noncomputable def largeMSigmaSq (ε R₀ m w : ℝ) : ℝ :=
  4 * ε * Real.sqrt ((1 - w) / ((R₀ - 1) * (1 - m - w)))

/-- Unfolding formula for `largeMSigmaSq`. -/
theorem largeMSigmaSq_def :
    largeMSigmaSq = fun ε R₀ m w ↦ 4 * ε * Real.sqrt ((1 - w) / ((R₀ - 1) * (1 - m - w))) := by
  rfl

/-- Pointwise evaluation formula for `largeMSigmaSq`. -/
@[simp] theorem largeMSigmaSq_apply (ε R₀ m w : ℝ) :
    largeMSigmaSq ε R₀ m w = 4 * ε * Real.sqrt ((1 - w) / ((R₀ - 1) * (1 - m - w))) := by rfl

/-- Leading-order large-`m` traveling pulse speed
`c_asy = 2 * ε * √((R₀ - 1) * (1 - m - w) / (1 - w))`. -/
noncomputable def largeMC (ε R₀ m w : ℝ) : ℝ :=
  2 * ε * Real.sqrt ((R₀ - 1) * (1 - m - w) / (1 - w))

/-- Unfolding formula for `largeMC`. -/
theorem largeMC_def :
    largeMC = fun ε R₀ m w ↦ 2 * ε * Real.sqrt ((R₀ - 1) * (1 - m - w) / (1 - w)) := by rfl

/-- Pointwise evaluation formula for `largeMC`. -/
@[simp] theorem largeMC_apply (ε R₀ m w : ℝ) :
    largeMC ε R₀ m w = 2 * ε * Real.sqrt ((R₀ - 1) * (1 - m - w) / (1 - w)) := by rfl

/-- Positivity of `largeMI` when `0 < m`, `w < 1`, and `1 < R₀`. -/
theorem largeMI_pos {R₀ m w : ℝ} (hm : 0 < m) (hw : w < 1) (hR₀ : 1 < R₀) :
    0 < largeMI R₀ m w := by
  have : 0 < 1 - w := sub_pos.mpr hw
  have : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  rw [largeMI_apply]; positivity

/-- Upper bound `largeMI R₀ m w < 1 - 1 / R₀` when `0 < m`, `m + w < 1`, and `1 < R₀`. -/
theorem largeMI_lt {R₀ m w : ℝ} (_ : 0 < m) (hmw : m + w < 1) (hR₀ : 1 < R₀) :
    largeMI R₀ m w < 1 - 1 / R₀ :=
  mul_lt_of_lt_one_left (sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀))
    ((div_lt_one (by linarith)).mpr (by linarith))

/-- Positivity of `largeMSigmaSq` when `0 < ε`, `1 < R₀`, `0 ≤ m`, and `m + w < 1`. -/
theorem largeMSigmaSq_pos {ε R₀ m w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀)
    (_ : 0 ≤ m) (hmw : m + w < 1) : 0 < largeMSigmaSq ε R₀ m w := by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < R₀ - 1 := ⟨by linarith, by linarith, by linarith⟩
  rw [largeMSigmaSq_apply]; positivity

/-- Positivity of `largeMC` when `0 < ε`, `1 < R₀`, `0 ≤ m`, and `m + w < 1`. -/
theorem largeMC_pos {ε R₀ m w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀)
    (_ : 0 ≤ m) (hmw : m + w < 1) : 0 < largeMC ε R₀ m w := by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < R₀ - 1 := ⟨by linarith, by linarith, by linarith⟩
  rw [largeMC_apply]; positivity

/-- At `largeMI R₀ m w`, the steady-state susceptible proportion `endemicS` equals `1 / R₀`. -/
theorem endemicS_largeMI_eq {R₀ m w : ℝ} (hm : 0 < m) (hR₀ : 1 < R₀) (hw : w < 1) :
    endemicS R₀ m w (largeMI R₀ m w) = 1 / R₀ := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw
  have hI : 0 < largeMI R₀ m w := largeMI_pos hm hw hR₀
  rw [endemicS_apply, div_eq_div_iff (by positivity : m + R₀ * largeMI R₀ m w ≠ 0) (by linarith),
    largeMI_apply]
  field_simp [hw'.ne', (by linarith : R₀ ≠ 0)]; ring

/-- Evaluating `asySpeed` at `largeMI R₀ m w` yields `largeMC ε R₀ m w`. -/
theorem asySpeed_largeMI_eq {ε R₀ m w : ℝ} (hR₀ : 1 < R₀) (hw : w < 1) :
    asySpeed ε R₀ (largeMI R₀ m w) = largeMC ε R₀ m w := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw
  rw [asySpeed_apply, minWaveSpeedBase_apply, largeMI_apply, largeMC_apply,
    show R₀ * (1 - m / (1 - w) * (1 - 1 / R₀)) - 1 = (R₀ - 1) * (1 - m - w) / (1 - w) by
      field_simp [hw'.ne', (by linarith : R₀ ≠ 0)]; ring]
  ring

/-- Hyperbola identity `c_asy * σ_asy² = 8 * ε²` in the large-`m` regime. -/
theorem largeMC_mul_largeMSigmaSq {ε R₀ m w : ℝ} (hR₀ : 1 < R₀) (_ : 0 ≤ m)
    (hmw : m + w < 1) : largeMC ε R₀ m w * largeMSigmaSq ε R₀ m w = 8 * ε ^ 2 := by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < R₀ - 1 := ⟨by linarith, by linarith, by linarith⟩
  set A : ℝ := (R₀ - 1) * (1 - m - w) / (1 - w)
  have hA : 0 < A := by positivity
  rw [largeMC_apply, largeMSigmaSq_apply,
    show (1 - w) / ((R₀ - 1) * (1 - m - w)) = A⁻¹ by dsimp [A]; rw [inv_div], Real.sqrt_inv]
  calc 2 * ε * Real.sqrt A * (4 * ε * (Real.sqrt A)⁻¹)
      = 8 * ε ^ 2 * (Real.sqrt A * (Real.sqrt A)⁻¹) := by ring
    _ = 8 * ε ^ 2 := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hA), mul_one]

/-- Equivalence characterizing positive solutions `(I_asy, σ_asy²)` of the leading-order
large-`m` closure system. -/
theorem solvesLargeMSystem_iff {ε R₀ m w I_asy σ_asySq : ℝ} (_ : 0 < ε) (hR₀ : 1 < R₀)
    (hm : 0 < m) (hmw : m + w < 1) (hI_pos : 0 < I_asy) :
    (endemicS R₀ m w I_asy - 1 / R₀ = 0 ∧
        σ_asySq * R₀ * ((1 - m - w) / (2 * m)) * I_asy - asySpeed ε R₀ I_asy = 0) ↔
      I_asy = largeMI R₀ m w ∧ σ_asySq = largeMSigmaSq ε R₀ m w := by
  have ⟨hw, hw', h1mw, hR₀_ne⟩ : w < 1 ∧ 0 < 1 - w ∧ 0 < 1 - m - w ∧ R₀ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  set A : ℝ := (R₀ - 1) * (1 - m - w) / (1 - w)
  have hA : 0 < A := by positivity
  have hinv : (1 - w) / ((R₀ - 1) * (1 - m - w)) = A⁻¹ := by dsimp [A]; rw [inv_div]
  have hcoeff : R₀ * ((1 - m - w) / (2 * m)) * largeMI R₀ m w = A / 2 := by
    rw [largeMI_apply]; dsimp [A]; field_simp [hw'.ne', hR₀_ne, hm.ne']
  have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsq_ne : Real.sqrt A ≠ 0 := Real.sqrt_ne_zero'.mpr hA
  constructor
  · rintro ⟨h1, h2⟩
    have hS : endemicS R₀ m w I_asy = 1 / R₀ := sub_eq_zero.mp h1
    rw [endemicS_apply, div_eq_div_iff (by positivity : m + R₀ * I_asy ≠ 0) hR₀_ne] at hS
    have hI_eq : I_asy = largeMI R₀ m w := by
      rw [largeMI_apply]; field_simp [hw'.ne', hR₀_ne]; linarith
    refine ⟨hI_eq, ?_⟩
    rw [hI_eq, asySpeed_largeMI_eq hR₀ hw, sub_eq_zero, largeMC_apply] at h2
    have h2' : σ_asySq * (A / 2) = 2 * ε * Real.sqrt A := by
      rw [← h2, ← hcoeff]; ring
    rw [largeMSigmaSq_apply, hinv, Real.sqrt_inv]
    calc σ_asySq = σ_asySq * (A / 2) * (2 / A) := by field_simp [hA.ne']
      _ = 2 * ε * Real.sqrt A * (2 / A) := by rw [h2']
      _ = 4 * ε * (Real.sqrt A)⁻¹ := by field_simp [hA.ne', hsq_ne]; rw [hsq_A]; ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨sub_eq_zero.mpr (endemicS_largeMI_eq hm hR₀ hw), ?_⟩
    rw [asySpeed_largeMI_eq hR₀ hw, sub_eq_zero]
    calc largeMSigmaSq ε R₀ m w * R₀ * ((1 - m - w) / (2 * m)) * largeMI R₀ m w
        = largeMSigmaSq ε R₀ m w * (A / 2) := by rw [← hcoeff]; ring
      _ = 2 * ε * Real.sqrt A := by
          rw [largeMSigmaSq_apply, hinv, Real.sqrt_inv]
          field_simp [hsq_ne]; rw [hsq_A]; ring
      _ = largeMC ε R₀ m w := (largeMC_apply _ _ _ _).symm

/-- Existence and uniqueness of the positive solution `(I_asy, σ_asy²)` to the leading-order
large-`m` system. -/
theorem existsUnique_largeMSystem {ε R₀ m w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀)
    (hm : 0 < m) (hmw : m + w < 1) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      endemicS R₀ m w p.1 - 1 / R₀ = 0 ∧
      p.2 * R₀ * ((1 - m - w) / (2 * m)) * p.1 - asySpeed ε R₀ p.1 = 0 := by
  have hI₀ := largeMI_pos hm (by linarith) hR₀
  refine ⟨(largeMI R₀ m w, largeMSigmaSq ε R₀ m w),
    ⟨hI₀, largeMSigmaSq_pos hε hR₀ hm.le hmw,
      (solvesLargeMSystem_iff hε hR₀ hm hmw hI₀).mpr ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨I_asy, σ_asySq⟩ ⟨hI, _, h1, h2⟩
  have h := (solvesLargeMSystem_iff hε hR₀ hm hmw hI).mp ⟨h1, h2⟩
  exact Prod.ext h.1 h.2

/-- At fixed `R₀ > 1` and `w < 1`, `m ↦ largeMI R₀ m w` is strictly increasing. -/
theorem strictMono_largeMI_m {R₀ w : ℝ} (hR₀ : 1 < R₀) (hw : w < 1) :
    StrictMono (fun m ↦ largeMI R₀ m w) := fun _ _ hm ↦
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hm (sub_pos.mpr hw))
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀))

/-- At fixed `R₀ > 1` and `m > 0`, `w ↦ largeMI R₀ m w` is strictly increasing on `(-∞, 1)`. -/
theorem strictMonoOn_largeMI_w {R₀ m : ℝ} (hm : 0 < m) (hR₀ : 1 < R₀) :
    StrictMonoOn (fun w ↦ largeMI R₀ m w) (Set.Iio 1) := fun _ _ w₂ hw₂ hw ↦
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hm (sub_pos.mpr hw₂) (by linarith))
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀))

/-- At fixed `m > 0` and `w < 1`, `R₀ ↦ largeMI R₀ m w` is strictly increasing on `(1, +∞)`. -/
theorem strictMonoOn_largeMI_r0 {m w : ℝ} (hm : 0 < m) (hw : w < 1) :
    StrictMonoOn (fun R₀ ↦ largeMI R₀ m w) (Set.Ioi 1) := fun r₁ hr₁ _ _ hr ↦
  mul_lt_mul_of_pos_left
    (sub_lt_sub_left (div_lt_div_of_pos_left zero_lt_one (by linarith [hr₁.out]) hr) 1)
    (div_pos hm (sub_pos.mpr hw))

/-- At fixed `ε > 0`, `R₀ > 1`, and `w < 1`, `m ↦ largeMC ε R₀ m w` is strictly decreasing on
`[0, 1 - w)`. -/
theorem strictAntiOn_largeMC_m {ε R₀ w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hw : w < 1) :
    StrictAntiOn (fun m ↦ largeMC ε R₀ m w) (Set.Ico 0 (1 - w)) := fun m₁ _ m₂ hm₂ hm ↦ by
  have ⟨_, _, _⟩ : 0 < 1 - m₂ - w ∧ 0 < 1 - w ∧ 0 < R₀ - 1 :=
    ⟨by linarith [hm₂.2], sub_pos.mpr hw, sub_pos.mpr hR₀⟩
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by linarith)) (by linarith)))
    (by positivity)

/-- At fixed `ε > 0`, `R₀ > 1`, and `w < 1`, `m ↦ largeMSigmaSq ε R₀ m w` is strictly increasing
on `[0, 1 - w)`. -/
theorem strictMonoOn_largeMSigmaSq_m {ε R₀ w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hw : w < 1) :
    StrictMonoOn (fun m ↦ largeMSigmaSq ε R₀ m w) (Set.Ico 0 (1 - w)) := by
  intro m₁ hm₁ m₂ hm₂ hm
  have hc := strictAntiOn_largeMC_m hε hR₀ hw hm₁ hm₂ hm
  have h1 := largeMC_mul_largeMSigmaSq (ε := ε) hR₀ hm₁.1 (by linarith [hm₁.2] : m₁ + w < 1)
  have h2 := largeMC_mul_largeMSigmaSq (ε := ε) hR₀ hm₂.1 (by linarith [hm₂.2] : m₂ + w < 1)
  have hc₂ := largeMC_pos (w := w) hε hR₀ hm₂.1 (by linarith [hm₂.2])
  have hs₁ := largeMSigmaSq_pos (w := w) hε hR₀ hm₁.1 (by linarith [hm₁.2])
  nlinarith

/-- At fixed `ε > 0`, `R₀ > 1`, and `0 < m < 1`, `w ↦ largeMC ε R₀ m w` is strictly decreasing on
`[0, 1 - m)`. -/
theorem strictAntiOn_largeMC_w {ε R₀ m : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hm : 0 < m) :
    StrictAntiOn (fun w ↦ largeMC ε R₀ m w) (Set.Ico 0 (1 - m)) := fun w₁ _ w₂ hw₂ hw ↦ by
  have ⟨h1, h2, h3, hR⟩ : 0 < 1 - w₁ ∧ 0 < 1 - w₂ ∧ 0 < 1 - m - w₂ ∧ 0 < R₀ - 1 :=
    ⟨by linarith [hw₂.2, hw], by linarith [hw₂.2], by linarith [hw₂.2], sub_pos.mpr hR₀⟩
  have hq : (1 - m - w₂) / (1 - w₂) < (1 - m - w₁) / (1 - w₁) := by
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (by rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_left hq hR)) (by positivity)

/-- At fixed `ε > 0`, `R₀ > 1`, and `0 < m < 1`, `w ↦ largeMSigmaSq ε R₀ m w` is strictly
increasing on `[0, 1 - m)`. -/
theorem strictMonoOn_largeMSigmaSq_w {ε R₀ m : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hm : 0 < m) :
    StrictMonoOn (fun w ↦ largeMSigmaSq ε R₀ m w) (Set.Ico 0 (1 - m)) := by
  intro w₁ hw₁ w₂ hw₂ hw
  have hc := strictAntiOn_largeMC_w hε hR₀ hm hw₁ hw₂ hw
  have h1 := largeMC_mul_largeMSigmaSq (ε := ε) hR₀ hm.le (by linarith [hw₁.2] : m + w₁ < 1)
  have h2 := largeMC_mul_largeMSigmaSq (ε := ε) hR₀ hm.le (by linarith [hw₂.2] : m + w₂ < 1)
  have hc₂ := largeMC_pos (w := w₂) hε hR₀ hm.le (by linarith [hw₂.2])
  have hs₁ := largeMSigmaSq_pos (w := w₁) hε hR₀ hm.le (by linarith [hw₁.2])
  nlinarith

/-- At fixed `1 < R₀`, `0 ≤ m`, and `m + w < 1`, `ε ↦ largeMC ε R₀ m w` is strictly increasing. -/
theorem strictMono_largeMC_eps {R₀ m w : ℝ} (hR₀ : 1 < R₀) (_ : 0 ≤ m) (hmw : m + w < 1) :
    StrictMono (fun ε ↦ largeMC ε R₀ m w) := fun _ _ hε ↦ by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < R₀ - 1 := ⟨by linarith, by linarith, by linarith⟩
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hε zero_lt_two)
    (Real.sqrt_pos.mpr (by positivity))

/-- At fixed `1 < R₀`, `0 ≤ m`, and `m + w < 1`, `ε ↦ largeMSigmaSq ε R₀ m w` is strictly
increasing. -/
theorem strictMono_largeMSigmaSq_eps {R₀ m w : ℝ} (hR₀ : 1 < R₀) (_ : 0 ≤ m) (hmw : m + w < 1) :
    StrictMono (fun ε ↦ largeMSigmaSq ε R₀ m w) := fun _ _ hε ↦ by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < R₀ - 1 := ⟨by linarith, by linarith, by linarith⟩
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hε (by positivity))
    (Real.sqrt_pos.mpr (by positivity))

/-- At fixed `ε > 0`, `0 ≤ m`, and `m + w < 1`, `R₀ ↦ largeMC ε R₀ m w` is strictly increasing on
`(1, +∞)`. -/
theorem strictMonoOn_largeMC_r0 {ε m w : ℝ} (hε : 0 < ε) (_ : 0 ≤ m) (hmw : m + w < 1) :
    StrictMonoOn (fun R₀ ↦ largeMC ε R₀ m w) (Set.Ioi 1) := fun r₁ hr₁ _ _ hr ↦ by
  have ⟨_, _, _⟩ : 0 < 1 - w ∧ 0 < 1 - m - w ∧ 0 < r₁ - 1 :=
    ⟨by linarith, by linarith, sub_pos.mpr hr₁⟩
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by positivity))
      (by positivity))) (by positivity)

/-- At fixed `ε > 0`, `0 ≤ m`, and `m + w < 1`, `R₀ ↦ largeMSigmaSq ε R₀ m w` is strictly
decreasing on `(1, +∞)`. -/
theorem strictAntiOn_largeMSigmaSq_r0 {ε m w : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (hmw : m + w < 1) :
    StrictAntiOn (fun R₀ ↦ largeMSigmaSq ε R₀ m w) (Set.Ioi 1) := by
  intro r₁ hr₁ r₂ hr₂ hr
  have hc := strictMonoOn_largeMC_r0 hε hm hmw hr₁ hr₂ hr
  have h1 := largeMC_mul_largeMSigmaSq (ε := ε) hr₁ hm hmw
  have h2 := largeMC_mul_largeMSigmaSq (ε := ε) hr₂ hm hmw
  have hc₁ := largeMC_pos (w := w) hε hr₁ hm hmw
  have hs₂ := largeMSigmaSq_pos (w := w) hε hr₂ hm hmw
  nlinarith

/-- The ratio `erfc x / erfcAsympSum 1 x` tends to `1` as `x → +∞`. -/
theorem tendsto_erfc_div_erfcAsympSum_one :
    Tendsto (fun x : ℝ ↦ TauCeti.Real.erfc x / TauCeti.Real.erfcAsympSum 1 x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (TauCeti.Real.isBigO_erfc_sub_erfcAsympSum 1)
  have hsum : ∀ x : ℝ, TauCeti.Real.erfcAsympSum 1 x =
      Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := fun x ↦ by
    simp [TauCeti.Real.erfcAsympSum_def]
  have h_one : Tendsto (fun x : ℝ ↦
      (TauCeti.Real.erfc x - TauCeti.Real.erfcAsympSum 1 x) /
        TauCeti.Real.erfcAsympSum 1 x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C * Real.sqrt Real.pi)).div_atTop
      (tendsto_pow_atTop (n := 2) (by norm_num)))
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with x hxC hx
    have hden_pos : 0 < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by positivity
    rw [Real.norm_eq_abs, abs_div, hsum x, abs_of_pos hden_pos]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hsum x] at hxC
    calc |TauCeti.Real.erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)| /
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x))
        ≤ C * (Real.exp (-x ^ 2) / x ^ (2 * 1 + 1)) /
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) :=
          div_le_div_of_nonneg_right hxC hden_pos.le
      _ = C * Real.sqrt Real.pi / x ^ 2 := by
          field_simp [hx.ne', (Real.exp_pos (-x ^ 2)).ne',
            (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  have h_lim : Tendsto (fun x : ℝ ↦ (TauCeti.Real.erfc x - TauCeti.Real.erfcAsympSum 1 x) /
      TauCeti.Real.erfcAsympSum 1 x + 1) atTop (𝓝 1) := by
    simpa using h_one.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine h_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
  have hne : TauCeti.Real.erfcAsympSum 1 x ≠ 0 := by rw [hsum x]; positivity
  field_simp [hne]; ring

/-- Large-`m` asymptotic ratio of `recoveredAsy` for `u ≥ 0` when `σ * m / c → +∞`. -/
theorem tendsto_recoveredAsy_div_largeM_nonneg {α : Type*} {l : Filter α}
    {K : ℝ → ℝ} (hK : ∀ z ≤ 0, K z = 0) {R₀ w : ℝ} {m c I σ u : α → ℝ}
    (hm : ∀ᶠ a in l, 0 < m a) (hc : ∀ᶠ a in l, 0 < c a) (hσ : ∀ᶠ a in l, 0 < σ a)
    (hI : ∀ᶠ a in l, I a ≠ 0) (hmw : ∀ᶠ a in l, 1 - m a - w ≠ 0) (hu : ∀ᶠ a in l, 0 ≤ u a)
    (hlim : Tendsto (fun a ↦ σ a * m a / c a) l atTop) :
    Tendsto (fun a ↦
      recoveredAsy K R₀ (m a) w (c a) (I a) (σ a) (u a) /
        (((1 - m a - w) / (m a * (1 + c a / (σ a ^ 2 * m a) * u a))) *
          infectedAsy (I a) (σ a) (u a))) l (𝓝 1) := by
  let x : α → ℝ := fun a ↦ u a / (σ a * Real.sqrt 2) + σ a * m a / (c a * Real.sqrt 2)
  have hx_ge : ∀ᶠ a in l, (σ a * m a / c a) / Real.sqrt 2 ≤ x a := by
    filter_upwards [hσ, hu] with a hσa hua
    have h0 : 0 ≤ u a / (σ a * Real.sqrt 2) := by positivity
    dsimp [x]; linarith [show σ a * m a / (c a * Real.sqrt 2) =
      (σ a * m a / c a) / Real.sqrt 2 by ring]
  have hx_top : Tendsto x l atTop :=
    tendsto_atTop_mono' l hx_ge (hlim.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine (tendsto_erfc_div_erfcAsympSum_one.comp hx_top).congr' ?_
  filter_upwards [hm, hc, hσ, hI, hmw, hu] with a hma hca hσa hIa hmwa hua
  rw [Function.comp_apply, recoveredAsy_eq_erfc_of_nonneg hK hca hσa hua,
    infectedAsy_eq hσa, show TauCeti.Real.erfcAsympSum 1 (x a) =
      Real.exp (-(x a) ^ 2) / (Real.sqrt Real.pi * x a) by simp [TauCeti.Real.erfcAsympSum_def]]
  have hexp : Real.exp (m a / c a * u a + m a ^ 2 * σ a ^ 2 / (2 * c a ^ 2)) *
      Real.exp (-(x a) ^ 2) = Real.exp (-u a ^ 2 / (2 * σ a ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp [x]
    field_simp [hca.ne', hσa.ne', (Real.sqrt_ne_zero'.mpr zero_lt_two)]; rw [hsq2]; ring
  have hpos1 : 0 < 1 + c a / (σ a ^ 2 * m a) * u a := by positivity
  have hx_eq : x a = (σ a * m a / (c a * Real.sqrt 2)) *
      (1 + c a / (σ a ^ 2 * m a) * u a) := by
    dsimp [x]; field_simp [hca.ne', hσa.ne', hma.ne', (Real.sqrt_ne_zero'.mpr zero_lt_two)]; ring
  calc TauCeti.Real.erfc (x a) / (Real.exp (-(x a) ^ 2) / (Real.sqrt Real.pi * x a))
      = ((1 - m a - w) / (2 * c a) * I a *
          Real.exp (m a / c a * u a + m a ^ 2 * σ a ^ 2 / (2 * c a ^ 2)) *
          TauCeti.Real.erfc (x a)) /
        ((1 - m a - w) / (2 * c a) * I a *
          Real.exp (m a / c a * u a + m a ^ 2 * σ a ^ 2 / (2 * c a ^ 2)) *
          (Real.exp (-(x a) ^ 2) / (Real.sqrt Real.pi * x a))) := by
        rw [mul_div_mul_left]
        exact mul_ne_zero (mul_ne_zero (div_ne_zero hmwa (by positivity)) hIa) (Real.exp_ne_zero _)
    _ = ((1 - m a - w) / (2 * c a) * I a *
          Real.exp (m a / c a * u a + m a ^ 2 * σ a ^ 2 / (2 * c a ^ 2)) *
          TauCeti.Real.erfc (x a)) /
        ((1 - m a - w) / (m a * (1 + c a / (σ a ^ 2 * m a) * u a)) *
          (I a / (σ a * Real.sqrt (2 * Real.pi)) * Real.exp (-u a ^ 2 / (2 * σ a ^ 2)))) := by
        congr 1; rw [← hexp, hx_eq, Real.sqrt_mul zero_le_two Real.pi]
        field_simp [hca.ne', hσa.ne', hma.ne', hpos1.ne',
          (Real.sqrt_ne_zero'.mpr zero_lt_two), (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
        rw [hsq2]

/-- Outer Gaussian approximation `r_asy_outer(u)` for the recovered distribution in the
large-`m` regime. -/
noncomputable def recoveredAsyOuter (K : ℝ → ℝ) (R₀ m w I_asy σ_asy u : ℝ) : ℝ :=
  (1 - m - w) / (m + R₀ * I_asy * K (-u)) * infectedAsy I_asy σ_asy u

/-- Unfolding formula for `recoveredAsyOuter`. -/
theorem recoveredAsyOuter_def :
    recoveredAsyOuter = fun K R₀ m w I_asy σ_asy u ↦
      (1 - m - w) / (m + R₀ * I_asy * K (-u)) * infectedAsy I_asy σ_asy u := by rfl

/-- Pointwise evaluation formula for `recoveredAsyOuter`. -/
@[simp]
theorem recoveredAsyOuter_apply (K : ℝ → ℝ) (R₀ m w I_asy σ_asy u : ℝ) :
    recoveredAsyOuter K R₀ m w I_asy σ_asy u =
      (1 - m - w) / (m + R₀ * I_asy * K (-u)) * infectedAsy I_asy σ_asy u := by rfl

/-- Exact inner-variable scaling formula for `recoveredAsy K R₀ m w c I σ (σ * U)` under
`v = σ * U + (c / m) * t`. -/
theorem recoveredAsy_scale_eq (K : ℝ → ℝ) {R₀ m w c I σ U : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hσ : 0 < σ) :
    recoveredAsy K R₀ m w c I σ (σ * U) =
      (1 - m - w) / m * (I / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-U ^ 2 / 2) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp
          (-(U + c / (m * σ) * t) ^ 2 / 2 + U ^ 2 / 2 - t -
            R₀ * I / m * ∫ s in (0 : ℝ)..t, K (-(σ * U + c / m * s))) := by
  rw [recoveredAsy_apply]
  have hcm : 0 < c / m := div_pos hc hm
  rw [← integral_Ioi_mul_add _ (σ * U) hcm, integral_const_mul]
  have hexp : ∀ t : ℝ,
      Real.exp (-((σ * U + c / m * t) ^ 2) / (2 * σ ^ 2) -
        m / c * (σ * U + c / m * t - σ * U) -
        R₀ * I / c * ∫ z in (σ * U)..(σ * U + c / m * t), K (-z)) =
      Real.exp (-U ^ 2 / 2) *
        Real.exp (-(U + c / (m * σ) * t) ^ 2 / 2 + U ^ 2 / 2 - t -
          R₀ * I / m * ∫ s in (0 : ℝ)..t, K (-(σ * U + c / m * s))) := fun t ↦ by
    rw [← Real.exp_add]; congr 1
    have h1 := intervalIntegral.integral_comp_mul_add (fun z ↦ K (-z)) (a := (0 : ℝ))
      (b := t) hcm.ne' (σ * U)
    simp only [mul_zero, zero_add, smul_eq_mul] at h1
    rw [add_comm (c / m * t) (σ * U)] at h1
    have hint_sub : ∫ z in (σ * U)..(σ * U + c / m * t), K (-z) =
        (c / m) * ∫ s in (0 : ℝ)..t, K (-(σ * U + c / m * s)) := by
      have hcon : ∫ s in (0 : ℝ)..t, K (-(c / m * s + σ * U)) =
          ∫ s in (0 : ℝ)..t, K (-(σ * U + c / m * s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring_nf
      rw [← hcon, h1]; field_simp [hcm.ne']
    rw [hint_sub]; field_simp [hc.ne', hm.ne', hσ.ne']; ring
  simp_rw [hexp, integral_const_mul]
  field_simp [hc.ne', hm.ne', hσ.ne',
    (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi))]

/-- Dominated convergence limit showing that `recoveredAsy` at inner scale `σ * U` converges
asymptotically to `recoveredAsyOuter` when `c / (m * σ) → 0` and `c / m → 0`. -/
theorem tendsto_recoveredAsy_scale_div_outer {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {K : ℝ → ℝ} {aK : ℝ} (hK : IsCrossImmunityKernel K aK) {R₀ w U u₀ m₀ I₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hm₀ : 0 < m₀) (hI₀ : 0 ≤ I₀) {m c I σ : α → ℝ}
    (hm_pos : ∀ᶠ a in l, 0 < m a) (hc_pos : ∀ᶠ a in l, 0 < c a) (hσ_pos : ∀ᶠ a in l, 0 < σ a)
    (hI_nonneg : ∀ᶠ a in l, 0 ≤ I a) (hI_ne : ∀ᶠ a in l, I a ≠ 0)
    (hmw : ∀ᶠ a in l, 1 - m a - w ≠ 0) (hm_lim : Tendsto m l (𝓝 m₀))
    (hI_lim : Tendsto I l (𝓝 I₀)) (hu_lim : Tendsto (fun a ↦ σ a * U) l (𝓝 u₀))
    (hK_cont : ContinuousAt K (-u₀)) (hα_lim : Tendsto (fun a ↦ c a / (m a * σ a)) l (𝓝 0))
    (hβ_lim : Tendsto (fun a ↦ c a / m a) l (𝓝 0)) :
    Tendsto (fun a ↦
      recoveredAsy K R₀ (m a) w (c a) (I a) (σ a) (σ a * U) /
        recoveredAsyOuter K R₀ (m a) w (I a) (σ a) (σ a * U)) l (𝓝 1) := by
  let F : α → ℝ → ℝ := fun a t ↦ Real.exp
    (-(U + c a / (m a * σ a) * t) ^ 2 / 2 + U ^ 2 / 2 - t -
      R₀ * I a / m a * ∫ s in (0 : ℝ)..t, K (-(σ a * U + c a / m a * s)))
  let c₀ : ℝ := 1 + R₀ * I₀ * K (-u₀) / m₀
  have hc₀_pos : 0 < c₀ := by
    have : 0 ≤ R₀ * I₀ * K (-u₀) / m₀ :=
      div_nonneg (mul_nonneg (mul_nonneg hR₀ hI₀) (hK.nonneg (-u₀))) hm₀.le
    linarith
  have hF_meas : ∀ᶠ a in l, AEStronglyMeasurable (F a) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun a ↦ by
      have hKm : Measurable fun s : ℝ ↦ K (-(σ a * U + c a / m a * s)) :=
        hK.measurable.comp
          ((continuous_const.add (continuous_const.mul continuous_id)).neg.measurable)
      have hint_K : ∀ x y : ℝ,
          IntervalIntegrable (fun s ↦ K (-(σ a * U + c a / m a * s))) volume x y := fun x y ↦
        intervalIntegrable_iff.mpr
          ((intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).mono'
            hKm.aestronglyMeasurable (ae_of_all _ fun s ↦ by
              rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_one _))
      have h_lin : Continuous fun t : ℝ ↦
          -(U + c a / (m a * σ a) * t) ^ 2 / 2 + U ^ 2 / 2 - t :=
        ((((continuous_const.add (continuous_const.mul continuous_id)).pow 2).neg.div_const 2).add
          continuous_const).sub continuous_id
      exact (Real.continuous_exp.comp (h_lin.sub (continuous_const.mul
        (intervalIntegral.continuous_primitive hint_K 0)))).aestronglyMeasurable
  have hF_bound : ∀ᶠ a in l, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖F a t‖ ≤ Real.exp (U ^ 2 / 2) * Real.exp (-t) := by
    filter_upwards [hm_pos, hI_nonneg] with a hma hIa
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (0 : ℝ) < t)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, K (-(σ a * U + c a / m a * s)) :=
      intervalIntegral.integral_nonneg ht.le fun s _ ↦ hK.nonneg _
    have h2 : -(U + c a / (m a * σ a) * t) ^ 2 / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two
    have h3 : 0 ≤ R₀ * I a / m a * ∫ s in (0 : ℝ)..t, K (-(σ a * U + c a / m a * s)) :=
      mul_nonneg (div_nonneg (mul_nonneg hR₀ hIa) hma.le) h1
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add _ _)
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (U ^ 2 / 2) * Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi |>.const_mul _
  have hF_lim : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun a ↦ F a t) l (𝓝 (Real.exp (-c₀ * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (0 : ℝ) < t)
    have hK_int_lim : Tendsto (fun a ↦ ∫ s in (0 : ℝ)..t, K (-(σ a * U + c a / m a * s))) l
        (𝓝 (t * K (-u₀))) := by
      have htend : Tendsto (fun a ↦ ∫ s in Set.Ioc (0 : ℝ) t, K (-(σ a * U + c a / m a * s))) l
          (𝓝 (∫ _ in Set.Ioc (0 : ℝ) t, K (-u₀))) :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun a ↦ (hK.measurable.comp
            ((continuous_const.add
              (continuous_const.mul continuous_id)).neg.measurable)).aestronglyMeasurable)
          (Eventually.of_forall fun a ↦ Eventually.of_forall fun s ↦ by
            simpa [Real.norm_of_nonneg (hK.nonneg _)] using hK.le_one _)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun s ↦ hK_cont.tendsto.comp
            (by simpa using (hu_lim.add (hβ_lim.mul_const s)).neg))
      simp only [← intervalIntegral.integral_of_le ht.le] at htend
      simpa [intervalIntegral.integral_const, smul_eq_mul] using htend
    have h1 := ((((tendsto_const_nhds (x := U)).add (hα_lim.mul_const t)).pow 2).neg.div_const
      2 |>.add (tendsto_const_nhds (x := U ^ 2 / 2))).sub (tendsto_const_nhds (x := t))
    have h2 := (((tendsto_const_nhds (x := R₀)).mul hI_lim).div hm_lim hm₀.ne').mul hK_int_lim
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    convert h1.sub h2 using 2; dsimp [c₀]; ring
  have hI_lim_int : Tendsto (fun a ↦ ∫ t in Set.Ioi (0 : ℝ), F a t) l (𝓝 (1 / c₀)) := by
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.exp (U ^ 2 / 2) * Real.exp (-t)) hF_meas hF_bound hdom_int hF_lim
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c₀ * t) = 1 / c₀ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc₀_pos) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
    rwa [hval] at htend
  have hden_lim : Tendsto (fun a ↦ (m a + R₀ * I a * K (-(σ a * U))) / m a) l (𝓝 c₀) := by
    have ht := (hm_lim.add (((tendsto_const_nhds (x := R₀)).mul hI_lim).mul
      (hK_cont.tendsto.comp hu_lim.neg))).div hm_lim hm₀.ne'
    have hlim_eq : (m₀ + R₀ * I₀ * K (-u₀)) / m₀ = c₀ := by
      dsimp [c₀]; field_simp [hm₀.ne']
    rw [← hlim_eq]
    exact ht
  have hprod := hden_lim.mul hI_lim_int
  rw [mul_one_div_cancel hc₀_pos.ne'] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_pos, hc_pos, hσ_pos, hI_nonneg, hI_ne, hmw] with a hma hca hσa hIa hIne hmwa
  rw [recoveredAsy_scale_eq K hma hca hσa, recoveredAsyOuter_apply, infectedAsy_eq hσa]
  have hden_pos : 0 < m a + R₀ * I a * K (-(σ a * U)) := by
    have : 0 ≤ R₀ * I a * K (-(σ a * U)) := mul_nonneg (mul_nonneg hR₀ hIa) (hK.nonneg _)
    linarith
  rw [show Real.exp (-(σ a * U) ^ 2 / (2 * σ a ^ 2)) = Real.exp (-U ^ 2 / 2) by
    congr 1; field_simp [hσa.ne']]
  change (m a + R₀ * I a * K (-(σ a * U))) / m a * (∫ t in Set.Ioi (0 : ℝ), F a t) = _
  generalize (∫ t in Set.Ioi (0 : ℝ), F a t) = J
  field_simp [hma.ne', hden_pos.ne', hmwa, hIne, hσa.ne',
    (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi)), (Real.exp_ne_zero (-U ^ 2 / 2))]

/-- Specialization of `tendsto_recoveredAsy_scale_div_outer` when `σ → 0`, requiring no
extra continuity assumption on `K` beyond `IsCrossImmunityKernel`. -/
theorem tendsto_recoveredAsy_scale_div_outer_of_tendsto_zero {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {K : ℝ → ℝ} {aK : ℝ} (hK : IsCrossImmunityKernel K aK)
    {R₀ w U m₀ I₀ : ℝ} (hR₀ : 0 ≤ R₀) (hm₀ : 0 < m₀) (hI₀ : 0 ≤ I₀) {m c I σ : α → ℝ}
    (hm_pos : ∀ᶠ a in l, 0 < m a) (hc_pos : ∀ᶠ a in l, 0 < c a) (hσ_pos : ∀ᶠ a in l, 0 < σ a)
    (hI_nonneg : ∀ᶠ a in l, 0 ≤ I a) (hI_ne : ∀ᶠ a in l, I a ≠ 0)
    (hmw : ∀ᶠ a in l, 1 - m a - w ≠ 0) (hm_lim : Tendsto m l (𝓝 m₀))
    (hI_lim : Tendsto I l (𝓝 I₀)) (hσ_lim : Tendsto σ l (𝓝 0))
    (hα_lim : Tendsto (fun a ↦ c a / (m a * σ a)) l (𝓝 0))
    (hβ_lim : Tendsto (fun a ↦ c a / m a) l (𝓝 0)) :
    Tendsto (fun a ↦
      recoveredAsy K R₀ (m a) w (c a) (I a) (σ a) (σ a * U) /
        recoveredAsyOuter K R₀ (m a) w (I a) (σ a) (σ a * U)) l (𝓝 1) :=
  tendsto_recoveredAsy_scale_div_outer hK hR₀ hm₀ hI₀ hm_pos hc_pos hσ_pos hI_nonneg hI_ne hmw
    hm_lim hI_lim (by simpa using hσ_lim.mul_const U)
    (by simpa using isCrossImmunityKernel_continuousAt_zero hK) hα_lim hβ_lim

/-- Outer integral asymptotic for `∫ u in Ioi 0, K u * recoveredAsyOuter ... (-u)` as
`σ_asy → 0⁺`. -/
theorem tendsto_integral_mul_recoveredAsyOuter {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    {R₀ m w I_asy : ℝ} (hR₀ : 0 ≤ R₀) (hm : 0 < m) (hI_nn : 0 ≤ I_asy)
    (hI_ne : I_asy ≠ 0) (hmw : 1 - m - w ≠ 0) :
    Tendsto (fun σ : ℝ ↦
      (∫ u in Set.Ioi (0 : ℝ), K u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) /
        (σ / Real.sqrt (2 * Real.pi) * ((1 - m - w) / m) * I_asy))
      (𝓝[>] 0) (𝓝 1) := by
  rw [isNormalizedKernel_iff] at hK
  obtain ⟨M, _, hM⟩ := isCrossImmunityKernel_slope_bound hK
  have h_pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  let F : ℝ → ℝ → ℝ := fun σ z ↦
    (K (σ * z) / σ) * (m / (m + R₀ * I_asy * K (σ * z))) * Real.exp (-z ^ 2 / 2)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun z ↦ M * (z * Real.exp (-z ^ 2 / 2)))
    (Eventually.of_forall fun σ ↦
      (((hK.measurable.comp (measurable_const.mul measurable_id)).div_const σ).mul
        (measurable_const.div (measurable_const.add
          (measurable_const.mul (hK.measurable.comp (measurable_const.mul measurable_id)))))).mul
        (Real.continuous_exp.comp
          ((continuous_pow 2).neg.div_const 2)).measurable |>.aestronglyMeasurable)
    (h_pos.mono fun σ hσ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have hden : 0 < m + R₀ * I_asy * K (σ * z) := by
        linarith [mul_nonneg (mul_nonneg hR₀ hI_nn) (hK.nonneg (σ * z))]
      have hnn : 0 ≤ F σ z := mul_nonneg (mul_nonneg (div_nonneg (hK.nonneg _) hσ.le)
        (div_nonneg hm.le hden.le)) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have h1 : K (σ * z) / σ ≤ M * z :=
        (div_le_iff₀ hσ).mpr ((hM (σ * z) (mul_pos hσ hz)).trans_eq (by ring))
      have h2 : m / (m + R₀ * I_asy * K (σ * z)) ≤ 1 :=
        (div_le_one hden).mpr (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hR₀ hI_nn)
          (hK.nonneg _)))
      have h3 : (K (σ * z) / σ) * (m / (m + R₀ * I_asy * K (σ * z))) ≤ M * z := by
        nlinarith [div_nonneg (hK.nonneg (σ * z)) hσ.le]
      exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq (mul_assoc M z _))
    (integrableOn_id_mul_exp_half_sq.1.const_mul M)
    ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have hK_slope : Tendsto (fun σ ↦ K (σ * z) / σ) (𝓝[>] 0) (𝓝 z) := by
        simpa using tendsto_kernel_div_nhdsGT_zero hK one_pos hz
      simpa [one_mul] using
        (hK_slope.mul (tendsto_m_div_m_add_kernel hK hm (R₀ := R₀) (I_asy := I_asy)
          (z := z))).mul_const (Real.exp (-z ^ 2 / 2)))
  rw [integrableOn_id_mul_exp_half_sq.2] at htend
  refine htend.congr' (h_pos.mono fun σ hσ ↦ ?_)
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ K u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) 0 hσ
  rw [mul_zero, smul_eq_mul] at hsub
  have hpre_ne : σ / Real.sqrt (2 * Real.pi) * ((1 - m - w) / m) * I_asy ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hσ.ne'
      (Real.sqrt_ne_zero'.mpr (by positivity))) (div_ne_zero hmw hm.ne')) hI_ne
  calc ∫ z in Set.Ioi (0 : ℝ), F σ z
      = ∫ z in Set.Ioi (0 : ℝ), (σ / Real.sqrt (2 * Real.pi) * ((1 - m - w) / m) * I_asy)⁻¹ *
          (σ * (K (σ * z) * recoveredAsyOuter K R₀ m w I_asy σ (-(σ * z)))) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
          dsimp [F]; rw [recoveredAsyOuter_apply, neg_neg, infectedAsy_eq hσ, neg_sq]
          field_simp [hσ.ne', hm.ne', hmw, hI_ne,
            (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi))]
    _ = (∫ u in Set.Ioi (0 : ℝ), K u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) /
          (σ / Real.sqrt (2 * Real.pi) * ((1 - m - w) / m) * I_asy) := by
        rw [integral_const_mul, integral_const_mul, hsub, div_eq_inv_mul]
        field_simp [hσ.ne', hpre_ne]

/-- Asymptotic equivalence `∫ u in Ioi 0, K u * recoveredAsyOuter ... (-u) ~[𝓝[>] 0] ...`. -/
theorem isEquivalent_integral_mul_recoveredAsyOuter {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    {R₀ m w I_asy : ℝ} (hR₀ : 0 ≤ R₀) (hm : 0 < m) (hI_nn : 0 ≤ I_asy)
    (hI_ne : I_asy ≠ 0) (hmw : 1 - m - w ≠ 0) :
    (fun σ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), K u * recoveredAsyOuter K R₀ m w I_asy σ (-u))
      ~[𝓝[>] 0] (fun σ : ℝ ↦ σ / Real.sqrt (2 * Real.pi) * ((1 - m - w) / m) * I_asy) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_integral_mul_recoveredAsyOuter hK hR₀ hm hI_nn hI_ne hmw)

/-- Outer integral asymptotic for `∫ u in Ioi 0, K' u * recoveredAsyOuter ... (-u)` as
`σ_asy → 0⁺`. -/
theorem tendsto_integral_deriv_mul_recoveredAsyOuter {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK'_lim : Tendsto K' (𝓝[>] 0) (𝓝 1))
    (hK'_meas : AEStronglyMeasurable K' (volume.restrict (Set.Ioi 0)))
    {C : ℝ} (hK'_bd : ∀ u > 0, |K' u| ≤ C) {R₀ m w I_asy : ℝ} (hR₀ : 0 ≤ R₀) (hm : 0 < m)
    (hI_nn : 0 ≤ I_asy) (hI_ne : I_asy ≠ 0) (hmw : 1 - m - w ≠ 0) :
    Tendsto (fun σ : ℝ ↦
      (∫ u in Set.Ioi (0 : ℝ), K' u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) /
        ((1 - m - w) / (2 * m) * I_asy)) (𝓝[>] 0) (𝓝 1) := by
  rw [isNormalizedKernel_iff] at hK
  have h_pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  let F : ℝ → ℝ → ℝ := fun σ z ↦
    (2 / Real.sqrt (2 * Real.pi)) * K' (σ * z) * (m / (m + R₀ * I_asy * K (σ * z))) *
      Real.exp (-z ^ 2 / 2)
  have hdom_int : IntegrableOn
      (fun z : ℝ ↦ (2 / Real.sqrt (2 * Real.pi)) * C * Real.exp (-z ^ 2 / 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
      ((2 / Real.sqrt (2 * Real.pi)) * C)).integrableOn.congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun z ↦ (2 / Real.sqrt (2 * Real.pi)) * C * Real.exp (-z ^ 2 / 2))
    (h_pos.mono fun σ hσ ↦ by
      have hg : AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator K') volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hK'_meas
      have hK'σ : AEStronglyMeasurable (fun z : ℝ ↦ K' (σ * z))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        ((hg.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_smul (μ := volume) hσ.ne')).restrict).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
            Set.indicator_of_mem (mul_pos hσ (Set.mem_Ioi.mp hz)) K')
      have hfrac_m : AEStronglyMeasurable (fun z : ℝ ↦ m / (m + R₀ * I_asy * K (σ * z)))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (measurable_const.div (measurable_const.add (measurable_const.mul
          (hK.measurable.comp (measurable_const.mul measurable_id))))).aestronglyMeasurable
      have hexp_m : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).aestronglyMeasurable
      exact ((hK'σ.const_mul (2 / Real.sqrt (2 * Real.pi))).mul hfrac_m).mul hexp_m)
    (h_pos.mono fun σ hσ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have hK_nn : 0 ≤ R₀ * I_asy * K (σ * z) := mul_nonneg (mul_nonneg hR₀ hI_nn) (hK.nonneg _)
      have hden : 0 < m + R₀ * I_asy * K (σ * z) := by linarith
      have hfrac : |m / (m + R₀ * I_asy * K (σ * z))| ≤ 1 := by
        rw [abs_of_pos (div_pos hm hden)]; exact (div_le_one hden).mpr (by linarith)
      rw [Real.norm_eq_abs]
      change |2 / Real.sqrt (2 * Real.pi) * K' (σ * z) *
          (m / (m + R₀ * I_asy * K (σ * z))) * Real.exp (-z ^ 2 / 2)| ≤
        2 / Real.sqrt (2 * Real.pi) * C * Real.exp (-z ^ 2 / 2)
      have hsqrt_pos : 0 < 2 / Real.sqrt (2 * Real.pi) :=
        div_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
      have hC : 0 ≤ C := (abs_nonneg _).trans (hK'_bd 1 zero_lt_one)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos (Real.exp_pos _)]
      have h1 : 2 / Real.sqrt (2 * Real.pi) * |K' (σ * z)| *
          |m / (m + R₀ * I_asy * K (σ * z))| ≤ 2 / Real.sqrt (2 * Real.pi) * C :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (hK'_bd _ (mul_pos hσ hz)) hsqrt_pos.le)
          hfrac (abs_nonneg _) (mul_nonneg hsqrt_pos.le hC)).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    hdom_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have ht := (((hK'_lim.comp (tendsto_mul_const_nhdsGT_zero hz)).const_mul
        (2 / Real.sqrt (2 * Real.pi))).mul
        (tendsto_m_div_m_add_kernel hK hm (R₀ := R₀) (I_asy := I_asy) (z := z))).mul_const
        (Real.exp (-z ^ 2 / 2))
      simpa [F, mul_one] using ht)
  have hval :
      ∫ z in Set.Ioi (0 : ℝ), (2 / (Real.sqrt 2 * Real.sqrt Real.pi)) * Real.exp (-z ^ 2 / 2) =
        1 := by
    rw [← Real.sqrt_mul zero_le_two Real.pi, integral_const_mul, half_gaussian_integral]
    field_simp [(Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi))]
  rw [hval] at htend
  refine htend.congr' (h_pos.mono fun σ hσ ↦ ?_)
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ K' u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) 0 hσ
  rw [mul_zero, smul_eq_mul] at hsub
  have hpre_ne : (1 - m - w) / (2 * m) * I_asy ≠ 0 :=
    mul_ne_zero (div_ne_zero hmw (by positivity)) hI_ne
  calc ∫ z in Set.Ioi (0 : ℝ), F σ z
      = ∫ z in Set.Ioi (0 : ℝ), ((1 - m - w) / (2 * m) * I_asy)⁻¹ *
          (σ * (K' (σ * z) * recoveredAsyOuter K R₀ m w I_asy σ (-(σ * z)))) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
          dsimp [F]; rw [recoveredAsyOuter_apply, neg_neg, infectedAsy_eq hσ, neg_sq]
          field_simp [hσ.ne', hm.ne', hmw, hI_ne,
            (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi))]
    _ = (∫ u in Set.Ioi (0 : ℝ), K' u * recoveredAsyOuter K R₀ m w I_asy σ (-u)) /
          ((1 - m - w) / (2 * m) * I_asy) := by
        rw [integral_const_mul, integral_const_mul, hsub, div_eq_inv_mul]
        field_simp [hσ.ne', hpre_ne]

/-- Asymptotic equivalence `∫ u in Ioi 0, K' u * recoveredAsyOuter ... (-u) ~[𝓝[>] 0] ...`. -/
theorem isEquivalent_integral_deriv_mul_recoveredAsyOuter {K K' : ℝ → ℝ}
    (hK : IsNormalizedKernel K) (hK'_lim : Tendsto K' (𝓝[>] 0) (𝓝 1))
    (hK'_meas : AEStronglyMeasurable K' (volume.restrict (Set.Ioi 0)))
    {C : ℝ} (hK'_bd : ∀ u > 0, |K' u| ≤ C) {R₀ m w I_asy : ℝ} (hR₀ : 0 ≤ R₀) (hm : 0 < m)
    (hI_nn : 0 ≤ I_asy) (hI_ne : I_asy ≠ 0) (hmw : 1 - m - w ≠ 0) :
    (fun σ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), K' u * recoveredAsyOuter K R₀ m w I_asy σ (-u))
      ~[𝓝[>] 0] (fun _ : ℝ ↦ (1 - m - w) / (2 * m) * I_asy) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_integral_deriv_mul_recoveredAsyOuter hK hK'_lim hK'_meas hK'_bd hR₀ hm hI_nn
      hI_ne hmw)

end

end Papers.arxiv_2609_30515
