module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.HydrodynamicIdentities
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalClassification
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.KineticWaveProperties
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Linearized FPUT Collision Operator, Kernel Splitting, and Involution Decomposition

Formalizes the pointwise setup of Section 8.3 (`\label{sectionfirstproperties}`, lines 2694–2753,
`\eqref{chardonneret}`) of Pierre Germain, Joonhyun La, and Angeliki Menegaki,
*A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean
axioms (see `LinearizedSpectralGap` for the $L^2(\mathbb{T})$ spectral gap, kernel
characterization, compactness, coercivity, and weighted $L^\infty$ bounds):

* Uniform positivity bounds and $L^2(\mathbb{T})$ linear independence for Rayleigh–Jeans
  profiles (`rayleighJeansL2_linearIndependent`).
* Pointwise linearized collision operator `fputLinearizedOp`, equivalence with the polarized
  trilinear form (`fputLinearizedIntegrand_eq_sum_trilinear`), and decomposition
  $L = -A - K_1 + 2K_2$ (`fputCollisionFreq`, `fputK2Kernel`, `fputLinearizedMultOp`,
  `fputLinearizedK1`, `fputLinearizedK2`, `fputLinearizedK`) via the fixed-$\xi_0$ involution
  `fputK2_swap_symm` (`fputLinearizedOp_eq_neg_mult_add_K_of_integrable`,
  `fputLinearizedOp_eq_neg_mult_add_K_of_bdd`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosLinOp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoLinOp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Rayleigh–Jeans Positive Bounds and $L^2(\mathbb{T})$ Kernel Basis -/

section RayleighJeansBounds

/-- Every Rayleigh–Jeans profile with strictly positive denominator is strictly positive. -/
theorem rayleighJeans_fput_pos {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ : AddCircle (2 * Real.pi)) : 0 < rayleighJeans fputDispersion β γ ξ := by
  rw [rayleighJeans_def]; exact inv_pos.mpr (hpos ξ)

/-- Continuity of strictly positive Rayleigh–Jeans equilibria on `AddCircle (2 * Real.pi)`. -/
theorem rayleighJeans_fput_continuous {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Continuous (rayleighJeans fputDispersion β γ) := by
  rw [show rayleighJeans fputDispersion β γ = fun ξ ↦ (β * fputDispersion ξ + γ)⁻¹ from
    funext (rayleighJeans_def fputDispersion β γ)]
  exact ((continuous_const.mul continuous_fputDispersion).add continuous_const).inv₀ fun ξ ↦
    (hpos ξ).ne'

/-- Even symmetry `rayleighJeans fputDispersion β γ (-ξ) = rayleighJeans fputDispersion β γ ξ`.
-/
@[simp, grind =] theorem rayleighJeans_fput_neg (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    rayleighJeans fputDispersion β γ (-ξ) = rayleighJeans fputDispersion β γ ξ := by
  simp [rayleighJeans_def]

/-- Uniform two-sided positive bounds $0 < c \le \mathfrak{f}_{\beta,\gamma}(\xi) \le C$. -/
theorem exists_bounds_rayleighJeans_fput {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ξ,
      c ≤ rayleighJeans fputDispersion β γ ξ ∧ rayleighJeans fputDispersion β γ ξ ≤ C := by
  have hγ : 0 < γ := by simpa using hpos 0
  have hβγ : 0 < β + γ := by simpa [fputDispersion_pi] using hpos (Real.pi : T)
  set m := min γ (β + γ); set M := max γ (β + γ)
  have hm : 0 < m := lt_min hγ hβγ
  refine ⟨M⁻¹, m⁻¹, inv_pos.mpr (hm.trans_le min_le_max), inv_anti₀ hm min_le_max, fun ξ ↦ ?_⟩
  have h01 := fputDispersion_nonneg ξ; have h1 := fputDispersion_le_one ξ
  rw [rayleighJeans_def]
  rcases le_or_gt 0 β with hβ | hβ
  · exact ⟨inv_anti₀ (hpos ξ) ((by nlinarith : _ ≤ β + γ).trans (le_max_right _ _)),
      inv_anti₀ hm ((min_le_left _ _).trans (by nlinarith))⟩
  · exact ⟨inv_anti₀ (hpos ξ) ((by nlinarith : _ ≤ γ).trans (le_max_left _ _)),
      inv_anti₀ hm ((min_le_right _ _).trans (by nlinarith))⟩

/-- Every strictly positive Rayleigh–Jeans profile belongs to $L^p(\mathbb{T})$. -/
theorem memLp_rayleighJeans_fput {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (p : ℝ≥0∞) : MemLp (rayleighJeans fputDispersion β γ) p brillouinMeasure := by
  obtain ⟨c, C, hc, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  exact MemLp.of_bound (rayleighJeans_fput_continuous hpos).aestronglyMeasurable C
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hc.trans_le (hb ξ).1)]; exact (hb ξ).2)

/-- Product $\omega \mathfrak{f}_{\beta,\gamma}$ belongs to $L^p(\mathbb{T})$. -/
theorem memLp_dispMulRayleighJeans_fput {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (p : ℝ≥0∞) :
    MemLp (fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) p brillouinMeasure := by
  obtain ⟨c, C, hc, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  exact MemLp.of_bound
    (continuous_fputDispersion.mul (rayleighJeans_fput_continuous hpos)).aestronglyMeasurable C
    (Eventually.of_forall fun ξ ↦ by
      have hfnn := (hc.trans_le (hb ξ).1).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fputDispersion_nonneg ξ) hfnn)]
      exact (mul_le_mul (fputDispersion_le_one ξ) (hb ξ).2 hfnn zero_le_one).trans_eq (one_mul C))

/-- Linear independence of $\{\mathfrak{f}_{\beta,\gamma}, \omega\mathfrak{f}_{\beta,\gamma}\}$
in $L^2(\mathbb{T})$. -/
theorem rayleighJeansL2_linearIndependent {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    LinearIndependent ℝ ![rayleighJeansL2 β γ hpos, dispMulRayleighJeansL2 β γ hpos] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
  have hae : (fun ξ ↦ (c 0 + c 1 * fputDispersion ξ) * rayleighJeans fputDispersion β γ ξ)
      =ᵐ[brillouinMeasure] (0 : T → ℝ) := by
    filter_upwards [Lp.coeFn_add (c 0 • rayleighJeansL2 β γ hpos)
        (c 1 • dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_smul (c 0) (rayleighJeansL2 β γ hpos),
      Lp.coeFn_smul (c 1) (dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_zero ℝ 2 brillouinMeasure, rayleighJeansL2_coeFn β γ hpos,
      dispMulRayleighJeansL2_coeFn β γ hpos, Lp.ext_iff.mp hc] with ξ hadd hs1 hs2 hz hf1 hf2 h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd hs1 hs2 hz h0 ⊢
    rw [h0, hz, hs1, hs2, hf1, hf2] at hadd; linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (c 0 + c 1 * fputDispersion (x : T)) *
      rayleighJeans fputDispersion β γ (x : T)) (Ioo 0 (2 * Real.pi)) :=
    ((continuous_const.add (continuous_const.mul continuous_fputDispersion)).mul
      (rayleighJeans_fput_continuous hpos)).comp (AddCircle.continuous_mk' (2 * Real.pi))
      |>.continuousOn
  have heq0 := Measure.eqOn_open_of_ae_eq
    (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hae) isOpen_Ioo hcont
    continuousOn_const
  have h_pi := heq0
    (show Real.pi ∈ Ioo 0 (2 * Real.pi) from ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  have h_pi3 := heq0 (show Real.pi / 3 ∈ Ioo 0 (2 * Real.pi) from
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  simp only [Function.comp_apply, Pi.zero_apply, fputDispersion_pi] at h_pi
  simp only [Function.comp_apply, Pi.zero_apply, fputDispersion_coe,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h_pi3
  rw [mul_eq_zero, or_iff_left (rayleighJeans_fput_pos hpos (Real.pi : T)).ne'] at h_pi
  rw [mul_eq_zero, or_iff_left (rayleighJeans_fput_pos hpos ((Real.pi / 3 : ℝ) : T)).ne'] at h_pi3
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro i; fin_cases i <;> [exact hc0; exact hc1]

end RayleighJeansBounds

/-! ### 2. Pointwise Linearized Operator, Kernels, and Involution Decomposition -/

section PointwiseOperator

private def fputWeight (ξ₀ ξ₂ : T) : ℝ :=
  fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
    fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)

private lemma fputWeight_nonneg (ξ₀ ξ₂ : T) : 0 ≤ fputWeight ξ₀ ξ₂ := (fputWeight_le ξ₀ ξ₂).1
private lemma fputWeight_le_one (ξ₀ ξ₂ : T) : fputWeight ξ₀ ξ₂ ≤ 1 := (fputWeight_le ξ₀ ξ₂).2
private lemma fputWeight_comm (ξ₀ ξ₂ : T) : fputWeight ξ₀ ξ₂ = fputWeight ξ₂ ξ₀ := by
  dsimp only [fputWeight]
  rw [fputFourthFreq_eq_swap ξ₀ ξ₂, fputFourthFreq_eq_swap ξ₂ ξ₀, fputDenominatorPlus_comm ξ₀ ξ₂]
  ring

private lemma measurable_fputResonantMap_uncurry :
    Measurable (Function.uncurry fputResonantMap) := by
  have htan : Measurable Real.tan :=
    (show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos) ▸
      Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hreal : Measurable (Function.uncurry fputResonantReal) := by
    rw [show Function.uncurry fputResonantReal = fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2 + 2 * Real.arcsin
        (Real.tan (|q.2 - q.1| / 4) * Real.cos ((q.1 + q.2) / 4)) from
      funext fun ⟨_, _⟩ ↦ fputResonantReal_def _ _]
    exact ((measurable_snd.sub measurable_fst).div_const 2).add (measurable_const.mul
      (Real.continuous_arcsin.measurable.comp ((htan.comp ((continuous_abs.measurable.comp
        (measurable_snd.sub measurable_fst)).div_const 4)).mul
        (Real.continuous_cos.measurable.comp ((measurable_fst.add measurable_snd).div_const 4)))))
  rw [show Function.uncurry fputResonantMap = (fun r : ℝ ↦ (r : T)) ∘
      Function.uncurry fputResonantReal ∘ fun p : T × T ↦ (toIcoTwoPi p.1, toIcoTwoPi p.2) from
    funext fun ⟨_, _⟩ ↦ fputResonantMap_def _ _]
  exact QuotientAddGroup.continuous_mk.measurable.comp
    (hreal.comp ((measurable_toIcoTwoPi.comp measurable_fst).prodMk
      (measurable_toIcoTwoPi.comp measurable_snd)))

private lemma measurable_fputFourthFreq_uncurry : Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_uncurry.comp measurable_swap

private lemma qmp_fputFourthFreq :
    QuasiMeasurePreserving (Function.uncurry fputFourthFreq)
      (brillouinMeasure.prod brillouinMeasure) brillouinMeasure :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    quasiMeasurePreserving_fputResonantMap.comp
      Measure.measurePreserving_swap.quasiMeasurePreserving

private lemma measurable_fputDenominatorPlus_uncurry :
    Measurable (Function.uncurry fputDenominatorPlus) := by
  have hm0 : Measurable (fun p : T × T ↦ toIcoTwoPi p.1 / 2) :=
    (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
  have hm2 : Measurable (fun p : T × T ↦ toIcoTwoPi p.2 / 2) :=
    (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
  rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
      (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
        4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
    funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
  fun_prop

private lemma measurable_fputWeight_uncurry : Measurable (Function.uncurry fputWeight) := by
  have h1 := measurable_fputResonantMap_uncurry; have h3 := measurable_fputFourthFreq_uncurry
  have h0 : Measurable (fun p : T × T ↦ fputDispersion p.1) :=
    measurable_fputDispersion.comp measurable_fst
  have h2 : Measurable (fun p : T × T ↦ fputDispersion p.2) :=
    measurable_fputDispersion.comp measurable_snd
  have hd1 := measurable_fputDispersion.comp h1; have hd3 := measurable_fputDispersion.comp h3
  have hF := Real.continuous_sqrt.measurable.comp measurable_fputDenominatorPlus_uncurry
  change Measurable fun p : T × T ↦ fputWeight p.1 p.2; dsimp only [fputWeight]; fun_prop

private lemma fputResonantMap_neg {ξ₀ ξ₂ : T} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputResonantMap (-ξ₀) (-ξ₂) = -fputResonantMap ξ₀ ξ₂ := by
  rw [fputResonantMap_def, fputResonantMap_def, toIcoTwoPi_neg_of_ne_zero h₀,
    toIcoTwoPi_neg_of_ne_zero h₂, fputResonantReal_def, fputResonantReal_def,
    ← QuotientAddGroup.mk_neg]
  congr 1; set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  rw [show (2 * Real.pi - x₂) - (2 * Real.pi - x₀) = -(x₂ - x₀) by ring, abs_neg,
    show (2 * Real.pi - x₀ + (2 * Real.pi - x₂)) / 4 = Real.pi - (x₀ + x₂) / 4 by ring,
    Real.cos_pi_sub, mul_neg, Real.arcsin_neg]; ring

private lemma fputFourthFreq_neg {ξ₀ ξ₂ : T} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputFourthFreq (-ξ₀) (-ξ₂) = -fputFourthFreq ξ₀ ξ₂ := by
  rw [fputFourthFreq_def, fputFourthFreq_def, fputResonantMap_neg h₀ h₂]; abel

private lemma fputDenominatorPlus_neg {ξ₀ ξ₂ : T} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputDenominatorPlus (-ξ₀) (-ξ₂) = fputDenominatorPlus ξ₀ ξ₂ := by
  rw [fputDenominatorPlus_def, fputDenominatorPlus_def, toIcoTwoPi_neg_of_ne_zero h₀,
    toIcoTwoPi_neg_of_ne_zero h₂]
  set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  rw [show (2 * Real.pi - x₀) / 2 = Real.pi - x₀ / 2 by ring,
    show (2 * Real.pi - x₂) / 2 = Real.pi - x₂ / 2 by ring,
    Real.cos_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub]; ring

private lemma fputWeight_neg (ξ₀ ξ₂ : T) : fputWeight (-ξ₀) (-ξ₂) = fputWeight ξ₀ ξ₂ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputWeight]
  · by_cases h₂ : ξ₂ = 0
    · subst h₂; simp [fputWeight]
    · dsimp only [fputWeight]
      rw [fputResonantMap_neg h₀ h₂, fputFourthFreq_neg h₀ h₂, fputDenominatorPlus_neg h₀ h₂,
        fputDispersion_neg, fputDispersion_neg, fputDispersion_neg, fputDispersion_neg]

private lemma br_integral_neg_eq (F : T → ℝ) :
    ∫ ξ, F (-ξ) ∂brillouinMeasure = ∫ ξ, F ξ ∂brillouinMeasure := by
  rw [integral_brillouinMeasure_eq_intervalIntegral (fun ξ ↦ F (-ξ)) 0,
    integral_brillouinMeasure_eq_intervalIntegral F 0, zero_add]
  have heq : (fun x : ℝ ↦ F (-(x : T))) = fun x : ℝ ↦ F (((2 * Real.pi - x : ℝ) : T)) := by
    ext x; congr 1; rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
  rw [heq, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ F (x : T)) (2 * Real.pi)]; simp

private lemma brillouinMeasure_singleton (ξ₀ : T) : brillouinMeasure ({ξ₀} : Set T) = 0 := by
  have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioo 0 (2 * Real.pi))), (x : T) ≠ ξ₀ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.2 (by simp : volume ({toIcoTwoPi ξ₀} : Set ℝ) = 0)]
      with x hx hm heq
    exact hx (by rw [mem_singleton_iff, ← toIcoTwoPi_coe_of_mem ⟨hm.1.le, hm.2⟩, heq])
  rw [← lintegral_indicator_one (measurableSet_singleton ξ₀),
    lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  exact (lintegral_congr_ae (hae.mono fun _ h ↦ by simp [h])).trans lintegral_zero

private lemma mp_two_pi_sub {a b : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ 2 * Real.pi - x)
      ((volume : Measure ℝ).restrict (Ioo a b))
      ((volume : Measure ℝ).restrict (Ioo (2 * Real.pi - b) (2 * Real.pi - a))) := by
  have hm : Measurable (fun x : ℝ ↦ 2 * Real.pi - x) := measurable_const.sub measurable_id
  have hpre : (fun x : ℝ ↦ 2 * Real.pi - x) ⁻¹' Ioo (2 * Real.pi - b) (2 * Real.pi - a) =
      Ioo a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun x : ℝ ↦ 2 * Real.pi - x) volume volume := ⟨hm, by
    ext s hs; rw [Measure.map_apply hm hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hm hs)]
    let f : ℝ → ℝ := fun x ↦ 2 * Real.pi - x
    have himg : f '' Set.univ = Set.univ := by
      rw [Set.image_univ]; exact Set.range_eq_univ.mpr fun y ↦ ⟨2 * Real.pi - y, by dsimp [f]; ring⟩
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (f := f) (f' := fun _ ↦ (-1 : ℝ)) MeasurableSet.univ
      (fun x _ ↦ (((hasDerivAt_const x (2 * Real.pi)).sub
        (hasDerivAt_id x)).congr_deriv (by ring : (0 : ℝ) - 1 = -1)).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ by dsimp [f] at hxy; linarith) (s.indicator (1 : ℝ → ℝ≥0∞))
    rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
    refine (lintegral_congr fun x ↦ ?_).trans hcov.symm
    classical
    change ((2 * Real.pi - ·) ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) x =
      ENNReal.ofReal |(-1 : ℝ)| * s.indicator 1 (f x)
    simp only [f, abs_neg, abs_one, ENNReal.ofReal_one, one_mul,
      Set.indicator_apply, Set.mem_preimage]
    by_cases hx : 2 * Real.pi - x ∈ s <;> simp [hx]⟩
  exact hpre ▸ hmp.restrict_preimage measurableSet_Ioo

private lemma measurePreserving_toIcoTwoPi :
    MeasurePreserving toIcoTwoPi brillouinMeasure (volume.restrict (Ioo 0 (2 * Real.pi))) where
  measurable := measurable_toIcoTwoPi
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_toIcoTwoPi hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (measurable_toIcoTwoPi hs),
      lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
    classical
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage,
        toIcoTwoPi_coe_of_mem ⟨hx.1.le, hx.2⟩]
      simp only [Pi.one_apply]

private lemma integrable_of_integrableOn_coe_Ioo {H : T → ℝ}
    (hIoo : IntegrableOn (fun x : ℝ ↦ H (x : T)) (Ioo 0 (2 * Real.pi)) volume) :
    Integrable H brillouinMeasure :=
  (measurePreserving_toIcoTwoPi.integrable_comp_of_integrable hIoo).congr
    (Eventually.of_forall fun ξ ↦ by simp only [Function.comp_apply, coe_toIcoTwoPi])

/-- Pointwise integrand of the linearized FPUT collision operator at $(\xi_0, \xi_2)$. -/
def fputLinearizedIntegrand (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  let f := rayleighJeans fputDispersion β γ
  (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
    (f ξ₁ * f ξ₂ * f ξ₃ * (-g ξ₀ / f ξ₀ - g ξ₁ / f ξ₁ + g ξ₂ / f ξ₂ + g ξ₃ / f ξ₃))

theorem fputLinearizedIntegrand_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputLinearizedIntegrand β γ g ξ₀ ξ₂ =
      let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
      let f := rayleighJeans fputDispersion β γ
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (f ξ₁ * f ξ₂ * f ξ₃ * (-g ξ₀ / f ξ₀ - g ξ₁ / f ξ₁ + g ξ₂ / f ξ₂ + g ξ₃ / f ξ₃)) := by
  rfl

@[simp, grind =] theorem fputLinearizedIntegrand_zero (β γ : ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputLinearizedIntegrand β γ 0 ξ₀ ξ₂ = 0 := by simp [fputLinearizedIntegrand]

/-- Linearized FPUT collision operator $(L g)(\xi_0)$ around $\mathfrak{f}_{\beta,\gamma}$. -/
def fputLinearizedOp (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ ξ₂, fputLinearizedIntegrand β γ g ξ₀ ξ₂ ∂brillouinMeasure

theorem fputLinearizedOp_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedOp β γ g ξ₀ =
      ∫ ξ₂, fputLinearizedIntegrand β γ g ξ₀ ξ₂ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem fputLinearizedOp_zero (β γ : ℝ) : fputLinearizedOp β γ 0 = 0 := by
  ext ξ₀; simp [fputLinearizedOp]

/-- Almost-everywhere congruence of `fputLinearizedOp` in the perturbation `g`. -/
theorem fputLinearizedOp_congr_ae (β γ : ℝ) {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (hg : g₁ =ᵐ[brillouinMeasure] g₂) :
    fputLinearizedOp β γ g₁ =ᵐ[brillouinMeasure] fputLinearizedOp β γ g₂ := by
  have hae_prod : ∀ᵐ p : T × T ∂(brillouinMeasure.prod brillouinMeasure),
      fputLinearizedIntegrand β γ g₁ p.1 p.2 = fputLinearizedIntegrand β γ g₂ p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hg,
      quasiMeasurePreserving_fputResonantMap.ae hg, qmp_fputFourthFreq.ae hg]
      with p h0 h2 h1 h3
    dsimp only [Function.uncurry] at h1 h3
    dsimp only [fputLinearizedIntegrand]; rw [h0, h2, h1, h3]
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with ξ₀ hslice
  exact integral_congr_ae hslice

/-- Exact algebraic equivalence between `fputLinearizedIntegrand` and the trilinear collision
polarization $\mathfrak{f}_0^{-1} \mathcal{C}_{\mathrm{tril}}$. -/
theorem fputLinearizedIntegrand_eq_sum_trilinear {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputLinearizedIntegrand β γ g ξ₀ ξ₂ =
      (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
        (fputCollisionTrilinearIntegrand (rayleighJeans fputDispersion β γ * g)
            (rayleighJeans fputDispersion β γ) (rayleighJeans fputDispersion β γ) ξ₀ ξ₂ +
          fputCollisionTrilinearIntegrand (rayleighJeans fputDispersion β γ)
            (rayleighJeans fputDispersion β γ * g) (rayleighJeans fputDispersion β γ) ξ₀ ξ₂ +
          fputCollisionTrilinearIntegrand (rayleighJeans fputDispersion β γ)
            (rayleighJeans fputDispersion β γ) (rayleighJeans fputDispersion β γ * g) ξ₀ ξ₂) := by
  set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  set f₀ := rayleighJeans fputDispersion β γ ξ₀; set f₁ := rayleighJeans fputDispersion β γ ξ₁
  set f₂ := rayleighJeans fputDispersion β γ ξ₂; set f₃ := rayleighJeans fputDispersion β γ ξ₃
  have h0 : f₀ ≠ 0 := (rayleighJeans_fput_pos hpos ξ₀).ne'
  have h1 : f₁ ≠ 0 := (rayleighJeans_fput_pos hpos ξ₁).ne'
  have h2 : f₂ ≠ 0 := (rayleighJeans_fput_pos hpos ξ₂).ne'
  have h3 : f₃ ≠ 0 := (rayleighJeans_fput_pos hpos ξ₃).ne'
  have hbal : f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹ = 0 := by
    simp only [f₀, f₁, f₂, f₃, rayleighJeans_def, inv_inv]
    linear_combination β * fputResonantMap_energy_conservation ξ₀ ξ₂
  have hbal' : f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₃ - f₀ * f₁ * f₂ = 0 := by
    have hmul : f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₃ - f₀ * f₁ * f₂ =
        f₀ * f₁ * f₂ * f₃ * (f₀⁻¹ + f₁⁻¹ - f₂⁻¹ - f₃⁻¹) := by
      simp only [mul_add, mul_sub]
      rw [show f₀ * f₁ * f₂ * f₃ * f₀⁻¹ = f₁ * f₂ * f₃ by field_simp [h0],
        show f₀ * f₁ * f₂ * f₃ * f₁⁻¹ = f₀ * f₂ * f₃ by field_simp [h1],
        show f₀ * f₁ * f₂ * f₃ * f₂⁻¹ = f₀ * f₁ * f₃ by field_simp [h2],
        show f₀ * f₁ * f₂ * f₃ * f₃⁻¹ = f₀ * f₁ * f₂ by field_simp [h3]]
    rw [hmul, hbal, mul_zero]
  rw [fputLinearizedIntegrand_def, fputCollisionTrilinearIntegrand_def,
    fputCollisionTrilinearIntegrand_def, fputCollisionTrilinearIntegrand_def]
  dsimp only; simp only [Pi.mul_apply]
  change fputWeight ξ₀ ξ₂ * _ = f₀⁻¹ * (fputWeight ξ₀ ξ₂ * _ + fputWeight ξ₀ ξ₂ * _ +
    fputWeight ξ₀ ξ₂ * _)
  rw [← mul_add (fputWeight ξ₀ ξ₂), ← mul_add (fputWeight ξ₀ ξ₂),
    mul_left_comm f₀⁻¹ (fputWeight ξ₀ ξ₂)]
  refine congrArg (fputWeight ξ₀ ξ₂ * ·) ?_
  have hdiv : f₁ * f₂ * f₃ * (-g ξ₀ / f₀ - g ξ₁ / f₁ + g ξ₂ / f₂ + g ξ₃ / f₃) =
      f₀⁻¹ * (-g ξ₀ * (f₁ * f₂ * f₃) + f₀ * (-g ξ₁ * (f₂ * f₃) + g ξ₂ * (f₁ * f₃) +
        g ξ₃ * (f₁ * f₂))) := by
    simp only [mul_add, mul_sub]
    rw [show f₁ * f₂ * f₃ * (-g ξ₀ / f₀) = f₀⁻¹ * (-g ξ₀ * (f₁ * f₂ * f₃)) by ring,
      show f₁ * f₂ * f₃ * (g ξ₁ / f₁) = f₀⁻¹ * (f₀ * (g ξ₁ * (f₂ * f₃))) by field_simp [h0, h1],
      show f₁ * f₂ * f₃ * (g ξ₂ / f₂) = f₀⁻¹ * (f₀ * (g ξ₂ * (f₁ * f₃))) by field_simp [h0, h2],
      show f₁ * f₂ * f₃ * (g ξ₃ / f₃) = f₀⁻¹ * (f₀ * (g ξ₃ * (f₁ * f₂))) by field_simp [h0, h3]]
    ring
  rw [hdiv]; refine congrArg (f₀⁻¹ * ·) ?_
  linear_combination -(g ξ₀ + g ξ₁ + g ξ₂ + g ξ₃) * hbal'

/-- Collision frequency multiplier $a(\xi_0)$ in $L = -a\,\mathrm{Id} - K_1 + 2K_2$. -/
def fputCollisionFreq (β γ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fun ξ₂ ↦ fputResonantMap ξ₀ ξ₂; let ξ₃ := fun ξ₂ ↦ fputFourthFreq ξ₀ ξ₂
  let f := rayleighJeans fputDispersion β γ
  (fputDispersion ξ₀ / f ξ₀) *
    ∫ ξ₂, (fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ * fputDispersion (ξ₃ ξ₂) /
        Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
      (f (ξ₁ ξ₂) * f ξ₂ * f (ξ₃ ξ₂)) ∂brillouinMeasure

theorem fputCollisionFreq_def (β γ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    fputCollisionFreq β γ ξ₀ =
      let ξ₁ := fun ξ₂ ↦ fputResonantMap ξ₀ ξ₂; let ξ₃ := fun ξ₂ ↦ fputFourthFreq ξ₀ ξ₂
      let f := rayleighJeans fputDispersion β γ
      (fputDispersion ξ₀ / f ξ₀) *
        ∫ ξ₂, (fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ * fputDispersion (ξ₃ ξ₂) /
            Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (f (ξ₁ ξ₂) * f ξ₂ * f (ξ₃ ξ₂)) ∂brillouinMeasure := by rfl

private lemma fputCollisionFreq_eq_weight_integral (β γ : ℝ) (ξ₀ : T) :
    fputCollisionFreq β γ ξ₀ = (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
      ∫ ξ₂, fputWeight ξ₀ ξ₂ * (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
        rayleighJeans fputDispersion β γ ξ₂ *
        rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) ∂brillouinMeasure := by
  rw [fputCollisionFreq_def]; dsimp only
  rw [div_eq_mul_inv, mul_comm (fputDispersion ξ₀), mul_assoc, ← integral_const_mul]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by dsimp [fputWeight]; ring)

/-- Nonnegativity $0 \le a(\xi_0)$ of the linearized collision frequency. -/
theorem fputCollisionFreq_nonneg {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ : AddCircle (2 * Real.pi)) : 0 ≤ fputCollisionFreq β γ ξ₀ := by
  rw [fputCollisionFreq_eq_weight_integral]
  exact mul_nonneg (inv_nonneg.mpr (rayleighJeans_fput_pos hpos ξ₀).le)
    (integral_nonneg fun ξ₂ ↦ mul_nonneg (fputWeight_nonneg _ _)
      (mul_nonneg (mul_nonneg (rayleighJeans_fput_pos hpos _).le
        (rayleighJeans_fput_pos hpos _).le) (rayleighJeans_fput_pos hpos _).le))

@[simp, grind =] theorem fputCollisionFreq_zero (β γ : ℝ) : fputCollisionFreq β γ 0 = 0 := by
  simp [fputCollisionFreq]

/-- Even symmetry `fputCollisionFreq β γ (-ξ₀) = fputCollisionFreq β γ ξ₀`. -/
@[simp, grind =] theorem fputCollisionFreq_neg (β γ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    fputCollisionFreq β γ (-ξ₀) = fputCollisionFreq β γ ξ₀ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp
  · rw [fputCollisionFreq_eq_weight_integral, fputCollisionFreq_eq_weight_integral,
      rayleighJeans_fput_neg]
    congr 1; rw [← br_integral_neg_eq]; refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_brillouinMeasure] with ξ₂ h₂
    rw [fputWeight_neg, fputResonantMap_neg h₀ h₂, fputFourthFreq_neg h₀ h₂,
      rayleighJeans_fput_neg, rayleighJeans_fput_neg, rayleighJeans_fput_neg]

private lemma continuousAt_fputResonantMap_fst {ξ₀ ξ₂ : T} (h₀ : ξ₀ ≠ 0) :
    ContinuousAt (fun η ↦ fputResonantMap η ξ₂) ξ₀ := by
  have hx₀ := continuousAt_toIcoTwoPi h₀
  have hcos : Real.cos (|toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| / 4) ≠ 0 := by
    have hbd_lt : |toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| / 4 < Real.pi / 2 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), abs_lt]
      constructor <;> linarith [toIcoTwoPi_nonneg ξ₀, toIcoTwoPi_lt_two_pi ξ₀,
        toIcoTwoPi_nonneg ξ₂, toIcoTwoPi_lt_two_pi ξ₂]
    refine (Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) (div_nonneg (abs_nonneg _) (by norm_num)),
       hbd_lt⟩).ne'
  have htan : ContinuousAt (fun η ↦ Real.tan (|toIcoTwoPi ξ₂ - toIcoTwoPi η| / 4)) ξ₀ :=
    ContinuousAt.comp (g := Real.tan) (f := fun η ↦ |toIcoTwoPi ξ₂ - toIcoTwoPi η| / 4)
      (Real.continuousAt_tan.mpr hcos)
      ((((continuousAt_const (y := toIcoTwoPi ξ₂)).sub hx₀).abs).div_const 4)
  have hcosB : ContinuousAt (fun η ↦ Real.cos ((toIcoTwoPi η + toIcoTwoPi ξ₂) / 4)) ξ₀ :=
    Real.continuous_cos.continuousAt.comp
      ((hx₀.add (continuousAt_const (y := toIcoTwoPi ξ₂))).div_const 4)
  rw [show (fun η ↦ fputResonantMap η ξ₂) = fun η ↦ (((toIcoTwoPi ξ₂ - toIcoTwoPi η) / 2 +
      2 * Real.arcsin (Real.tan (|toIcoTwoPi ξ₂ - toIcoTwoPi η| / 4) *
        Real.cos ((toIcoTwoPi η + toIcoTwoPi ξ₂) / 4)) : ℝ) : T) from
    funext fun η ↦ by rw [fputResonantMap_def, fputResonantReal_def]]
  exact QuotientAddGroup.continuous_mk.continuousAt.comp
    (((continuousAt_const.sub hx₀).div_const 2).add
      (continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp (htan.mul hcosB))))

private lemma continuousAt_fputWeight_fst (ξ₀ : T) {ξ₂ : T} (h₂ : ξ₂ ≠ 0) :
    ContinuousAt (fun η ↦ fputWeight η ξ₂) ξ₀ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; rw [ContinuousAt, show fputWeight 0 ξ₂ = 0 by simp [fputWeight]]
    have hbd : ContinuousAt (fun η ↦ Real.sqrt (fputDispersion η) /
        (2 * Real.sqrt (fputDispersion ξ₂))) 0 :=
      (Real.continuous_sqrt.continuousAt.comp continuous_fputDispersion.continuousAt).div_const _
    rw [ContinuousAt, fputDispersion_zero, Real.sqrt_zero, zero_div] at hbd
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun η ↦ ?_) hbd)
    by_cases hη : η = 0
    · simp [hη, fputWeight]
    · have h0η := (fputDispersion_pos_iff η).2 hη; have h02 := (fputDispersion_pos_iff ξ₂).2 h₂
      rw [Real.norm_eq_abs, abs_of_nonneg (fputWeight_nonneg η ξ₂)]; dsimp only [fputWeight]
      have htri : fputDispersion (fputResonantMap η ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq η ξ₂) ≤ 1 :=
        (mul_le_mul ((mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
          (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1))
          (fputDispersion_le_one _) (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc fputDispersion η * fputDispersion (fputResonantMap η ξ₂) * fputDispersion ξ₂ *
              fputDispersion (fputFourthFreq η ξ₂) / Real.sqrt (fputDenominatorPlus η ξ₂)
            = fputDispersion η * (fputDispersion (fputResonantMap η ξ₂) * fputDispersion ξ₂ *
                fputDispersion (fputFourthFreq η ξ₂)) / Real.sqrt (fputDenominatorPlus η ξ₂) := by
              ring
        _ ≤ fputDispersion η * 1 / Real.sqrt (fputDenominatorPlus η ξ₂) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri h0η.le) (Real.sqrt_nonneg _)
        _ ≤ fputDispersion η * 1 / (2 * Real.sqrt (fputDispersion η * fputDispersion ξ₂)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus η ξ₂)
        _ = Real.sqrt (fputDispersion η) / (2 * Real.sqrt (fputDispersion ξ₂)) := by
            rw [mul_one, Real.sqrt_mul h0η.le]
            nth_rw 1 [← Real.mul_self_sqrt h0η.le]
            field_simp [(Real.sqrt_pos.mpr h0η).ne', (Real.sqrt_pos.mpr h02).ne']
  · have h1 := continuousAt_fputResonantMap_fst (ξ₂ := ξ₂) h₀
    have h3 : ContinuousAt (fun η ↦ fputFourthFreq η ξ₂) ξ₀ :=
      (show (fun η ↦ fputFourthFreq η ξ₂) = fun η ↦ η + fputResonantMap η ξ₂ - ξ₂ from
        funext fun η ↦ fputFourthFreq_def η ξ₂) ▸ ((continuousAt_id.add h1).sub continuousAt_const)
    have hhalf : ContinuousAt (fun η ↦ toIcoTwoPi η / 2) ξ₀ :=
      (continuousAt_toIcoTwoPi h₀).div_const 2
    have hden : ContinuousAt (fun η ↦ fputDenominatorPlus η ξ₂) ξ₀ :=
      (show (fun η ↦ fputDenominatorPlus η ξ₂) = fun η ↦
          (Real.cos (toIcoTwoPi η / 2) + Real.cos (toIcoTwoPi ξ₂ / 2)) ^ 2 +
            4 * Real.sin (toIcoTwoPi η / 2) * Real.sin (toIcoTwoPi ξ₂ / 2) from
        funext fun η ↦ fputDenominatorPlus_def η ξ₂) ▸
        ((((Real.continuous_cos.continuousAt.comp hhalf).add continuousAt_const).pow 2).add
          ((continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hhalf)).mul
            continuousAt_const))
    exact (((continuous_fputDispersion.continuousAt.mul
      (continuous_fputDispersion.continuousAt.comp h1)).mul continuousAt_const).mul
      (continuous_fputDispersion.continuousAt.comp h3)).div
      (Real.continuous_sqrt.continuousAt.comp hden)
      (Real.sqrt_pos.mpr (fputDenominatorPlus_pos ξ₀ ξ₂)).ne'

/-- Continuity of the collision frequency multiplier $a(\xi_0)$ on `AddCircle (2 * Real.pi)`. -/
theorem fputCollisionFreq_continuous {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Continuous (fputCollisionFreq β γ) := by
  obtain ⟨_, C, _, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hf_c := rayleighJeans_fput_continuous hpos
  have hC0 : 0 ≤ C := (rayleighJeans_fput_pos hpos 0).le.trans (hb 0).2
  have hprod_bd : ∀ a b c : T, 0 ≤ rayleighJeans fputDispersion β γ a *
      rayleighJeans fputDispersion β γ b * rayleighJeans fputDispersion β γ c ∧
      rayleighJeans fputDispersion β γ a * rayleighJeans fputDispersion β γ b *
        rayleighJeans fputDispersion β γ c ≤ C ^ 3 := fun a b c ↦ by
    have hnn := fun x ↦ (rayleighJeans_fput_pos hpos x).le
    exact ⟨mul_nonneg (mul_nonneg (hnn a) (hnn b)) (hnn c),
      (mul_le_mul (mul_le_mul (hb a).2 (hb b).2 (hnn b) hC0) (hb c).2
        (hnn c) (mul_nonneg hC0 hC0)).trans_eq (by ring)⟩
  have hint_c : Continuous (fun ξ₀ ↦ ∫ ξ₂, fputWeight ξ₀ ξ₂ *
      (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
        rayleighJeans fputDispersion β γ ξ₂ *
        rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) ∂brillouinMeasure) := by
    rw [continuous_iff_continuousAt]; intro ξ₀
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ C ^ 3) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun η ↦ ((measurable_fputWeight_uncurry.comp
        (measurable_const.prodMk measurable_id)).mul (((hf_c.measurable.comp
        (measurable_fputResonantMap_uncurry.comp (measurable_const.prodMk measurable_id))).mul
        hf_c.measurable).mul (hf_c.measurable.comp (measurable_fputFourthFreq_uncurry.comp
        (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
    · refine Eventually.of_forall fun η ↦ Eventually.of_forall fun ξ₂ ↦ ?_
      have hp := hprod_bd (fputResonantMap η ξ₂) ξ₂ (fputFourthFreq η ξ₂)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fputWeight_nonneg _ _) hp.1)]
      exact (mul_le_mul (fputWeight_le_one η ξ₂) hp.2 hp.1 zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_ne_zero_brillouinMeasure] with ξ₂ h₂
      have hw := continuousAt_fputWeight_fst ξ₀ h₂
      by_cases h₀ : ξ₀ = 0
      · subst h₀; have hz : fputWeight 0 ξ₂ = 0 := by simp [fputWeight]
        rw [ContinuousAt, hz, zero_mul]
        have hwn : Tendsto (fun η ↦ ‖fputWeight η ξ₂‖ * C ^ 3) (𝓝 0) (𝓝 0) := by
          simpa [ContinuousAt, hz] using hw.norm.mul_const (C ^ 3)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun η ↦ ?_) hwn)
        have hp := hprod_bd (fputResonantMap η ξ₂) ξ₂ (fputFourthFreq η ξ₂)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1, ← Real.norm_eq_abs (fputWeight η ξ₂)]
        exact mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)
      · have h1 := continuousAt_fputResonantMap_fst (ξ₂ := ξ₂) h₀
        have h3 : ContinuousAt (fun η ↦ fputFourthFreq η ξ₂) ξ₀ :=
          (show (fun η ↦ fputFourthFreq η ξ₂) = fun η ↦ η + fputResonantMap η ξ₂ - ξ₂ from
            funext fun η ↦ fputFourthFreq_def η ξ₂) ▸
            ((continuousAt_id.add h1).sub continuousAt_const)
        exact hw.mul (((hf_c.continuousAt.comp h1).mul continuousAt_const).mul
          (hf_c.continuousAt.comp h3))
  exact ((hf_c.inv₀ fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).ne').mul hint_c).congr fun ξ₀ ↦
    (fputCollisionFreq_eq_weight_integral β γ ξ₀).symm

/-- Uniform upper bound $0 \le a(\xi_0) \le C_a$ on the collision frequency multiplier. -/
theorem exists_bound_fputCollisionFreq {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀, fputCollisionFreq β γ ξ₀ ≤ C := by
  obtain ⟨cf, Cf, hcf, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hb 0).1).trans_le (hb 0).2
  refine ⟨cf⁻¹ * (Cf ^ 3 * (2 * Real.pi)), by positivity, fun ξ₀ ↦ ?_⟩
  rw [fputCollisionFreq_eq_weight_integral]
  have hnn : ∀ x, 0 ≤ rayleighJeans fputDispersion β γ x := fun x ↦
    (rayleighJeans_fput_pos hpos x).le
  refine mul_le_mul (inv_anti₀ hcf (hb ξ₀).1) ?_ (integral_nonneg fun y ↦
    mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (mul_nonneg (hnn _) (hnn y)) (hnn _)))
    (inv_nonneg.2 hcf.le)
  calc _ ≤ ∫ _ : T, Cf ^ 3 ∂brillouinMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun y ↦
          mul_nonneg (fputWeight_nonneg _ _) (mul_nonneg (mul_nonneg (hnn _) (hnn y)) (hnn _)))
          (integrable_const _) (Eventually.of_forall fun ξ₂ ↦ (mul_le_mul (fputWeight_le_one _ _)
            ((mul_le_mul (mul_le_mul (hb _).2 (hb ξ₂).2 (hnn ξ₂) hCf0.le) (hb _).2 (hnn _)
              (mul_nonneg hCf0.le hCf0.le)).trans_eq (by ring))
            (mul_nonneg (mul_nonneg (hnn _) (hnn ξ₂)) (hnn _)) zero_le_one).trans_eq (one_mul _))
    _ = Cf ^ 3 * (2 * Real.pi) := by
        rw [integral_const, smul_eq_mul, Measure.real, brillouinMeasure_univ,
          ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring

/-- Integral kernel $K_2(\xi_0, \xi_2)$ of the linearized FPUT operator. -/
def fputK2Kernel (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  let f := rayleighJeans fputDispersion β γ
  (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * (f ξ₁ * f ξ₃)

theorem fputK2Kernel_def (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputK2Kernel β γ ξ₀ ξ₂ =
      let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
      let f := rayleighJeans fputDispersion β γ
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * (f ξ₁ * f ξ₃) := by rfl

/-- Kernel symmetry $K_2(\xi_0, \xi_2) = K_2(\xi_2, \xi_0)$. -/
theorem fputK2Kernel_symm (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputK2Kernel β γ ξ₀ ξ₂ = fputK2Kernel β γ ξ₂ ξ₀ := by
  rw [fputK2Kernel_def, fputK2Kernel_def]; change fputWeight ξ₀ ξ₂ * _ = fputWeight ξ₂ ξ₀ * _
  rw [fputWeight_comm ξ₀ ξ₂, fputFourthFreq_eq_swap ξ₀ ξ₂, fputFourthFreq_eq_swap ξ₂ ξ₀]; ring

theorem fputK2Kernel_nonneg {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : 0 ≤ fputK2Kernel β γ ξ₀ ξ₂ :=
  mul_nonneg (fputWeight_nonneg ξ₀ ξ₂)
    (mul_nonneg (rayleighJeans_fput_pos hpos _).le (rayleighJeans_fput_pos hpos _).le)

theorem fputK2Kernel_neg (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputK2Kernel β γ (-ξ₀) (-ξ₂) = fputK2Kernel β γ ξ₀ ξ₂ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputK2Kernel]
  · by_cases h₂ : ξ₂ = 0
    · subst h₂; simp [fputK2Kernel]
    · rw [fputK2Kernel_def, fputK2Kernel_def]
      change fputWeight (-ξ₀) (-ξ₂) * _ = fputWeight ξ₀ ξ₂ * _
      rw [fputWeight_neg, fputResonantMap_neg h₀ h₂, fputFourthFreq_neg h₀ h₂,
        rayleighJeans_fput_neg, rayleighJeans_fput_neg]

theorem exists_bound_fputK2Kernel {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ ξ₂, fputK2Kernel β γ ξ₀ ξ₂ ≤ C := by
  obtain ⟨_, Cf, hcf, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hb 0).1).trans_le (hb 0).2
  refine ⟨Cf ^ 2, sq_pos_of_pos hCf0, fun ξ₀ ξ₂ ↦ ?_⟩
  rw [fputK2Kernel_def]; change fputWeight ξ₀ ξ₂ * _ ≤ Cf ^ 2
  have hnn1 := (rayleighJeans_fput_pos hpos (fputResonantMap ξ₀ ξ₂)).le
  have hnn3 := (rayleighJeans_fput_pos hpos (fputFourthFreq ξ₀ ξ₂)).le
  exact (mul_le_mul (fputWeight_le_one _ _) (mul_le_mul (hb _).2 (hb _).2 hnn3 hCf0.le)
    (mul_nonneg hnn1 hnn3) zero_le_one).trans_eq (by ring)

/-- Pointwise multiplication operator $(A g)(\xi_0) = a(\xi_0) g(\xi_0)$. -/
def fputLinearizedMultOp (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ := fputCollisionFreq β γ ξ₀ * g ξ₀

theorem fputLinearizedMultOp_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedMultOp β γ g ξ₀ = fputCollisionFreq β γ ξ₀ * g ξ₀ := by rfl

@[simp, grind =] theorem fputLinearizedMultOp_apply (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedMultOp β γ g ξ₀ = fputCollisionFreq β γ ξ₀ * g ξ₀ := by rfl

/-- Pointwise integral operator $(K_2 g)(\xi_0) = \int_{\mathbb{T}} K_2(\xi_0, \xi_2) g(\xi_2)
\,\mathrm{d}\xi_2$. -/
def fputLinearizedK2 (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ ξ₂, fputK2Kernel β γ ξ₀ ξ₂ * g ξ₂ ∂brillouinMeasure

theorem fputLinearizedK2_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK2 β γ g ξ₀ = ∫ ξ₂, fputK2Kernel β γ ξ₀ ξ₂ * g ξ₂ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem fputLinearizedK2_zero (β γ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK2 β γ 0 ξ₀ = 0 := by simp [fputLinearizedK2]

/-- Pointwise singular integral operator $(K_1 g)(\xi_0)$. -/
def fputLinearizedK1 (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fun ξ₂ ↦ fputResonantMap ξ₀ ξ₂; let ξ₃ := fun ξ₂ ↦ fputFourthFreq ξ₀ ξ₂
  let f := rayleighJeans fputDispersion β γ
  ∫ ξ₂, (fputDispersion ξ₀ * fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ * fputDispersion (ξ₃ ξ₂) /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * (f ξ₂ * f (ξ₃ ξ₂)) * g (ξ₁ ξ₂) ∂brillouinMeasure

theorem fputLinearizedK1_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK1 β γ g ξ₀ =
      let ξ₁ := fun ξ₂ ↦ fputResonantMap ξ₀ ξ₂; let ξ₃ := fun ξ₂ ↦ fputFourthFreq ξ₀ ξ₂
      let f := rayleighJeans fputDispersion β γ
      ∫ ξ₂, (fputDispersion ξ₀ * fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (ξ₃ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (f ξ₂ * f (ξ₃ ξ₂)) * g (ξ₁ ξ₂) ∂brillouinMeasure := by rfl

@[simp, grind =] theorem fputLinearizedK1_zero (β γ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK1 β γ 0 ξ₀ = 0 := by simp [fputLinearizedK1]

/-- Compact-perturbation part $(K g)(\xi_0) = -(K_1 g)(\xi_0) + 2(K_2 g)(\xi_0)$. -/
def fputLinearizedK (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  -fputLinearizedK1 β γ g ξ₀ + 2 * fputLinearizedK2 β γ g ξ₀

theorem fputLinearizedK_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK β γ g ξ₀ =
      -fputLinearizedK1 β γ g ξ₀ + 2 * fputLinearizedK2 β γ g ξ₀ := by rfl

@[simp, grind =] theorem fputLinearizedK_apply (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputLinearizedK β γ g ξ₀ =
      -fputLinearizedK1 β γ g ξ₀ + 2 * fputLinearizedK2 β γ g ξ₀ := by rfl

private lemma fput_fixed_fst_S_pos {A B θ : ℝ}
    (hA0 : 0 < A) (hB_lt : A + B < Real.pi) (hAB : A < B) (hB_pi : B < Real.pi)
    (hsinθ : Real.sin θ = Real.tan A * Real.cos B) (hcθ : 0 < Real.cos θ) :
    0 < Real.cos A ^ 2 * Real.cos θ + Real.cos B + Real.sin A * Real.cos A * Real.sin B := by
  have hcA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (hA0.trans hAB) hB_pi
  by_cases hcb : 0 ≤ Real.cos B + Real.sin A * Real.cos A * Real.sin B
  · rw [add_assoc]; exact lt_add_of_pos_of_le (mul_pos (sq_pos_of_pos hcA) hcθ) hcb
  · push Not at hcb; set t := -Real.cos B
    have ht0 : 0 < t := by dsimp [t]; nlinarith [mul_pos (mul_pos hsA hcA) hsB]
    have ht_lt : t < Real.cos A := by
      have h := Real.strictAntiOn_cos ⟨(hA0.trans hAB).le, hB_pi.le⟩ ⟨by linarith, by linarith⟩
        (by linarith : B < Real.pi - A)
      rw [Real.cos_pi_sub] at h; dsimp [t]; linarith
    have hsB_gt : Real.sin A < Real.sin B := by
      have hsq : Real.sin A ^ 2 < Real.sin B ^ 2 := by
        nlinarith [ht0, ht_lt, hcA, Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B]
      nlinarith [hsA, hsB]
    have hcT_sq : (Real.cos A ^ 2 * Real.cos θ) ^ 2 =
        Real.cos A ^ 4 - Real.sin A ^ 2 * Real.cos A ^ 2 * t ^ 2 := by
      have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq θ
      rw [mul_pow, hcs, hsinθ, show t = -Real.cos B by rfl, Real.tan_eq_sin_div_cos]
      field_simp [hcA.ne']
    have hdiff : (Real.cos A ^ 2 * Real.cos θ) ^ 2 -
        (Real.cos B + Real.sin A * Real.cos A * Real.sin B) ^ 2 =
        (Real.cos A - t) * (t + Real.cos A * (Real.cos A ^ 2 - Real.sin A ^ 2)) +
          2 * Real.sin A * Real.cos A * t * (Real.sin B - Real.sin A) := by
      rw [hcT_sq, show Real.cos B = -t by dsimp [t]; ring]
      have hts : t ^ 2 + Real.sin B ^ 2 = 1 := by
        dsimp [t]; linear_combination Real.sin_sq_add_cos_sq B
      linear_combination -(Real.sin A ^ 2 * Real.cos A ^ 2 * hts) +
        t * Real.cos A * Real.sin_sq_add_cos_sq A
    have hfac2 : 0 < t + Real.cos A * (Real.cos A ^ 2 - Real.sin A ^ 2) := by
      have ht2 : Real.sin A ^ 2 * Real.cos A < t := by
        have h := mul_lt_mul_of_pos_left hsB_gt (mul_pos hsA hcA); dsimp [t]; linarith
      linarith [pow_pos hcA 3,
        show Real.sin A ^ 2 * Real.cos A + Real.cos A * (Real.cos A ^ 2 - Real.sin A ^ 2) =
          Real.cos A ^ 3 by ring]
    have hdiff_pos : 0 < (Real.cos A ^ 2 * Real.cos θ) ^ 2 -
        (Real.cos B + Real.sin A * Real.cos A * Real.sin B) ^ 2 := by
      rw [hdiff]; have := mul_pos (sub_pos.2 ht_lt) hfac2
      have : 0 ≤ 2 * Real.sin A * Real.cos A * t * (Real.sin B - Real.sin A) := by positivity
      linarith
    by_contra hle; push Not at hle
    have hle' : Real.cos A ^ 2 * Real.cos θ ≤ -(Real.cos B + Real.sin A * Real.cos A *
        Real.sin B) := by linarith
    have hsq := sq_le_sq' (by linarith [mul_pos (sq_pos_of_pos hcA) hcθ]) hle'
    linarith [hdiff_pos, show (-(Real.cos B + Real.sin A * Real.cos A * Real.sin B)) ^ 2 =
      (Real.cos B + Real.sin A * Real.cos A * Real.sin B) ^ 2 by ring]

private lemma fput_fixed_fst_S_sq {x₀ ψ A B θ : ℝ} (hcA : Real.cos A ≠ 0)
    (hx₀_half : x₀ / 2 = A + B) (hψ_half : ψ / 2 = A + θ)
    (hsinθ : Real.sin θ = Real.tan A * Real.cos B) (hξ₀ : toIcoTwoPi (x₀ : T) = x₀)
    (hξ₃ : toIcoTwoPi (ψ : T) = ψ) :
    (Real.cos A ^ 2 * Real.cos θ + Real.cos B + Real.sin A * Real.cos A * Real.sin B) ^ 2 =
      Real.cos A ^ 2 * fputDenominatorPlus (x₀ : T) (ψ : T) := by
  set S := Real.cos A ^ 2 * Real.cos θ + Real.cos B + Real.sin A * Real.cos A * Real.sin B
  rw [fputDenominatorPlus_def, hξ₀, hξ₃, hx₀_half, hψ_half, Real.cos_add, Real.cos_add,
    Real.sin_add, Real.sin_add]
  have hcsθ : Real.cos A * Real.sin θ = Real.sin A * Real.cos B := by
    rw [hsinθ, Real.tan_eq_sin_div_cos]; field_simp [hcA]
  set U := Real.cos A * (Real.cos A * Real.cos B - Real.sin A * Real.sin B +
    (Real.cos A * Real.cos θ - Real.sin A * Real.sin θ))
  set V := Real.cos A * (Real.sin A * Real.cos θ + Real.cos A * Real.sin θ)
  have hU : U = Real.cos A ^ 2 * Real.cos θ + (Real.cos A ^ 2 - Real.sin A ^ 2) * Real.cos B -
      Real.sin A * Real.cos A * Real.sin B := by dsimp [U]; linear_combination -Real.sin A * hcsθ
  have hV : V = Real.sin A * Real.cos A * (Real.cos θ + Real.cos B) := by
    dsimp [V]; linear_combination Real.cos A * hcsθ
  have hU_sq : Real.cos A ^ 2 * (Real.cos A * Real.cos B - Real.sin A * Real.sin B +
      (Real.cos A * Real.cos θ - Real.sin A * Real.sin θ)) ^ 2 = U ^ 2 := by dsimp [U]; ring
  have hV_sq : Real.cos A ^ 2 * (4 * (Real.sin A * Real.cos B + Real.cos A * Real.sin B) *
      (Real.sin A * Real.cos θ + Real.cos A * Real.sin θ)) =
      4 * (Real.sin A * Real.cos B + Real.cos A * Real.sin B) * Real.cos A * V := by
    dsimp [V]; ring
  rw [mul_add, hU_sq, hV_sq, hU, hV]
  have hsc := Real.sin_sq_add_cos_sq A
  dsimp only [S]
  linear_combination -(2 * Real.cos B * (Real.cos A ^ 2 * Real.cos θ +
    Real.sin A * Real.cos A * Real.sin B) +
    Real.cos B ^ 2 * (1 + Real.sin A ^ 2 + Real.cos A ^ 2)) * hsc

private lemma fput_fixed_fst_involution {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    let ψ := x₀ + fputBranchGt x₀ x₂ - x₂
    (0 < ψ ∧ ψ < x₀) ∧ fputBranchGt x₀ ψ = fputBranchGt x₀ x₂ ∧
      x₀ + fputBranchGt x₀ ψ - ψ = x₂ ∧
      HasDerivAt (fun y ↦ x₀ + fputBranchGt x₀ y - y)
        (deriv (fun y ↦ x₀ + fputBranchGt x₀ y - y) x₂) x₂ ∧
      deriv (fun y ↦ x₀ + fputBranchGt x₀ y - y) x₂ < 0 ∧
      |deriv (fun y ↦ x₀ + fputBranchGt x₀ y - y) x₂| *
          Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
        Real.sqrt (fputDenominatorPlus (x₀ : T) (ψ : T)) := by
  intro ψ
  have hb := fputBranchGt_bounds_on_triangle hx₂ hlt hx₀
  have hψ : ψ ∈ Ioo 0 x₀ := hb.2
  have hx₁ : fputBranchGt x₀ x₂ + 2 * Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨hx₂.trans hb.1.1, hb.1.2⟩
  have hξ₀ : toIcoTwoPi (x₀ : T) = x₀ := toIcoTwoPi_coe_of_mem ⟨(hx₂.trans hlt).le, hx₀⟩
  have hξ₂ : toIcoTwoPi (x₂ : T) = x₂ := toIcoTwoPi_coe_of_mem ⟨hx₂.le, hlt.trans hx₀⟩
  have hξ₃ : toIcoTwoPi (ψ : T) = ψ := toIcoTwoPi_coe_of_mem ⟨hψ.1.le, hψ.2.trans hx₀⟩
  have hres1 :
      fputResonantMap (x₀ : T) (x₂ : T) = ((fputBranchGt x₀ x₂ + 2 * Real.pi : ℝ) : T) := by
    rw [fputResonantMap_def, hξ₀, hξ₂, ← fputBranchGt_eq_fputResonantReal hlt.le,
      QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hres3 : fputFourthFreq (x₀ : T) (x₂ : T) = (ψ : T) := by
    rw [fputFourthFreq_def, hres1]; dsimp only [ψ]
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
      AddCircle.coe_period]; abel
  have heff_swap : ((x₀ : T), fputResonantMap (x₀ : T) (x₂ : T), (ψ : T), (x₂ : T)) ∈
      effectiveCubicResonantSet fputDispersion := by
    have hmem : ((x₀ : T), fputResonantMap (x₀ : T) (x₂ : T), (x₂ : T),
        fputFourthFreq (x₀ : T) (x₂ : T)) ∈ effectiveCubicResonantSet fputDispersion := by
      rw [effectiveCubicResonantSet_fputDispersion_eq]
      refine ⟨((x₀ : T), (x₂ : T)), ⟨?_, ?_, fun h ↦ by
        have ht := congrArg toIcoTwoPi h; rw [hξ₀, hξ₂] at ht; linarith⟩, rfl⟩
      · rw [← toIcoTwoPi_pos_iff, hξ₀]; exact hx₂.trans hlt
      · rw [← toIcoTwoPi_pos_iff, hξ₂]; exact hx₂
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at hmem ⊢
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul] at hmem ⊢
    rw [hres3] at hmem
    refine ⟨⟨calc (x₀ : T) = -fputResonantMap (x₀ : T) (x₂ : T) + (x₂ : T) + (ψ : T) := hmem.1.1
      _ = -fputResonantMap (x₀ : T) (x₂ : T) + (ψ : T) + (x₂ : T) := by abel,
      by linarith [hmem.1.2]⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [exact hmem.2 (Or.inr ⟨h2, h1⟩); exact hmem.2 (Or.inl ⟨h2, h1⟩)]
  have hres_ψ : fputResonantMap (x₀ : T) (ψ : T) = fputResonantMap (x₀ : T) (x₂ : T) := by
    rw [effectiveCubicResonantSet_fputDispersion_eq] at heff_swap
    rcases heff_swap with ⟨⟨_, _⟩, _, hEq⟩
    obtain ⟨rfl, h1, rfl, _⟩ := by simpa [Prod.ext_iff] using hEq
    exact h1
  have hbψ := fputBranchGt_bounds_on_triangle hψ.1 hψ.2 hx₀
  have hbr_eq : fputBranchGt x₀ ψ = fputBranchGt x₀ x₂ := by
    have hcoe : ((fputBranchGt x₀ ψ + 2 * Real.pi : ℝ) : T) =
        ((fputBranchGt x₀ x₂ + 2 * Real.pi : ℝ) : T) := by
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        fputBranchGt_eq_fputResonantReal hψ.2.le]
      calc (fputResonantReal x₀ ψ : T) = fputResonantMap (x₀ : T) (ψ : T) := by
            rw [fputResonantMap_def, hξ₀, hξ₃]
        _ = fputResonantMap (x₀ : T) (x₂ : T) := hres_ψ
        _ = ((fputBranchGt x₀ x₂ + 2 * Real.pi : ℝ) : T) := hres1
    have ht := congrArg toIcoTwoPi hcoe
    rw [toIcoTwoPi_coe_of_mem ⟨(hψ.1.trans hbψ.1.1).le, hbψ.1.2⟩,
      toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩] at ht; linarith
  have hinv : x₀ + fputBranchGt x₀ ψ - ψ = x₂ := by rw [hbr_eq]; dsimp only [ψ]; ring
  set A := (x₀ - x₂) / 4; set B := (x₀ + x₂) / 4; set u := Real.tan A * Real.cos B
  set θ := Real.arcsin u
  have hhp := mem_fputSmoothDom_of_triangle hx₂ hlt hx₀
  have hu_abs := abs_lt.mp
    (by have h := hhp; rw [fputSmoothDom_def, Set.mem_ofPred] at h; exact h.2.2)
  have hcA : 0 < Real.cos A :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [A]; linarith [Real.pi_pos], by dsimp [A]; linarith⟩
  have hsinθ : Real.sin θ = u := Real.sin_arcsin hu_abs.1.le hu_abs.2.le
  have hcosθ : Real.cos θ = Real.sqrt (1 - u ^ 2) := Real.cos_arcsin u
  have hcT : 0 < Real.cos θ := hcosθ ▸ Real.sqrt_pos.mpr (by nlinarith [hu_abs.1, hu_abs.2])
  set S := Real.cos A ^ 2 * Real.cos θ + Real.cos B + Real.sin A * Real.cos A * Real.sin B
  have hS_pos : 0 < S := fput_fixed_fst_S_pos (by dsimp [A]; linarith)
    (by dsimp [A, B]; linarith) (by dsimp [A, B]; linarith) (by dsimp [B]; linarith) hsinθ hcT
  set d := -(1 / 2 + (Real.cos B / Real.cos A ^ 2 + Real.tan A * Real.sin B) /
    (2 * Real.sqrt (1 - u ^ 2)))
  have hd_val : HasDerivAt (fun y ↦ x₀ + fputBranchGt x₀ y - y) d x₂ :=
    (((hasDerivAt_const x₂ x₀).add (hasDerivAt_fputBranchGt_snd hhp)).sub
      (hasDerivAt_id x₂)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by dsimp [d, A, B, u]; ring)
  have h1u : 1 - u ^ 2 = fputDenominatorPlus (x₀ : T) (x₂ : T) / (4 * Real.cos A ^ 2) := by
    rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub, hξ₀, hξ₂,
      show (x₂ - x₀) / 4 = -A by dsimp [A]; ring, Real.cos_neg, Real.sin_neg, neg_sq]
    dsimp [u, B]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcA.ne']
  have hsqrt_02 : Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
      2 * Real.cos A * Real.cos θ := by
    rw [hcosθ, show fputDenominatorPlus (x₀ : T) (x₂ : T) = (2 * Real.cos A) ^ 2 * (1 - u ^ 2) by
        rw [h1u]; field_simp [hcA.ne']; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have hd_S : -d * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) = S / Real.cos A := by
    dsimp only [d, S]; rw [hsqrt_02, ← hcosθ, Real.tan_eq_sin_div_cos]
    field_simp [hcA.ne', hcT.ne']; ring
  have hd_neg : d < 0 := by
    have hpos_lhs : 0 < -d * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) :=
      hd_S.symm ▸ div_pos hS_pos hcA
    nlinarith [Real.sqrt_pos.mpr (fputDenominatorPlus_pos (x₀ : T) (x₂ : T))]
  have hS_sq := fput_fixed_fst_S_sq hcA.ne' (by dsimp [A, B]; ring)
    (by dsimp [ψ, A, B, u, θ]; rw [fputBranchGt_def]; ring) hsinθ hξ₀ hξ₃
  refine ⟨⟨hψ.1, hψ.2⟩, hbr_eq, hinv, hd_val.deriv ▸ hd_val, hd_val.deriv ▸ hd_neg, ?_⟩
  rw [hd_val.deriv, abs_of_neg hd_neg, hd_S]
  have hdiv_sq : (S / Real.cos A) ^ 2 = fputDenominatorPlus (x₀ : T) (ψ : T) := by
    rw [div_pow, hS_sq]; field_simp [hcA.ne']
  nlinarith [Real.sq_sqrt (fputDenominatorPlus_pos (x₀ : T) (ψ : T)).le,
    Real.sqrt_nonneg (fputDenominatorPlus (x₀ : T) (ψ : T)), div_pos hS_pos hcA]

private lemma integrable_fputK2Kernel_mul {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {g : T → ℝ} (hg : Integrable g brillouinMeasure) (ξ₀ : T) :
    Integrable (fun ξ₂ ↦ fputK2Kernel β γ ξ₀ ξ₂ * g ξ₂) brillouinMeasure := by
  obtain ⟨CK, _, hCK⟩ := exists_bound_fputK2Kernel hpos
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hm : Measurable (fputK2Kernel β γ ξ₀) := by
    rw [show fputK2Kernel β γ ξ₀ = fun ξ₂ ↦ fputWeight ξ₀ ξ₂ *
        (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) from
      funext fun ξ₂ ↦ fputK2Kernel_def β γ ξ₀ ξ₂]
    exact (measurable_fputWeight_uncurry.comp (measurable_const.prodMk measurable_id)).mul
      ((hf_m.comp (measurable_fputResonantMap_uncurry.comp
        (measurable_const.prodMk measurable_id))).mul
        (hf_m.comp (measurable_fputFourthFreq_uncurry.comp
          (measurable_const.prodMk measurable_id))))
  refine (hg.norm.const_mul CK).mono' (hm.aestronglyMeasurable.mul hg.1)
    (Eventually.of_forall fun ξ₂ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputK2Kernel_nonneg hpos ξ₀ ξ₂)]
  exact mul_le_mul_of_nonneg_right (hCK ξ₀ ξ₂) (abs_nonneg _)

private lemma fputK2_swap_symm_Ioo_lt {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {g : T → ℝ} (hg : Integrable g brillouinMeasure) {x₀ : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < 2 * Real.pi) :
    let f := rayleighJeans fputDispersion β γ
    IntegrableOn (fun x₂ : ℝ ↦ fputWeight (x₀ : T) (x₂ : T) *
        (f (fputResonantMap (x₀ : T) (x₂ : T)) * f (x₂ : T)) *
        g (fputFourthFreq (x₀ : T) (x₂ : T))) (Ioo 0 x₀) volume ∧
      ∫ x₂ in Ioo 0 x₀, fputWeight (x₀ : T) (x₂ : T) *
          (f (fputResonantMap (x₀ : T) (x₂ : T)) * f (x₂ : T)) *
          g (fputFourthFreq (x₀ : T) (x₂ : T)) =
        ∫ x₂ in Ioo 0 x₀, fputK2Kernel β γ (x₀ : T) (x₂ : T) * g (x₂ : T) := by
  intro f
  set ψ : ℝ → ℝ := fun x₂ ↦ x₀ + fputBranchGt x₀ x₂ - x₂
  set ψ' : ℝ → ℝ := deriv ψ
  have hinv : ∀ x₂ ∈ Ioo 0 x₀, ψ x₂ ∈ Ioo 0 x₀ ∧ fputBranchGt x₀ (ψ x₂) = fputBranchGt x₀ x₂ ∧
      ψ (ψ x₂) = x₂ ∧ HasDerivWithinAt ψ (ψ' x₂) (Ioo 0 x₀) x₂ ∧
      |ψ' x₂| * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
        Real.sqrt (fputDenominatorPlus (x₀ : T) (ψ x₂ : T)) := fun x₂ hx₂ ↦ by
    have h := fput_fixed_fst_involution hx₂.1 hx₂.2 hx₀_lt
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.hasDerivWithinAt, h.2.2.2.2.2⟩
  have hψ_img : ψ '' Ioo 0 x₀ = Ioo 0 x₀ := Set.Subset.antisymm
    (by rintro _ ⟨x₂, hx₂, rfl⟩; exact (hinv x₂ hx₂).1)
    fun x₂ hx₂ ↦ ⟨ψ x₂, (hinv x₂ hx₂).1, (hinv x₂ hx₂).2.2.1⟩
  have hψ_inj : InjOn ψ (Ioo 0 x₀) := fun a ha b hb heq ↦ by
    rw [← (hinv a ha).2.2.1, ← (hinv b hb).2.2.1, heq]
  have hG_int_full : IntegrableOn (fun x₂ : ℝ ↦ fputK2Kernel β γ (x₀ : T) (x₂ : T) * g (x₂ : T))
      (Ioo 0 x₀) volume :=
    (measurePreserving_coe_Ioo.integrable_comp_of_integrable
      (integrable_fputK2Kernel_mul hpos hg (x₀ : T))).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right hx₀_lt.le) le_rfl)
  have hpt : ∀ x₂ ∈ Ioo 0 x₀, |ψ' x₂| • (fputK2Kernel β γ (x₀ : T) ((ψ x₂ : ℝ) : T) *
      g ((ψ x₂ : ℝ) : T)) =
      fputWeight (x₀ : T) (x₂ : T) * (f (fputResonantMap (x₀ : T) (x₂ : T)) * f (x₂ : T)) *
        g (fputFourthFreq (x₀ : T) (x₂ : T)) := fun x₂ hx₂ ↦ by
    have ⟨hψ_mem, hbr, _, _, hjac_raw⟩ := hinv x₂ hx₂
    have hξ₀ := toIcoTwoPi_coe_of_mem ⟨hx₀_pos.le, hx₀_lt⟩
    have hξ₂ := toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2.trans hx₀_lt⟩
    have hξψ := toIcoTwoPi_coe_of_mem ⟨hψ_mem.1.le, hψ_mem.2.trans hx₀_lt⟩
    have hm1 : fputResonantMap (x₀ : T) (x₂ : T) =
        ((fputBranchGt x₀ x₂ + 2 * Real.pi : ℝ) : T) := by
      rw [fputResonantMap_def, hξ₀, hξ₂, ← fputBranchGt_eq_fputResonantReal hx₂.2.le,
        QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    have hm3 : fputFourthFreq (x₀ : T) (x₂ : T) = (ψ x₂ : T) := by
      rw [fputFourthFreq_def, hm1, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
        show x₀ + (fputBranchGt x₀ x₂ + 2 * Real.pi) - x₂ = ψ x₂ + 2 * Real.pi by
          dsimp [ψ]; ring, QuotientAddGroup.mk_add]; simp [AddCircle.coe_period]
    have hm1' : fputResonantMap (x₀ : T) (ψ x₂ : T) = fputResonantMap (x₀ : T) (x₂ : T) := by
      rw [fputResonantMap_def, hξ₀, hξψ, ← fputBranchGt_eq_fputResonantReal hψ_mem.2.le, hbr, hm1,
        QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    have hm3' : fputFourthFreq (x₀ : T) (ψ x₂ : T) = (x₂ : T) := by
      rw [fputFourthFreq_def, hm1', hm1, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
        show x₀ + (fputBranchGt x₀ x₂ + 2 * Real.pi) - ψ x₂ = x₂ + 2 * Real.pi by
          dsimp [ψ]; ring, QuotientAddGroup.mk_add]; simp [AddCircle.coe_period]
    have hjac : |ψ' x₂| / Real.sqrt (fputDenominatorPlus (x₀ : T) (ψ x₂ : T)) =
        1 / Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) :=
      (div_eq_div_iff (Real.sqrt_pos.mpr (fputDenominatorPlus_pos _ _)).ne'
        (Real.sqrt_pos.mpr (fputDenominatorPlus_pos _ _)).ne').mpr (by rw [one_mul, hjac_raw])
    rw [smul_eq_mul, fputK2Kernel_def]; dsimp only; rw [hm1', hm3', hm3]
    calc _ = fputDispersion (x₀ : T) * fputDispersion (fputResonantMap (x₀ : T) (x₂ : T)) *
          fputDispersion (x₂ : T) * fputDispersion (ψ x₂ : T) *
          (|ψ' x₂| / Real.sqrt (fputDenominatorPlus (x₀ : T) (ψ x₂ : T))) *
          (f (fputResonantMap (x₀ : T) (x₂ : T)) * f (x₂ : T)) * g (ψ x₂ : T) := by ring
      _ = _ := by rw [hjac]; dsimp only [fputWeight]; rw [hm3]; ring
  have hG_img : IntegrableOn (fun y : ℝ ↦ fputK2Kernel β γ (x₀ : T) (y : T) * g (y : T))
      (ψ '' Ioo 0 x₀) volume := by rwa [hψ_img]
  refine ⟨((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hinv x₂ hx₂).2.2.2.1) hψ_inj
    (fun y ↦ fputK2Kernel β γ (x₀ : T) (y : T) * g (y : T))).mp hG_img).congr_fun
    hpt measurableSet_Ioo, ?_⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hinv x₂ hx₂).2.2.2.1) hψ_inj
    (fun y ↦ fputK2Kernel β γ (x₀ : T) (y : T) * g (y : T))
  rw [hψ_img] at hcov; rw [hcov, ← setIntegral_congr_fun measurableSet_Ioo hpt]

/-- Fixed-$\xi_0$ involution symmetry giving the $2 K_2$ term in $L = -A - K_1 + 2K_2$. -/
theorem fputK2_swap_symm {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Integrable g brillouinMeasure)
    {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) :
    let ξ₁ := fun ξ₂ ↦ fputResonantMap ξ₀ ξ₂; let ξ₃ := fun ξ₂ ↦ fputFourthFreq ξ₀ ξ₂
    let f := rayleighJeans fputDispersion β γ
    Integrable (fun ξ₂ ↦ (fputDispersion ξ₀ * fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (ξ₃ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (f (ξ₁ ξ₂) * f ξ₂) * g (ξ₃ ξ₂)) brillouinMeasure ∧
      ∫ ξ₂, (fputDispersion ξ₀ * fputDispersion (ξ₁ ξ₂) * fputDispersion ξ₂ *
            fputDispersion (ξ₃ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (f (ξ₁ ξ₂) * f ξ₂) * g (ξ₃ ξ₂) ∂brillouinMeasure =
        fputLinearizedK2 β γ g ξ₀ := by
  intro ξ₁ ξ₃ f
  set x₀ := toIcoTwoPi ξ₀; set y₀ := 2 * Real.pi - x₀
  have hx₀_pos : 0 < x₀ := (toIcoTwoPi_pos_iff ξ₀).mpr h₀
  have hx₀_lt : x₀ < 2 * Real.pi := toIcoTwoPi_lt_two_pi ξ₀
  have hcoe_x₀ : (x₀ : T) = ξ₀ := coe_toIcoTwoPi ξ₀
  have hcoe_y₀ : (y₀ : T) = -ξ₀ := by
    rw [← hcoe_x₀, QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
  set gneg : T → ℝ := fun ξ ↦ g (-ξ)
  have hemb_sub : MeasurableEmbedding (fun x : ℝ ↦ 2 * Real.pi - x) :=
    (MeasurableEquiv.subLeft (2 * Real.pi)).measurableEmbedding
  have hgneg_int : Integrable gneg brillouinMeasure := by
    refine integrable_of_integrableOn_coe_Ioo ?_
    have hmp0 := mp_two_pi_sub (a := 0) (b := 2 * Real.pi)
    rw [sub_self, sub_zero] at hmp0
    exact IntegrableOn.congr_fun ((hmp0.integrable_comp_emb hemb_sub).mpr
      (measurePreserving_coe_Ioo.integrable_comp_of_integrable hg))
      (fun x _ ↦ by simp [gneg, QuotientAddGroup.mk_sub, AddCircle.coe_period]) measurableSet_Ioo
  have hlt := fputK2_swap_symm_Ioo_lt hpos hg hx₀_pos hx₀_lt
  have hgt_y := fputK2_swap_symm_Ioo_lt hpos hgneg_int (x₀ := y₀) (by linarith) (by linarith)
  rw [hcoe_x₀] at hlt; rw [hcoe_y₀] at hgt_y
  set H : T → ℝ := fun ξ₂ ↦ fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂) *
    g (fputFourthFreq ξ₀ ξ₂)
  set Hneg : T → ℝ := fun ξ₂ ↦ fputWeight (-ξ₀) ξ₂ * (f (fputResonantMap (-ξ₀) ξ₂) * f ξ₂) *
    gneg (fputFourthFreq (-ξ₀) ξ₂)
  have href_H : ∀ x₂ ∈ Ioo x₀ (2 * Real.pi), H (x₂ : T) = Hneg ((2 * Real.pi - x₂ : ℝ) : T) := by
    intro x₂ hx₂
    have hx₂_ne : (x₂ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨(hx₀_pos.trans hx₂.1).le, hx₂.2⟩]
      exact hx₀_pos.trans hx₂.1
    have hcoe_r : ((2 * Real.pi - x₂ : ℝ) : T) = -(x₂ : T) := by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
    dsimp only [H, Hneg, gneg]
    rw [hcoe_r, fputWeight_neg, fputResonantMap_neg h₀ hx₂_ne, fputFourthFreq_neg h₀ hx₂_ne,
      show f (-fputResonantMap ξ₀ (x₂ : T)) = f (fputResonantMap ξ₀ (x₂ : T)) from
        rayleighJeans_fput_neg _ _ _,
      show f (-(x₂ : T)) = f (x₂ : T) from rayleighJeans_fput_neg _ _ _, neg_neg]
  have href_K2 : ∀ x₂ ∈ Ioo x₀ (2 * Real.pi),
      fputK2Kernel β γ ξ₀ (x₂ : T) * g (x₂ : T) =
        fputK2Kernel β γ (-ξ₀) ((2 * Real.pi - x₂ : ℝ) : T) *
          gneg ((2 * Real.pi - x₂ : ℝ) : T) := fun x₂ _ ↦ by
    dsimp only [gneg]
    rw [show ((2 * Real.pi - x₂ : ℝ) : T) = -(x₂ : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub], fputK2Kernel_neg, neg_neg]
  have hmp_sub := mp_two_pi_sub (a := x₀) (b := 2 * Real.pi)
  rw [sub_self] at hmp_sub
  have hgt_int : IntegrableOn (fun x₂ : ℝ ↦ H (x₂ : T)) (Ioo x₀ (2 * Real.pi)) volume :=
    IntegrableOn.congr_fun ((hmp_sub.integrable_comp_emb hemb_sub).mpr hgt_y.1)
      (fun x₂ hx₂ ↦ (href_H x₂ hx₂).symm) measurableSet_Ioo
  have hsplit : (Ioo 0 (2 * Real.pi) : Set ℝ) =ᵐ[volume] Ioo 0 x₀ ∪ Ioo x₀ (2 * Real.pi) := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_) (Real.volume_singleton (a := x₀))
      rcases lt_trichotomy x x₀ with hl | rfl | hg
      · exact absurd (Or.inl ⟨h1, hl⟩) hnot
      · rfl
      · exact absurd (Or.inr ⟨hg, h2⟩) hnot
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact absurd ⟨h1, h2.trans hx₀_lt⟩ hnot; exact absurd ⟨hx₀_pos.trans h1, h2⟩ hnot]
  have hdisj : Disjoint (Ioo 0 x₀) (Ioo x₀ (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  change Integrable H brillouinMeasure ∧ ∫ ξ₂, H ξ₂ ∂brillouinMeasure = fputLinearizedK2 β γ g ξ₀
  refine ⟨integrable_of_integrableOn_coe_Ioo
    ((integrableOn_union.mpr ⟨hlt.1, hgt_int⟩).congr_set_ae hsplit), ?_⟩
  have hgt_eq : ∫ x₂ in Ioo x₀ (2 * Real.pi), H (x₂ : T) =
      ∫ x₂ in Ioo x₀ (2 * Real.pi), fputK2Kernel β γ ξ₀ (x₂ : T) * g (x₂ : T) := by
    rw [setIntegral_congr_fun measurableSet_Ioo href_H,
      setIntegral_congr_fun measurableSet_Ioo href_K2]
    have h1 := hmp_sub.integral_comp hemb_sub (fun y : ℝ ↦ Hneg (y : T))
    have h2 := hmp_sub.integral_comp hemb_sub
      (fun y : ℝ ↦ fputK2Kernel β γ (-ξ₀) (y : T) * gneg (y : T))
    change ∫ x in Ioo x₀ (2 * Real.pi), (fun y : ℝ ↦ Hneg (y : T)) (2 * Real.pi - x) =
      ∫ x in Ioo x₀ (2 * Real.pi),
        (fun y : ℝ ↦ fputK2Kernel β γ (-ξ₀) (y : T) * gneg (y : T)) (2 * Real.pi - x)
    rw [h1, h2]; exact hgt_y.2
  have hK2_int : IntegrableOn (fun x₂ : ℝ ↦ fputK2Kernel β γ ξ₀ (x₂ : T) * g (x₂ : T))
      (Ioo 0 (2 * Real.pi)) volume :=
    measurePreserving_coe_Ioo.integrable_comp_of_integrable (integrable_fputK2Kernel_mul hpos hg ξ₀)
  rw [integral_brillouinMeasure_eq_intervalIntegral H 0, zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set hsplit, setIntegral_union hdisj measurableSet_Ioo hlt.1 hgt_int,
    hlt.2, hgt_eq, ← setIntegral_union hdisj measurableSet_Ioo
      (hK2_int.mono_set (Ioo_subset_Ioo_right hx₀_lt.le))
      (hK2_int.mono_set (Ioo_subset_Ioo_left hx₀_pos.le)),
    ← setIntegral_congr_set hsplit, fputLinearizedK2_def,
    integral_brillouinMeasure_eq_intervalIntegral _ 0, zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Pointwise decomposition $L g = -A g - K_1 g + 2 K_2 g$ at any $\xi_0 \ne 0$ when the $K_1$
integrand is integrable. -/
theorem fputLinearizedOp_eq_neg_mult_add_K_of_integrable {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g brillouinMeasure) {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0)
    (hk1 : Integrable (fun ξ₂ ↦ (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
          fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) *
        g (fputResonantMap ξ₀ ξ₂)) brillouinMeasure) :
    fputLinearizedOp β γ g ξ₀ =
      -fputLinearizedMultOp β γ g ξ₀ + fputLinearizedK β γ g ξ₀ := by
  set f := rayleighJeans fputDispersion β γ
  obtain ⟨_, Cf, hcf, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hb 0).1).trans_le (hb 0).2
  have hf_c := rayleighJeans_fput_continuous hpos
  set T0 : T → ℝ := fun ξ₂ ↦ -(fputWeight ξ₀ ξ₂ *
    (f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) / f ξ₀ * g ξ₀)
  set T1 : T → ℝ := fun ξ₂ ↦ fputWeight ξ₀ ξ₂ * (f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) *
    g (fputResonantMap ξ₀ ξ₂)
  set T2 : T → ℝ := fun ξ₂ ↦ fputK2Kernel β γ ξ₀ ξ₂ * g ξ₂
  set T3 : T → ℝ := fun ξ₂ ↦ fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂) *
    g (fputFourthFreq ξ₀ ξ₂)
  have hT0_int : Integrable T0 brillouinMeasure := by
    have hm1 := measurable_fputWeight_uncurry.comp
      ((measurable_const (a := ξ₀)).prodMk measurable_id)
    have hm2 := (hf_c.measurable.comp (measurable_fputResonantMap_uncurry.comp
      ((measurable_const (a := ξ₀)).prodMk measurable_id))).mul hf_c.measurable
    have hm3 := hf_c.measurable.comp (measurable_fputFourthFreq_uncurry.comp
      ((measurable_const (a := ξ₀)).prodMk measurable_id))
    have hm : Measurable T0 := (((hm1.mul (hm2.mul hm3)).div_const _).mul_const _).neg
    refine (integrable_const (Cf ^ 3 / f ξ₀ * |g ξ₀| + 1)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ ↦ ?_)
    have hnn : ∀ x, 0 ≤ f x := fun x ↦ (rayleighJeans_fput_pos hpos x).le
    have hprod_nn : 0 ≤ f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂) :=
      mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)
    rw [Real.norm_eq_abs]; dsimp only [T0]; rw [abs_neg, abs_mul, abs_div,
      abs_of_nonneg (mul_nonneg (fputWeight_nonneg _ _) hprod_nn),
      abs_of_pos (rayleighJeans_fput_pos hpos ξ₀)]
    have hnum : fputWeight ξ₀ ξ₂ *
        (f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂)) ≤ Cf ^ 3 :=
      (mul_le_mul (fputWeight_le_one _ _) ((mul_le_mul (mul_le_mul (hb _).2 (hb ξ₂).2 (hnn ξ₂)
        hCf0.le) (hb _).2 (hnn _) (mul_nonneg hCf0.le hCf0.le)).trans_eq (by ring))
        hprod_nn zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (hnn ξ₀)) (abs_nonneg _)
      ).trans (by linarith)
  have hk1' : Integrable T1 brillouinMeasure := hk1
  have hk2 : Integrable T2 brillouinMeasure := integrable_fputK2Kernel_mul hpos hg ξ₀
  have hswap := fputK2_swap_symm hpos hg h₀
  change Integrable T3 brillouinMeasure ∧ ∫ ξ₂, T3 ξ₂ ∂brillouinMeasure =
    fputLinearizedK2 β γ g ξ₀ at hswap
  have heq_sum : (fun ξ₂ ↦ fputLinearizedIntegrand β γ g ξ₀ ξ₂) =
      fun ξ₂ ↦ (T0 ξ₂ - T1 ξ₂) + (T2 ξ₂ + T3 ξ₂) := by
    ext ξ₂; dsimp only [T0, T1, T2, T3]
    rw [fputLinearizedIntegrand_def, fputK2Kernel_def]; dsimp only [fputWeight, f]
    have hfn0 := (rayleighJeans_fput_pos hpos ξ₀).ne'
    have hfn1 := (rayleighJeans_fput_pos hpos (fputResonantMap ξ₀ ξ₂)).ne'
    have hfn2 := (rayleighJeans_fput_pos hpos ξ₂).ne'
    have hfn3 := (rayleighJeans_fput_pos hpos (fputFourthFreq ξ₀ ξ₂)).ne'
    field_simp [hfn0, hfn1, hfn2, hfn3]; ring
  have h01 : Integrable (fun ξ₂ ↦ T0 ξ₂ - T1 ξ₂) brillouinMeasure := hT0_int.sub hk1'
  have h23 : Integrable (fun ξ₂ ↦ T2 ξ₂ + T3 ξ₂) brillouinMeasure := hk2.add hswap.1
  rw [fputLinearizedOp_def, heq_sum, integral_add h01 h23,
    integral_sub hT0_int hk1', integral_add hk2 hswap.1, hswap.2]
  have hT0 : ∫ ξ₂, T0 ξ₂ ∂brillouinMeasure = -fputLinearizedMultOp β γ g ξ₀ := by
    rw [show (fun ξ₂ ↦ T0 ξ₂) = fun ξ₂ ↦
        (fputWeight ξ₀ ξ₂ * (f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂))) *
          (-(g ξ₀ / f ξ₀)) from funext fun ξ₂ ↦ by dsimp [T0]; ring,
      integral_mul_const, fputLinearizedMultOp_apply, fputCollisionFreq_eq_weight_integral]
    dsimp only [f]; ring
  rw [hT0, show ∫ ξ₂, T2 ξ₂ ∂brillouinMeasure = fputLinearizedK2 β γ g ξ₀ from
      (fputLinearizedK2_def β γ g ξ₀).symm,
    show ∫ ξ₂, T1 ξ₂ ∂brillouinMeasure = fputLinearizedK1 β γ g ξ₀ from
      (fputLinearizedK1_def β γ g ξ₀).symm, fputLinearizedK_apply]
  ring

/-- Pointwise decomposition $L g = -A g - K_1 g + 2 K_2 g$ at every $\xi_0 \ne 0$ for measurable
bounded perturbations. -/
theorem fputLinearizedOp_eq_neg_mult_add_K_of_bdd {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hgm : Measurable g) {C : ℝ} (hgb : ∀ ξ, |g ξ| ≤ C)
    {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) :
    fputLinearizedOp β γ g ξ₀ =
      -fputLinearizedMultOp β γ g ξ₀ + fputLinearizedK β γ g ξ₀ := by
  obtain ⟨_, Cf, hcf, _, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hb 0).1).trans_le (hb 0).2
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  refine fputLinearizedOp_eq_neg_mult_add_K_of_integrable hpos ((integrable_const C).mono'
    hgm.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact hgb ξ)) h₀ ?_
  have hm : Measurable (fun ξ₂ ↦ fputWeight ξ₀ ξ₂ *
      (rayleighJeans fputDispersion β γ ξ₂ *
        rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) *
      g (fputResonantMap ξ₀ ξ₂)) :=
    ((measurable_fputWeight_uncurry.comp ((measurable_const (a := ξ₀)).prodMk measurable_id)).mul
      (hf_m.mul (hf_m.comp (measurable_fputFourthFreq_uncurry.comp
        ((measurable_const (a := ξ₀)).prodMk measurable_id))))).mul
      (hgm.comp (measurable_fputResonantMap_uncurry.comp
        ((measurable_const (a := ξ₀)).prodMk measurable_id)))
  refine (integrable_const (Cf ^ 2 * C)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ξ₂ ↦ ?_)
  have hnn := fun x ↦ (rayleighJeans_fput_pos hpos x).le
  change |fputWeight ξ₀ ξ₂ * _ * _| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (fputWeight_nonneg _ _),
    abs_of_nonneg (mul_nonneg (hnn _) (hnn _))]
  exact mul_le_mul ((mul_le_mul (fputWeight_le_one _ _) (mul_le_mul (hb _).2 (hb _).2 (hnn _)
    hCf0.le) (mul_nonneg (hnn _) (hnn _)) zero_le_one).trans_eq (by ring)) (hgb _) (abs_nonneg _)
    (by positivity)

end PointwiseOperator

end Papers.arxiv_2606_01358

end
end
