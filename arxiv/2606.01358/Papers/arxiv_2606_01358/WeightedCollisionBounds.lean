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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Papers.arxiv_2606_01358.CollisionalInvariants

/-!
# Weighted $L^\infty$ Spaces and Boundedness of the Kinetic FPUT Collision Operator

Formalizes the weighted $L^\infty$ function spaces and trilinear/cubic collision estimates from
Sections 8.1 and 8.2 of Pierre Germain, Joonhyun La, and Angeliki Menegaki,
*A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean
axioms:

* Weighted $L^\infty$ spaces $\omega^\alpha L^\infty(\mathbb{T})$ (`weightedLinftyENorm`,
  `weightedLinftyNorm`, `MemWeightedLinfty`) and their isometric identification
  (`weightedLpLift`, `fromWeightedLp`) with `Lp ℝ ⊤ brillouinMeasure`.
* Boundedness and local cubic Lipschitz continuity of `PhononBoltzmann.fputCollisionOp` and its
  polarized trilinear form `fputCollisionTrilinear` on $\omega^\alpha L^\infty(\mathbb{T})$ for all
  $\alpha > -5/4$ (Lemma 8.1, `fputCollisionOp_bounded_weightedLinfty`,
  `fputCollisionOp_lipschitz_weightedLinfty`), together with optimality of the Section 8.2 majorant
  kernel $Q_\alpha$ at $\alpha \le -5/4$
  (`fputMajorantKernel_not_integrable_of_le_neg_five_fourths`).

## Source correspondence

`arXiv:2606.01358v1`, Section 8.1 (`\label{thmlwp}`, lines 2493–2495) and Section 8.2
(`\label{section_lwp}`, lines 2552–2688).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosLWP : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Weighted $L^\infty$ Space $\omega^\alpha L^\infty(\mathbb{T})$ and `Lp` Lift -/

section WeightedLinfty

/-- The acoustic origin `{0}` has measure zero under `PhononBoltzmann.brillouinMeasure`. -/
theorem brillouinMeasure_singleton_zero :
    brillouinMeasure ({0} : Set (AddCircle (2 * Real.pi))) = 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton 0),
    lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans lintegral_zero
  have hne : (x : AddCircle (2 * Real.pi)) ≠ 0 := by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx.1.le, hx.2⟩]; exact hx.1
  simp [hne]

/-- Almost every wavenumber on `AddCircle (2 * Real.pi)` is nonzero. -/
theorem ae_ne_zero_brillouinMeasure :
    ∀ᵐ ξ : AddCircle (2 * Real.pi) ∂brillouinMeasure, ξ ≠ 0 := by
  rw [ae_iff, show {ξ : AddCircle (2 * Real.pi) | ¬ξ ≠ 0} = {0} by ext ξ; simp]
  exact brillouinMeasure_singleton_zero

/-- `PhononBoltzmann.fputDispersion` is strictly positive `brillouinMeasure`-almost everywhere. -/
theorem ae_fputDispersion_pos : ∀ᵐ ξ ∂brillouinMeasure, 0 < fputDispersion ξ :=
  ae_ne_zero_brillouinMeasure.mono fun ξ hξ ↦ (fputDispersion_pos_iff ξ).2 hξ

/-- Extended norm $\|\omega^{-\alpha} f\|_{L^\infty(\mathbb{T})}$ on $\omega^\alpha L^\infty$. -/
def weightedLinftyENorm (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) ⊤ brillouinMeasure
theorem weightedLinftyENorm_def (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    weightedLinftyENorm α f =
      eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) ⊤ brillouinMeasure := by rfl
@[simp, grind =] theorem weightedLinftyENorm_zero (α : ℝ) : weightedLinftyENorm α 0 = 0 := by
  simp [weightedLinftyENorm]
@[simp, grind =] theorem weightedLinftyENorm_zero_left (f : AddCircle (2 * Real.pi) → ℝ) :
    weightedLinftyENorm 0 f = eLpNorm f ⊤ brillouinMeasure := by simp [weightedLinftyENorm]
@[simp, grind =] theorem weightedLinftyENorm_neg_fun (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    weightedLinftyENorm α (-f) = weightedLinftyENorm α f := by
  rw [weightedLinftyENorm_def, weightedLinftyENorm_def,
    show (fun ξ ↦ fputDispersion ξ ^ (-α) * (-f) ξ) = -(fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ)
      by ext ξ; simp, eLpNorm_neg]

/-- Real-valued norm $\|\omega^{-\alpha} f\|_{L^\infty(\mathbb{T})}$ on $\omega^\alpha L^\infty$. -/
def weightedLinftyNorm (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) : ℝ :=
  (weightedLinftyENorm α f).toReal
theorem weightedLinftyNorm_def (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    weightedLinftyNorm α f = (weightedLinftyENorm α f).toReal := by rfl
@[simp, grind =] theorem weightedLinftyNorm_zero (α : ℝ) : weightedLinftyNorm α 0 = 0 := by
  simp [weightedLinftyNorm]
theorem weightedLinftyNorm_nonneg (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    0 ≤ weightedLinftyNorm α f := ENNReal.toReal_nonneg
@[simp, grind =] theorem weightedLinftyNorm_neg_fun (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    weightedLinftyNorm α (-f) = weightedLinftyNorm α f := by simp [weightedLinftyNorm]

/-- Membership predicate for the weighted space $\omega^\alpha L^\infty(\mathbb{T})$. -/
def MemWeightedLinfty (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) : Prop :=
  AEStronglyMeasurable f brillouinMeasure ∧ weightedLinftyENorm α f < ⊤
theorem memWeightedLinfty_def (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    MemWeightedLinfty α f =
      (AEStronglyMeasurable f brillouinMeasure ∧ weightedLinftyENorm α f < ⊤) := by rfl
@[simp, grind =] theorem memWeightedLinfty_iff (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    MemWeightedLinfty α f ↔
      AEStronglyMeasurable f brillouinMeasure ∧ weightedLinftyENorm α f < ⊤ := Iff.rfl

private lemma aestronglyMeasurable_weight_mul_iff (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    AEStronglyMeasurable (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) brillouinMeasure ↔
      AEStronglyMeasurable f brillouinMeasure :=
  ⟨fun hw ↦ ((measurable_fputDispersion.pow_const α).aestronglyMeasurable.mul hw).congr
      (ae_fputDispersion_pos.mono fun ξ hpos ↦ by
        simp only [Pi.mul_apply]
        rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]),
    fun hf ↦ (measurable_fputDispersion.pow_const (-α)).aestronglyMeasurable.mul hf⟩

/-- `MemWeightedLinfty α f` is equivalent to `MemLp (fun ξ ↦ ω(ξ)^(-α) * f ξ) ⊤ brillouinMeasure`.
-/
theorem memWeightedLinfty_iff_memLp (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    MemWeightedLinfty α f ↔
      MemLp (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) ⊤ brillouinMeasure :=
  ⟨fun h ↦ h.2, fun hm ↦ ⟨(aestronglyMeasurable_weight_mul_iff α f).1 hm.aestronglyMeasurable, hm⟩⟩

theorem weightedLinftyENorm_congr_ae {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hfg : f =ᵐ[brillouinMeasure] g) : weightedLinftyENorm α f = weightedLinftyENorm α g :=
  eLpNorm_congr_ae (hfg.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (-α) * ·) hξ)
theorem weightedLinftyNorm_congr_ae {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hfg : f =ᵐ[brillouinMeasure] g) : weightedLinftyNorm α f = weightedLinftyNorm α g := by
  rw [weightedLinftyNorm_def, weightedLinftyNorm_def, weightedLinftyENorm_congr_ae hfg]
theorem MemWeightedLinfty.congr_ae {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hfg : f =ᵐ[brillouinMeasure] g) : MemWeightedLinfty α g :=
  ⟨hf.1.congr hfg, (weightedLinftyENorm_congr_ae hfg).symm ▸ hf.2⟩

/-- Monotonicity of `weightedLinftyENorm` in the weight exponent ($\alpha_1 \le \alpha_2$). -/
theorem weightedLinftyENorm_mono_exponent {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (f : AddCircle (2 * Real.pi) → ℝ) : weightedLinftyENorm α₁ f ≤ weightedLinftyENorm α₂ f := by
  by_cases hf : AEStronglyMeasurable f brillouinMeasure
  · refine eLpNorm_mono_eNorm_ae ((aestronglyMeasurable_weight_mul_iff α₁ f).2 hf)
      (ae_fputDispersion_pos.mono fun ξ hpos ↦ ?_)
    simp only [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos.le _)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge hpos (fputDispersion_le_one ξ) (by linarith))) zero_le
  · rw [weightedLinftyENorm_def, weightedLinftyENorm_def, eLpNorm_of_not_aestronglyMeasurable
      (fun h ↦ hf ((aestronglyMeasurable_weight_mul_iff α₂ f).1 h))]; exact le_top

theorem MemWeightedLinfty.mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α₂ f) : MemWeightedLinfty α₁ f :=
  ⟨hf.1, (weightedLinftyENorm_mono_exponent hα f).trans_lt hf.2⟩
theorem weightedLinftyNorm_mono_exponent {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty α₂ f) :
    weightedLinftyNorm α₁ f ≤ weightedLinftyNorm α₂ f :=
  ENNReal.toReal_mono hf.2.ne (weightedLinftyENorm_mono_exponent hα f)
theorem MemWeightedLinfty.memLp_top_of_nonneg {α : ℝ} (hα : 0 ≤ α)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty α f) :
    MemLp f ⊤ brillouinMeasure := by simpa [MemLp] using (hf.mono hα).2
theorem ofReal_weightedLinftyNorm {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) :
    ENNReal.ofReal (weightedLinftyNorm α f) = weightedLinftyENorm α f :=
  ENNReal.ofReal_toReal hf.2.ne
theorem memWeightedLinfty_zero (α : ℝ) : MemWeightedLinfty α 0 :=
  ⟨aestronglyMeasurable_const, by simp⟩
theorem MemWeightedLinfty.neg {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) : MemWeightedLinfty α (-f) := ⟨hf.1.neg, by simpa using hf.2⟩
theorem MemWeightedLinfty.add {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) : MemWeightedLinfty α (f + g) := by
  rw [memWeightedLinfty_iff_memLp] at hf hg ⊢; convert hf.add hg using 1; ext ξ; exact mul_add _ _ _
theorem MemWeightedLinfty.sub {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) : MemWeightedLinfty α (f - g) := by
  rw [memWeightedLinfty_iff_memLp] at hf hg ⊢; convert hf.sub hg using 1; ext ξ; exact mul_sub _ _ _
theorem MemWeightedLinfty.const_smul {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (c : ℝ) : MemWeightedLinfty α (c • f) := by
  rw [memWeightedLinfty_iff_memLp] at hf ⊢
  convert hf.const_smul c using 1; ext ξ; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Triangle inequality for `weightedLinftyNorm`. -/
theorem weightedLinftyNorm_add_le {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) :
    weightedLinftyNorm α (f + g) ≤ weightedLinftyNorm α f + weightedLinftyNorm α g := by
  have hle : weightedLinftyENorm α (f + g) ≤ weightedLinftyENorm α f + weightedLinftyENorm α g := by
    rw [weightedLinftyENorm_def, weightedLinftyENorm_def, weightedLinftyENorm_def,
      show (fun ξ ↦ fputDispersion ξ ^ (-α) * (f + g) ξ) =
          (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) + (fun ξ ↦ fputDispersion ξ ^ (-α) * g ξ)
        by ext ξ; exact mul_add _ _ _]
    exact eLpNorm_add_le le_top
  rw [weightedLinftyNorm_def, weightedLinftyNorm_def, weightedLinftyNorm_def,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩).ne hle

/-- Almost-everywhere bound $|f(\xi)| \le \|\omega^{-\alpha} f\|_{L^\infty} \omega(\xi)^\alpha$. -/
theorem ae_abs_le_weightedLinftyNorm_mul_rpow {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) :
    ∀ᵐ ξ ∂brillouinMeasure, |f ξ| ≤ weightedLinftyNorm α f * fputDispersion ξ ^ α := by
  filter_upwards [ae_le_eLpNormEssSup (f := fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ)
    (μ := brillouinMeasure), ae_fputDispersion_pos] with ξ hξ hpos
  have hle_e : ‖fputDispersion ξ ^ (-α) * f ξ‖ₑ ≤ weightedLinftyENorm α f :=
    hξ.trans eLpNormEssSup_le_eLpNorm_top
  rw [← ofReal_weightedLinftyNorm hf, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (weightedLinftyNorm_nonneg α f), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hle_e
  calc |f ξ| = fputDispersion ξ ^ α * (fputDispersion ξ ^ (-α) * |f ξ|) := by
        rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ weightedLinftyNorm α f * fputDispersion ξ ^ α :=
        (mul_le_mul_of_nonneg_left hle_e (Real.rpow_nonneg hpos.le α)).trans_eq (mul_comm _ _)

/-- Criterion for `MemWeightedLinfty α f` and `weightedLinftyNorm α f ≤ C` from an a.e. bound. -/
theorem weightedLinftyNorm_le_of_ae_bound {α C : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : AEStronglyMeasurable f brillouinMeasure) (hC : 0 ≤ C)
    (hb : ∀ᵐ ξ ∂brillouinMeasure, |f ξ| ≤ C * fputDispersion ξ ^ α) :
    MemWeightedLinfty α f ∧ weightedLinftyNorm α f ≤ C := by
  have h_ae : ∀ᵐ ξ ∂brillouinMeasure, ‖fputDispersion ξ ^ (-α) * f ξ‖ ≤ C := by
    filter_upwards [hb, ae_fputDispersion_pos] with ξ hξ hpos
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc fputDispersion ξ ^ (-α) * |f ξ| ≤ fputDispersion ξ ^ (-α) * (C * fputDispersion ξ ^ α) :=
          mul_le_mul_of_nonneg_left hξ (Real.rpow_nonneg hpos.le _)
      _ = C := by rw [mul_left_comm, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
  have he : weightedLinftyENorm α f ≤ ENNReal.ofReal C :=
    (eLpNorm_le_of_ae_bound ((aestronglyMeasurable_weight_mul_iff α f).2 hf) h_ae).trans_eq
      (by simp)
  exact ⟨⟨hf, he.trans_lt ENNReal.ofReal_lt_top⟩,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)⟩

/-- The weight profile $\omega^\alpha$ belongs to $\omega^\alpha L^\infty(\mathbb{T})$ with norm 1.
-/
theorem memWeightedLinfty_fputDispersion_rpow (α : ℝ) :
    MemWeightedLinfty α (fun ξ ↦ fputDispersion ξ ^ α) ∧
      weightedLinftyNorm α (fun ξ ↦ fputDispersion ξ ^ α) = 1 := by
  have hae : (fun ξ ↦ fputDispersion ξ ^ (-α) * fputDispersion ξ ^ α) =ᵐ[brillouinMeasure]
      (fun _ ↦ (1 : ℝ)) := ae_fputDispersion_pos.mono fun ξ hpos ↦ by
    dsimp only; rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  have hne : brillouinMeasure ≠ 0 := fun h0 ↦
    (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' (h0 ▸ brillouinMeasure_univ).symm
  have he : weightedLinftyENorm α (fun ξ ↦ fputDispersion ξ ^ α) = 1 := by
    rw [weightedLinftyENorm_def, eLpNorm_congr_ae hae,
      eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hne]; simp
  exact ⟨⟨(measurable_fputDispersion.pow_const α).aestronglyMeasurable, he ▸ ENNReal.one_lt_top⟩,
    by rw [weightedLinftyNorm_def, he, ENNReal.toReal_one]⟩

/-- Isometric lift from $\omega^\alpha L^\infty(\mathbb{T})$ to `Lp ℝ ⊤ brillouinMeasure`. -/
def weightedLpLift (α : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) : Lp ℝ ⊤ brillouinMeasure := by
  classical
  exact if hf : MemLp (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) ⊤ brillouinMeasure then
    hf.toLp (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) else 0

theorem weightedLpLift_of_mem {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) : weightedLpLift α f =
      ((memWeightedLinfty_iff_memLp α f).1 hf).toLp (fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ) := by
  dsimp only [weightedLpLift]; rw [dite_eq_left ((memWeightedLinfty_iff_memLp α f).1 hf)]
theorem coeFn_weightedLpLift {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) : (weightedLpLift α f : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[brillouinMeasure] fun ξ ↦ fputDispersion ξ ^ (-α) * f ξ :=
  weightedLpLift_of_mem hf ▸ MemLp.coeFn_toLp ((memWeightedLinfty_iff_memLp α f).1 hf)
theorem norm_weightedLpLift {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) : ‖weightedLpLift α f‖ = weightedLinftyNorm α f := by
  rw [weightedLpLift_of_mem hf, Lp.norm_toLp]; rfl
@[simp] theorem weightedLpLift_zero (α : ℝ) : weightedLpLift α 0 = 0 := by
  ext1; filter_upwards [coeFn_weightedLpLift (memWeightedLinfty_zero α),
    Lp.coeFn_zero ℝ ⊤ brillouinMeasure] with ξ h1 h2; rw [h1, h2]; simp
theorem weightedLpLift_congr_ae {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hfg : f =ᵐ[brillouinMeasure] g) :
    weightedLpLift α f = weightedLpLift α g := by
  ext1; filter_upwards [coeFn_weightedLpLift hf, hfg,
    coeFn_weightedLpLift (hf.congr_ae hfg)] with ξ h1 h2 h3; rw [h1, h2, ← h3]
theorem weightedLpLift_add {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) :
    weightedLpLift α (f + g) = weightedLpLift α f + weightedLpLift α g := by
  ext1; filter_upwards [coeFn_weightedLpLift (hf.add hg), coeFn_weightedLpLift hf,
    coeFn_weightedLpLift hg, Lp.coeFn_add (weightedLpLift α f) (weightedLpLift α g)]
    with ξ hs h1 h2 ha; simp only [Pi.add_apply] at hs ha ⊢; rw [hs, ha, h1, h2, mul_add]
theorem weightedLpLift_sub {α : ℝ} {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) :
    weightedLpLift α (f - g) = weightedLpLift α f - weightedLpLift α g := by
  ext1; filter_upwards [coeFn_weightedLpLift (hf.sub hg), coeFn_weightedLpLift hf,
    coeFn_weightedLpLift hg, Lp.coeFn_sub (weightedLpLift α f) (weightedLpLift α g)]
    with ξ hd h1 h2 hs; simp only [Pi.sub_apply] at hd hs ⊢; rw [hd, hs, h1, h2, mul_sub]

/-- Inverse isometric map from `Lp ℝ ⊤ brillouinMeasure` to $\omega^\alpha L^\infty(\mathbb{T})$. -/
def fromWeightedLp (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  fputDispersion ξ ^ α * (u : AddCircle (2 * Real.pi) → ℝ) ξ
theorem fromWeightedLp_def (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) (ξ : AddCircle (2 * Real.pi)) :
    fromWeightedLp α u ξ = fputDispersion ξ ^ α * (u : AddCircle (2 * Real.pi) → ℝ) ξ := by rfl
theorem memWeightedLinfty_fromWeightedLp (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) :
    MemWeightedLinfty α (fromWeightedLp α u) := by
  rw [memWeightedLinfty_iff_memLp]
  refine (Lp.memLp u).ae_eq (ae_fputDispersion_pos.mono fun ξ hpos ↦ ?_)
  dsimp only; rw [fromWeightedLp_def, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel,
    Real.rpow_zero, one_mul]
@[simp] theorem weightedLpLift_fromWeightedLp (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) :
    weightedLpLift α (fromWeightedLp α u) = u := by
  ext1; filter_upwards [coeFn_weightedLpLift (memWeightedLinfty_fromWeightedLp α u),
    ae_fputDispersion_pos] with ξ hξ hpos
  rw [hξ, fromWeightedLp_def, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
    one_mul]
@[simp] theorem weightedLinftyNorm_fromWeightedLp (α : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) :
    weightedLinftyNorm α (fromWeightedLp α u) = ‖u‖ := by
  rw [← norm_weightedLpLift (memWeightedLinfty_fromWeightedLp α u), weightedLpLift_fromWeightedLp]
theorem fromWeightedLp_weightedLpLift {α : ℝ} {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) :
    fromWeightedLp α (weightedLpLift α f) =ᵐ[brillouinMeasure] f := by
  filter_upwards [coeFn_weightedLpLift hf, ae_fputDispersion_pos] with ξ hξ hpos
  rw [fromWeightedLp_def, hξ, ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero,
    one_mul]

end WeightedLinfty

/-! ### 2. Polarized Collision Operator, Lemma 8.1 ($\alpha > -5/4$), and Threshold Optimality -/

section CollisionBoundedness

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_left hb0 ha).trans hb

private lemma measurable_tan_real : Measurable Real.tan := by
  rw [funext Real.tan_eq_sin_div_cos]; fun_prop

private lemma measurable_fputResonantMap_uncurry :
    Measurable (Function.uncurry fputResonantMap) := by
  have hm_r : Measurable (Function.uncurry fputResonantReal) := by
    rw [show Function.uncurry fputResonantReal = fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2 + 2 * Real.arcsin
        (Real.tan (|q.2 - q.1| / 4) * Real.cos ((q.1 + q.2) / 4)) from
      funext fun ⟨_, _⟩ ↦ fputResonantReal_def _ _]
    exact (by fun_prop : Measurable fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2).add (measurable_const.mul
      (Real.continuous_arcsin.measurable.comp
        ((measurable_tan_real.comp (by fun_prop)).mul (by fun_prop))))
  rw [show Function.uncurry fputResonantMap = (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi))) ∘
      Function.uncurry fputResonantReal ∘ fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
        ↦ (toIcoTwoPi p.1, toIcoTwoPi p.2) from funext fun ⟨_, _⟩ ↦ fputResonantMap_def _ _]
  exact QuotientAddGroup.continuous_mk.measurable.comp (hm_r.comp
    ((measurable_toIcoTwoPi.comp measurable_fst).prodMk
      (measurable_toIcoTwoPi.comp measurable_snd)))

private lemma measurable_fputFourthFreq_uncurry :
    Measurable (Function.uncurry fputFourthFreq) := by
  rw [show Function.uncurry fputFourthFreq = fun p : AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) ↦ p.1 + fputResonantMap p.1 p.2 - p.2 from
    funext fun ⟨_, _⟩ ↦ fputFourthFreq_def _ _]
  exact (measurable_fst.add measurable_fputResonantMap_uncurry).sub measurable_snd

private lemma measurable_fputDenominatorPlus_uncurry :
    Measurable (Function.uncurry fputDenominatorPlus) := by
  have hm0 : Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      toIcoTwoPi p.1 / 2) := (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
  have hm2 : Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      toIcoTwoPi p.2 / 2) := (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
  rw [show Function.uncurry fputDenominatorPlus = fun p : AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
        4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
    funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
  fun_prop

private lemma ae_prod_resonant_map_notMem {N : Set (AddCircle (2 * Real.pi))}
    (hN : brillouinMeasure N = 0) (isFourth : Bool) :
    ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
      ∂(brillouinMeasure.prod brillouinMeasure),
      (if isFourth then fputFourthFreq p.1 p.2 else fputResonantMap p.1 p.2) ∉ N := by
  have hNot : ∀ᵐ ξ : AddCircle (2 * Real.pi) ∂brillouinMeasure, ξ ∉ N :=
    (ae_iff.mpr (by simpa using hN))
  cases isFourth
  · exact (quasiMeasurePreserving_fputResonantMap.ae hNot).mono fun _ h ↦ h
  · have hq4 : QuasiMeasurePreserving (Function.uncurry fputFourthFreq)
        (brillouinMeasure.prod brillouinMeasure) brillouinMeasure := by
      rw [show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
        funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2]
      exact quasiMeasurePreserving_fputResonantMap.comp
        Measure.measurePreserving_swap.quasiMeasurePreserving
    exact (hq4.ae hNot).mono fun _ h ↦ h

/-- Global upper bound $F^+(\xi_0, \xi_2) \le 4$ across the Brillouin torus. -/
theorem fputDenominatorPlus_le_four (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDenominatorPlus ξ₀ ξ₂ ≤ 4 := by
  rw [fputDenominatorPlus_eq_four_mul_cos_sq_sub]
  nlinarith [Real.cos_sq_le_one ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4),
    sq_nonneg (Real.sin ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4)),
    sq_nonneg (Real.cos ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4))]

/-- Exact resonant dispersion sum identity $\omega(\xi_1) + \omega(\xi_3) =
|\tan((x_2 - x_0)/4)| \sqrt{F^+(\xi_0, \xi_2)}$. -/
theorem fputDispersion_add_resonant_eq (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (fputResonantMap ξ₀ ξ₂) + fputDispersion (fputFourthFreq ξ₀ ξ₂) =
      |Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4)| *
        Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
  set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  set A := (x₂ - x₀) / 4; set B := (x₀ + x₂) / 4
  have hcA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [A]; linarith [toIcoTwoPi_nonneg ξ₂, toIcoTwoPi_lt_two_pi ξ₀],
     by dsimp only [A]; linarith [toIcoTwoPi_nonneg ξ₀, toIcoTwoPi_lt_two_pi ξ₂]⟩
  have hsub : fputDispersion (fputResonantMap ξ₀ ξ₂) - fputDispersion (fputFourthFreq ξ₀ ξ₂) =
      fputDispersion ξ₂ - fputDispersion ξ₀ := by
    linarith [fputResonantMap_energy_conservation ξ₀ ξ₂]
  have hdiff_trig : fputDispersion ξ₂ - fputDispersion ξ₀ = 2 * Real.sin A * Real.cos B := by
    rw [fputDispersion_eq_sin_half, fputDispersion_eq_sin_half,
      show toIcoTwoPi ξ₀ / 2 = B - A by dsimp only [A, B, x₀, x₂]; ring,
      show toIcoTwoPi ξ₂ / 2 = B + A by dsimp only [A, B, x₀, x₂]; ring,
      Real.sin_add, Real.sin_sub]; ring
  have hcos_trig : Real.cos (x₀ / 2) + Real.cos (x₂ / 2) = 2 * Real.cos B * Real.cos A := by
    rw [show x₀ / 2 = B - A by dsimp only [A, B]; ring,
      show x₂ / 2 = B + A by dsimp only [A, B]; ring, Real.cos_sub, Real.cos_add]; ring
  have hsq : (fputDispersion (fputResonantMap ξ₀ ξ₂) + fputDispersion (fputFourthFreq ξ₀ ξ₂)) ^ 2 =
      (|Real.tan A| * Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) ^ 2 := by
    rw [show (fputDispersion (fputResonantMap ξ₀ ξ₂) + fputDispersion (fputFourthFreq ξ₀ ξ₂)) ^ 2 =
        (fputDispersion ξ₂ - fputDispersion ξ₀) ^ 2 +
          4 * (Real.tan A ^ 2 * (fputDispersion ξ₀ * fputDispersion ξ₂)) by
        rw [← hsub, ← fputDispersion_mul_resonant_eq ξ₀ ξ₂]; ring,
      mul_pow, sq_abs, Real.sq_sqrt (fputDenominatorPlus_pos ξ₀ ξ₂).le,
      hdiff_trig, fputDenominatorPlus_def, fputDispersion_eq_sin_half, fputDispersion_eq_sin_half]
    change (2 * Real.sin A * Real.cos B) ^ 2 +
        4 * (Real.tan A ^ 2 * (Real.sin (x₀ / 2) * Real.sin (x₂ / 2))) =
      Real.tan A ^ 2 * ((Real.cos (x₀ / 2) + Real.cos (x₂ / 2)) ^ 2 +
        4 * Real.sin (x₀ / 2) * Real.sin (x₂ / 2))
    rw [hcos_trig, Real.tan_eq_sin_div_cos]; field_simp [hcA.ne']
  nlinarith [add_nonneg (fputDispersion_nonneg (fputResonantMap ξ₀ ξ₂))
    (fputDispersion_nonneg (fputFourthFreq ξ₀ ξ₂)),
    mul_nonneg (abs_nonneg (Real.tan A)) (Real.sqrt_nonneg (fputDenominatorPlus ξ₀ ξ₂))]

/-- Majorant kernel $Q_\alpha(\xi_0, \xi_2) = \sqrt{\omega_0 \omega_2}\,\omega_1 \omega_3
\prod_{\ell=1}^3 \omega_\ell^\alpha (\omega_0^{-\alpha} + \omega_1^{-\alpha} + \omega_2^{-\alpha} +
\omega_3^{-\alpha})$ from Section 8.2. -/
def fputMajorantKernel (α : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
  let ω₂ := fputDispersion ξ₂; let ω₃ := fputDispersion ξ₃
  Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃ * ω₀ ^ (-α) *
    (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
      ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α)

theorem fputMajorantKernel_def (α : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputMajorantKernel α ξ₀ ξ₂ =
      let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
      let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
      let ω₂ := fputDispersion ξ₂; let ω₃ := fputDispersion ξ₃
      Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃ * ω₀ ^ (-α) *
        (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
          ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α) := by rfl

private def fputCollisionWeight (α : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
  let ω₂ := fputDispersion ξ₂; let ω₃ := fputDispersion ξ₃
  ω₀ ^ (-α) * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
    (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
      ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α)

private lemma measurable_fputCollisionWeight_uncurry (α : ℝ) :
    Measurable (Function.uncurry (fputCollisionWeight α)) := by
  have hfst : Measurable (Prod.fst : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi)) := measurable_fst
  have hsnd : Measurable (Prod.snd : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi)) := measurable_snd
  have h1 := measurable_fputDispersion.comp measurable_fputResonantMap_uncurry
  have h3 := measurable_fputDispersion.comp measurable_fputFourthFreq_uncurry
  have h0 := measurable_fputDispersion.comp hfst
  have h2 := measurable_fputDispersion.comp hsnd
  have hF := Real.continuous_sqrt.measurable.comp measurable_fputDenominatorPlus_uncurry
  change Measurable fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
    fputCollisionWeight α p.1 p.2
  dsimp only [fputCollisionWeight]; fun_prop

private lemma setLIntegral_Ioo_rpow_lt_top {a r : ℝ} (ha : 0 < a) (hr : -1 < r) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ r) ∂volume < ⊤ := by
  have hint := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
    (intervalIntegral.intervalIntegrable_rpow' hr)).mono_set Ioo_subset_Ioc_self
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_lt hint.2
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]

private lemma setLIntegral_Ioo_sin_half_rpow_lt_top {r : ℝ} (hr : -1 < r) :
    ∫⁻ x in Ioo 0 (2 * Real.pi), ENNReal.ofReal (Real.sin (x / 2) ^ r) ∂volume < ⊤ := by
  by_cases hr0 : 0 ≤ r
  · refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_one.2
      (Real.rpow_le_one (Real.sin_nonneg_of_nonneg_of_le_pi (x := x / 2) (by linarith [hx.1])
        (by linarith [hx.2])) (Real.sin_le_one _) hr0)).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  · push Not at hr0
    have hsplit : Ioo (0 : ℝ) (2 * Real.pi) ⊆
        Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) := fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h2, hx.2⟩)
    have h1 : ∫⁻ x in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin (x / 2) ^ r) ∂volume < ⊤ := by
      have hm_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ r)) := by fun_prop
      refine (setLIntegral_mono' (g := fun x ↦ ENNReal.ofReal (Real.pi ^ (-r)) *
          ENNReal.ofReal (x ^ r)) measurableSet_Ioo fun x hx ↦ ?_).trans_lt ?_
      · have hlb : x / Real.pi ≤ Real.sin (x / 2) := by
          linarith [Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2]),
            show 2 / Real.pi * (x / 2) = x / Real.pi by ring]
        have hp := Real.rpow_le_rpow_of_nonpos (div_pos hx.1 Real.pi_pos) hlb hr0.le
        rw [Real.div_rpow hx.1.le Real.pi_pos.le, show x ^ r / Real.pi ^ r = Real.pi ^ (-r) * x ^ r
          by rw [Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv, mul_comm]] at hp
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
        exact ENNReal.ofReal_le_ofReal hp
      · rw [lintegral_const_mul _ hm_x]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (setLIntegral_Ioo_rpow_lt_top Real.pi_pos hr)
    have h2 : ∫⁻ x in Ioo Real.pi (2 * Real.pi), ENNReal.ofReal (Real.sin (x / 2) ^ r) ∂volume =
        ∫⁻ y in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin (y / 2) ^ r) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine (lintegral_sub_left_eq_self (μ := volume) _ (2 * Real.pi)).symm.trans
        (lintegral_congr fun y ↦ ?_)
      by_cases hy : y ∈ Ioo 0 Real.pi
      · rw [indicator_of_mem (⟨by linarith [hy.2], by linarith [hy.1]⟩ :
            2 * Real.pi - y ∈ Ioo Real.pi (2 * Real.pi)), indicator_of_mem hy,
          show (2 * Real.pi - y) / 2 = Real.pi - y / 2 by ring, Real.sin_pi_sub]
      · rw [indicator_of_notMem (fun h : 2 * Real.pi - y ∈ Ioo Real.pi (2 * Real.pi) ↦
          hy ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hy]
    refine (lintegral_mono_set hsplit).trans_lt ((lintegral_union_le _ _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨h1, (lintegral_union_le _ _ _).trans_lt (by simp [h2, h1])⟩))

private lemma setLIntegral_abs_sub_rpow_le {q x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∫⁻ x₂ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (|x₂ - x₀| ^ q) ∂volume ≤
      2 * ∫⁻ u in Ioo 0 (2 * Real.pi), ENNReal.ofReal (u ^ q) ∂volume := by
  have hsub : Ioo (0 : ℝ) (2 * Real.pi) ⊆
      Ioo (x₀ - 2 * Real.pi) x₀ ∪ ({x₀} ∪ Ioo x₀ (x₀ + 2 * Real.pi)) := fun x hx ↦ by
    rcases lt_trichotomy x x₀ with h1 | rfl | h2
    · exact Or.inl ⟨by linarith [hx.1, hx₀.2], h1⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨h2, by linarith [hx.2, hx₀.1]⟩)
  have hleft : ∫⁻ x₂ in Ioo (x₀ - 2 * Real.pi) x₀, ENNReal.ofReal (|x₂ - x₀| ^ q) ∂volume =
      ∫⁻ u in Ioo 0 (2 * Real.pi), ENNReal.ofReal (u ^ q) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine (lintegral_sub_left_eq_self (μ := volume) _ x₀).symm.trans (lintegral_congr fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) (2 * Real.pi)
    · rw [indicator_of_mem (⟨by linarith [hu.2], by linarith [hu.1]⟩ :
          x₀ - u ∈ Ioo (x₀ - 2 * Real.pi) x₀), indicator_of_mem hu,
        show x₀ - u - x₀ = -u by ring, abs_neg, abs_of_pos hu.1]
    · rw [indicator_of_notMem (fun h : x₀ - u ∈ Ioo (x₀ - 2 * Real.pi) x₀ ↦
        hu ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hu]
  have hright : ∫⁻ x₂ in Ioo x₀ (x₀ + 2 * Real.pi), ENNReal.ofReal (|x₂ - x₀| ^ q) ∂volume =
      ∫⁻ u in Ioo 0 (2 * Real.pi), ENNReal.ofReal (u ^ q) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine (lintegral_add_left_eq_self (μ := volume) _ x₀).symm.trans (lintegral_congr fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) (2 * Real.pi)
    · rw [indicator_of_mem (⟨by linarith [hu.1], by linarith [hu.2]⟩ :
          x₀ + u ∈ Ioo x₀ (x₀ + 2 * Real.pi)), indicator_of_mem hu,
        show x₀ + u - x₀ = u by ring, abs_of_pos hu.1]
    · rw [indicator_of_notMem (fun h : x₀ + u ∈ Ioo x₀ (x₀ + 2 * Real.pi) ↦
        hu ⟨by linarith [h.1], by linarith [h.2]⟩), indicator_of_notMem hu]
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add le_rfl (lintegral_union_le _ _ _)).trans_eq ?_))
  simp only [hleft, hright, Measure.restrict_singleton', lintegral_zero_measure, zero_add]
  rw [← two_mul]

private lemma resonant_disp_pos {ξ₀ ξ₂ : AddCircle (2 * Real.pi)}
    (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    0 < fputDispersion (fputResonantMap ξ₀ ξ₂) ∧ 0 < fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  have hx₀_nn := toIcoTwoPi_nonneg ξ₀; have hx₀_lt := toIcoTwoPi_lt_two_pi ξ₀
  have hx₂_nn := toIcoTwoPi_nonneg ξ₂; have hx₂_lt := toIcoTwoPi_lt_two_pi ξ₂
  have hdiff_ne : toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀ ≠ 0 := fun h ↦ hne <| by
    rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₂, show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₂ by linarith]
  have htan_ne : Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    refine div_ne_zero ?_ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · have hp := Real.sin_pos_of_pos_of_lt_pi
        (by linarith : 0 < (toIcoTwoPi ξ₀ - toIcoTwoPi ξ₂) / 4) (by linarith)
      rw [show (toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4 = -((toIcoTwoPi ξ₀ - toIcoTwoPi ξ₂) / 4)
        by ring, Real.sin_neg]; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h13 : 0 < fputDispersion (fputResonantMap ξ₀ ξ₂) *
      fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
    rw [fputDispersion_mul_resonant_eq]
    exact mul_pos (sq_pos_of_ne_zero htan_ne) (mul_pos hw₀ hw₂)
  exact ⟨lt_of_le_of_ne (fputDispersion_nonneg _) (fun h ↦ by simp [← h] at h13),
    lt_of_le_of_ne (fputDispersion_nonneg _) (fun h ↦ by simp [← h] at h13)⟩

private lemma fputCollisionWeight_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    fputCollisionWeight α₂ ξ₀ ξ₂ ≤ 4 ^ (α₂ - α₁) * fputCollisionWeight α₁ ξ₀ ξ₂ := by
  set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion ξ₁
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion ξ₃
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  obtain ⟨hw₁, hw₃⟩ := resonant_disp_pos h₀ h₂ hne
  have h4ge : (1 : ℝ) ≤ 4 ^ (α₂ - α₁) := Real.one_le_rpow (by norm_num) (sub_nonneg.2 hα)
  have h1 : ω₀ ^ (-α₂) * (ω₁ ^ α₂ * ω₂ ^ α₂ * ω₃ ^ α₂) ≤
      4 ^ (α₂ - α₁) * (ω₀ ^ (-α₁) * (ω₁ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁)) := by
    have ht := Real.rpow_le_rpow (by positivity) (fputDispersion_triple_le ξ₀ ξ₂) (sub_nonneg.2 hα)
    rw [Real.mul_rpow (mul_nonneg hw₁.le hw₂.le) hw₃.le, Real.mul_rpow hw₁.le hw₂.le,
      Real.mul_rpow (by norm_num) hw₀.le] at ht
    have heq : ∀ {a : ℝ}, 0 < a → a ^ α₂ = a ^ α₁ * a ^ (α₂ - α₁) := fun ha ↦ by
      rw [← Real.rpow_add ha, add_sub_cancel]
    have h0eq : ω₀ ^ (-α₂) * ω₀ ^ (α₂ - α₁) = ω₀ ^ (-α₁) := by
      rw [← Real.rpow_add hw₀]; congr 1; ring
    rw [heq hw₁, heq hw₂, heq hw₃, show ω₀ ^ (-α₂) * (ω₁ ^ α₁ * ω₁ ^ (α₂ - α₁) *
        (ω₂ ^ α₁ * ω₂ ^ (α₂ - α₁)) * (ω₃ ^ α₁ * ω₃ ^ (α₂ - α₁))) =
      ω₀ ^ (-α₂) * (ω₁ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁) *
        (ω₁ ^ (α₂ - α₁) * ω₂ ^ (α₂ - α₁) * ω₃ ^ (α₂ - α₁)) by ring]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
    rw [show ω₀ ^ (-α₂) * (ω₁ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁) * (4 ^ (α₂ - α₁) * ω₀ ^ (α₂ - α₁)) =
      4 ^ (α₂ - α₁) * ((ω₀ ^ (-α₂) * ω₀ ^ (α₂ - α₁)) * (ω₁ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁)) by ring,
      h0eq]
  have h234 : ∀ {a b : AddCircle (2 * Real.pi)}, 0 < fputDispersion a → 0 < fputDispersion b →
      ω₀ ^ (-α₂) * (ω₀ ^ α₂ * fputDispersion a ^ α₂ * fputDispersion b ^ α₂) ≤
        4 ^ (α₂ - α₁) * (ω₀ ^ (-α₁) *
          (ω₀ ^ α₁ * fputDispersion a ^ α₁ * fputDispersion b ^ α₁)) :=
    fun {a b} ha hb ↦ by
      have hc : ∀ γ : ℝ, ω₀ ^ (-γ) * ω₀ ^ γ = 1 := fun γ ↦ by
        rw [← Real.rpow_add hw₀, neg_add_cancel, Real.rpow_zero]
      have hsimp : ∀ γ : ℝ, ω₀ ^ (-γ) * (ω₀ ^ γ * fputDispersion a ^ γ * fputDispersion b ^ γ) =
          fputDispersion a ^ γ * fputDispersion b ^ γ := fun γ ↦ by
        rw [show ω₀ ^ (-γ) * (ω₀ ^ γ * fputDispersion a ^ γ * fputDispersion b ^ γ) =
          (ω₀ ^ (-γ) * ω₀ ^ γ) * (fputDispersion a ^ γ * fputDispersion b ^ γ) by ring,
          hc γ, one_mul]
      rw [hsimp α₂, hsimp α₁]
      exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ha (fputDispersion_le_one a) hα)
        (Real.rpow_le_rpow_of_exponent_ge hb (fputDispersion_le_one b) hα) (by positivity)
        (by positivity)).trans (le_mul_of_one_le_left (by positivity) h4ge)
  have hker_nn : 0 ≤ ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by positivity
  have hrew : ∀ γ : ℝ, fputCollisionWeight γ ξ₀ ξ₂ =
      (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * (ω₀ ^ (-γ) *
        (ω₁ ^ γ * ω₂ ^ γ * ω₃ ^ γ + ω₀ ^ γ * ω₂ ^ γ * ω₃ ^ γ +
          ω₀ ^ γ * ω₁ ^ γ * ω₂ ^ γ + ω₀ ^ γ * ω₁ ^ γ * ω₃ ^ γ)) := fun γ ↦ by
    dsimp only [fputCollisionWeight]; ring
  rw [hrew α₂, hrew α₁]
  nlinarith [mul_le_mul_of_nonneg_left
    (by linarith [h1, h234 hw₂ hw₃, h234 hw₁ hw₂, h234 hw₁ hw₃] :
      ω₀ ^ (-α₂) * (ω₁ ^ α₂ * ω₂ ^ α₂ * ω₃ ^ α₂ + ω₀ ^ α₂ * ω₂ ^ α₂ * ω₃ ^ α₂ +
        ω₀ ^ α₂ * ω₁ ^ α₂ * ω₂ ^ α₂ + ω₀ ^ α₂ * ω₁ ^ α₂ * ω₃ ^ α₂) ≤
      4 ^ (α₂ - α₁) * (ω₀ ^ (-α₁) * (ω₁ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁ +
        ω₀ ^ α₁ * ω₂ ^ α₁ * ω₃ ^ α₁ + ω₀ ^ α₁ * ω₁ ^ α₁ * ω₂ ^ α₁ +
        ω₀ ^ α₁ * ω₁ ^ α₁ * ω₃ ^ α₁))) hker_nn]

private lemma abs_sin_eq_sin_abs_of_le_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    |Real.sin y| = Real.sin |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hy))]
  · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h)
      (by rwa [abs_of_nonpos h] at hy), Real.sin_neg y]

private lemma disp_prod_diff_le {β : ℝ} (hβ1 : 1 < β) (hβ54 : β < 5 / 4)
    {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputDispersion ξ₀ ^ (3 / 2 : ℝ) * fputDispersion ξ₂ ^ (3 / 2 - 2 * β) *
        |toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| ^ (2 - 2 * β) ≤
      4 * (|toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| ^ (2 - 2 * β) +
        fputDispersion ξ₂ ^ (3 / 2 - 2 * β)) := by
  set ω₀ := fputDispersion ξ₀; set ω₂ := fputDispersion ξ₂
  set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  have hw0_le := fputDispersion_le_one ξ₀; have hw2_le := fputDispersion_le_one ξ₂
  by_cases hnear : ω₂ ≥ ω₀ / 2
  · have hmul_w : ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β) ≤ 4 := by
      have hstep : ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β) ≤
          (2 * ω₂) ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β) := by gcongr; linarith
      rw [Real.mul_rpow (by norm_num) hw₂.le, mul_assoc, ← Real.rpow_add hw₂] at hstep
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)
      exact hstep.trans ((mul_le_mul h2 (Real.rpow_le_one hw₂.le hw2_le (by linarith))
        (by positivity) (by norm_num)).trans_eq (mul_one 4))
    linarith [mul_le_mul_of_nonneg_right hmul_w
      (Real.rpow_nonneg (abs_nonneg (x₂ - x₀)) (2 - 2 * β)),
      Real.rpow_nonneg hw₂.le (3 / 2 - 2 * β)]
  · push Not at hnear
    have hdiff_lb : ω₀ ≤ |x₂ - x₀| := by
      have h2 : |ω₂ - ω₀| ≤ |x₂ - x₀| / 2 := by
        dsimp only [ω₀, ω₂, x₀, x₂]
        rw [fputDispersion_eq_sin_half, fputDispersion_eq_sin_half]
        exact (Real.abs_sin_sub_sin_le (toIcoTwoPi ξ₂ / 2) (toIcoTwoPi ξ₀ / 2)).trans_eq
          (by rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      linarith [show ω₀ - ω₂ ≤ |ω₂ - ω₀| by rw [abs_sub_comm]; exact le_abs_self _]
    have hdiff_pow := Real.rpow_le_rpow_of_nonpos hw₀ hdiff_lb (by linarith : 2 - 2 * β ≤ 0)
    have h0_comb : ω₀ ^ (3 / 2 : ℝ) * ω₀ ^ (2 - 2 * β) ≤ 1 := by
      rw [← Real.rpow_add hw₀]; exact Real.rpow_le_one hw₀.le hw0_le (by linarith)
    have hprod := (show ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β) * |x₂ - x₀| ^ (2 - 2 * β) ≤
        (ω₀ ^ (3 / 2 : ℝ) * ω₀ ^ (2 - 2 * β)) * ω₂ ^ (3 / 2 - 2 * β) by
      nlinarith [mul_nonneg (Real.rpow_nonneg hw₀.le (3 / 2 : ℝ))
        (Real.rpow_nonneg hw₂.le (3 / 2 - 2 * β))]).trans
      (mul_le_of_le_one_left (Real.rpow_nonneg hw₂.le _) h0_comb)
    linarith [Real.rpow_nonneg (abs_nonneg (x₂ - x₀)) (2 - 2 * β),
      Real.rpow_nonneg hw₂.le (3 / 2 - 2 * β)]

private lemma fputCollisionWeight_mid_le {β : ℝ} (hβ1 : 1 < β) (hβ54 : β < 5 / 4)
    {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂)
    (htanA_pos : 0 < |Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4)|)
    (hpow13 : (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) ^
        (1 - β) =
      |Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4)| ^ (2 - 2 * β) *
        fputDispersion ξ₀ ^ (1 - β) * fputDispersion ξ₂ ^ (1 - β)) :
    let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
    let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
    let ω₂ := fputDispersion ξ₂; let ω₃ := fputDispersion ξ₃
    ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (ω₀ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β) + ω₀ ^ (-β) * ω₁ ^ (-β) * ω₂ ^ (-β)) ≤
      8 * ω₂ ^ (1 - 3 * β / 2) := by
  intro ξ₁ ξ₃ ω₀ ω₁ ω₂ ω₃
  set A := (toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  have hw0_le := fputDispersion_le_one ξ₀
  obtain ⟨hw₁, hw₃⟩ := resonant_disp_pos h₀ h₂ hne
  have h13_pos : 0 < ω₁ * ω₃ := mul_pos hw₁ hw₃
  have hFp_pos := fputDenominatorPlus_pos ξ₀ ξ₂
  have hc : ω₀ ^ β * ω₀ ^ (-β) = 1 := by rw [← Real.rpow_add hw₀, add_neg_cancel, Real.rpow_zero]
  have h13_eq : ω₁ * ω₃ = |Real.tan A| ^ 2 * (ω₀ * ω₂) := by
    rw [sq_abs]; exact fputDispersion_mul_resonant_eq ξ₀ ξ₂
  have hsum_pow : ω₁ ^ β + ω₃ ^ β ≤ 2 * (ω₁ + ω₃) ^ β := by
    linarith [Real.rpow_le_rpow hw₁.le (by linarith : ω₁ ≤ ω₁ + ω₃) (by linarith : 0 ≤ β),
      Real.rpow_le_rpow hw₃.le (by linarith : ω₃ ≤ ω₁ + ω₃) (by linarith : 0 ≤ β)]
  have hsum_eq : (ω₁ + ω₃) ^ β = |Real.tan A| ^ β * fputDenominatorPlus ξ₀ ξ₂ ^ (β / 2) := by
    rw [fputDispersion_add_resonant_eq, Real.mul_rpow (abs_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hFp_pos.le, show (1 / 2 : ℝ) * β = β / 2 by ring]
  have hrew : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
      (ω₀ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β) + ω₀ ^ (-β) * ω₁ ^ (-β) * ω₂ ^ (-β)) =
      ω₀ * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β) * (ω₁ ^ β + ω₃ ^ β) /
        Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
    rw [Real.rpow_sub hw₂, Real.rpow_sub h13_pos, Real.rpow_one, Real.rpow_one,
      Real.mul_rpow hw₁.le hw₃.le, Real.rpow_neg hw₁.le, Real.rpow_neg hw₂.le, Real.rpow_neg hw₃.le]
    rw [show ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (ω₀ ^ (-β) * (ω₂ ^ β)⁻¹ * (ω₃ ^ β)⁻¹ + ω₀ ^ (-β) * (ω₁ ^ β)⁻¹ * (ω₂ ^ β)⁻¹) =
        (ω₀ ^ β * ω₀ ^ (-β)) * (ω₀ * (ω₂ / ω₂ ^ β) * (ω₁ * ω₃ / (ω₁ ^ β * ω₃ ^ β)) *
          (ω₁ ^ β + ω₃ ^ β) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) by
      have h1ne : ω₁ ^ β ≠ 0 := (Real.rpow_pos_of_pos hw₁ _).ne'
      have h2ne : ω₂ ^ β ≠ 0 := (Real.rpow_pos_of_pos hw₂ _).ne'
      have h3ne : ω₃ ^ β ≠ 0 := (Real.rpow_pos_of_pos hw₃ _).ne'
      have hFne : Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≠ 0 := (Real.sqrt_pos.2 hFp_pos).ne'
      field_simp [h1ne, h2ne, h3ne, hFne], hc, one_mul]
  have hprod_eq : ω₀ * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β) * |Real.tan A| ^ β =
      (|Real.tan A| ^ (2 - β) * (ω₀ ^ (1 - β / 2) * ω₂ ^ (1 - β / 2))) *
        (ω₀ ^ (1 - β / 2) * ω₂ ^ (1 - 3 * β / 2)) := by
    rw [hpow13, show ω₀ * ω₂ ^ (1 - β) * (|Real.tan A| ^ (2 - 2 * β) * ω₀ ^ (1 - β) *
          ω₂ ^ (1 - β)) * |Real.tan A| ^ β =
        (|Real.tan A| ^ (2 - 2 * β) * |Real.tan A| ^ β) * (ω₀ ^ (1 : ℝ) * ω₀ ^ (1 - β)) *
          (ω₂ ^ (1 - β) * ω₂ ^ (1 - β)) by simp only [Real.rpow_one]; ring,
      ← Real.rpow_add htanA_pos, ← Real.rpow_add hw₀, ← Real.rpow_add hw₂]
    rw [show (2 - 2 * β) + β = 2 - β by ring,
      show (1 : ℝ) + (1 - β) = (1 - β / 2) + (1 - β / 2) by ring,
      show (1 - β) + (1 - β) = (1 - β / 2) + (1 - 3 * β / 2) by ring,
      Real.rpow_add hw₀, Real.rpow_add hw₂]; ring
  have htan_sq_le : |Real.tan A| ^ (2 - β) * (ω₀ ^ (1 - β / 2) * ω₂ ^ (1 - β / 2)) ≤ 1 := by
    have hhalf : (ω₁ * ω₃) ^ (1 - β / 2) ≤ 1 := Real.rpow_le_one h13_pos.le
      (mul_le_one_of_nonneg (fputDispersion_le_one ξ₁) hw₃.le (fputDispersion_le_one ξ₃))
      (by linarith)
    rw [h13_eq, Real.mul_rpow (sq_nonneg _) (mul_pos hw₀ hw₂).le, Real.mul_rpow hw₀.le hw₂.le,
      ← Real.rpow_natCast |Real.tan A| 2, ← Real.rpow_mul htanA_pos.le] at hhalf
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (1 - β / 2) = 2 - β by ring] using hhalf
  have hFp_pow : fputDenominatorPlus ξ₀ ξ₂ ^ (β / 2) /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hFp_pos]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow hFp_pos.le (fputDenominatorPlus_le_four ξ₀ ξ₂)
        (by linarith : 0 ≤ β / 2 - 1 / 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by linarith : β / 2 - 1 / 2 ≤ 1))
  have hmid := mul_le_mul htan_sq_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_one hw₀.le hw0_le (by linarith : 0 ≤ 1 - β / 2))
    (Real.rpow_nonneg hw₂.le (1 - 3 * β / 2))) (by positivity) zero_le_one
  rw [hrew]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_pow (by positivity))
    (Real.sqrt_nonneg _)).trans ?_
  rw [hsum_eq, show ω₀ * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β) *
      (2 * (|Real.tan A| ^ β * fputDenominatorPlus ξ₀ ξ₂ ^ (β / 2))) /
        Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) =
      2 * (ω₀ * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β) * |Real.tan A| ^ β) *
        (fputDenominatorPlus ξ₀ ξ₂ ^ (β / 2) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) by ring,
    hprod_eq]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hmid zero_le_two) hFp_pow (by positivity)
    (by positivity)).trans_eq (by ring)

private lemma fputCollisionWeight_le_of_Ioo_neg_five_fourths {α : ℝ}
    (hα_gt : -(5 / 4 : ℝ) < α) (hα_lt : α < -1)
    {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    fputCollisionWeight α ξ₀ ξ₂ ≤
      (3 * (2 * Real.pi) ^ (2 * (-α) - 2)) * (|toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| ^ (2 - 2 * (-α)) +
          fputDispersion ξ₂ ^ (3 / 2 - 2 * (-α))) +
        8 * fputDispersion ξ₂ ^ (1 - 3 * (-α) / 2) := by
  set β := -α; set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion ξ₁
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion ξ₃
  set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂; set A := (x₂ - x₀) / 4
  have hβ1 : 1 < β := by linarith
  have hβ54 : β < 5 / 4 := by linarith
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  have hw0_le := fputDispersion_le_one ξ₀; have hw2_le := fputDispersion_le_one ξ₂
  have hx₀_nn := toIcoTwoPi_nonneg ξ₀; have hx₀_lt := toIcoTwoPi_lt_two_pi ξ₀
  have hx₂_nn := toIcoTwoPi_nonneg ξ₂; have hx₂_lt := toIcoTwoPi_lt_two_pi ξ₂
  have hcosA : 0 < Real.cos A :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp only [A]; linarith, by dsimp only [A]; linarith⟩
  have hdiff_ne : x₂ - x₀ ≠ 0 := fun h ↦ hne <| by
    rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₂,
      show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₂ by linarith]
  have hA_lt_pi2 : |A| < Real.pi / 2 :=
    abs_lt.2 ⟨by dsimp only [A]; linarith, by dsimp only [A]; linarith⟩
  have htanA_pos : 0 < |Real.tan A| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcosA,
      abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos])]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi
      (abs_pos.2 (div_ne_zero hdiff_ne (by norm_num))) (by linarith [Real.pi_pos])) hcosA
  have h13_eq : ω₁ * ω₃ = |Real.tan A| ^ 2 * (ω₀ * ω₂) := by
    rw [sq_abs]; exact fputDispersion_mul_resonant_eq ξ₀ ξ₂
  obtain ⟨hw₁, hw₃⟩ := resonant_disp_pos h₀ h₂ hne
  have h13_pos : 0 < ω₁ * ω₃ := mul_pos hw₁ hw₃
  have hsqrt_lb : 2 * (ω₀ * ω₂) ^ (1 / 2 : ℝ) ≤ Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
    rw [← Real.sqrt_eq_rpow]; exact two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
  have hpow13 : (ω₁ * ω₃) ^ (1 - β) =
      |Real.tan A| ^ (2 - 2 * β) * ω₀ ^ (1 - β) * ω₂ ^ (1 - β) := by
    rw [h13_eq, Real.mul_rpow (sq_nonneg _) (mul_pos hw₀ hw₂).le, Real.mul_rpow hw₀.le hw₂.le,
      ← Real.rpow_natCast |Real.tan A| 2, ← Real.rpow_mul htanA_pos.le,
      show ((2 : ℕ) : ℝ) * (1 - β) = 2 - 2 * β by push_cast; ring, ← mul_assoc]
  have htan_le : |Real.tan A| ^ (2 - 2 * β) ≤
      (2 * Real.pi) ^ (2 * β - 2) * |x₂ - x₀| ^ (2 - 2 * β) := by
    have htan_lb : |x₂ - x₀| / (2 * Real.pi) ≤ |Real.tan A| := by
      have h1 : (2 / Real.pi) * |A| ≤ |Real.sin A| := by
        rw [abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos])]
        exact Real.mul_le_sin (abs_nonneg A) hA_lt_pi2.le
      have h2 : |Real.sin A| ≤ |Real.tan A| := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcosA, le_div_iff₀ hcosA]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_le_one A)
      exact (show (2 / Real.pi) * |A| = |x₂ - x₀| / (2 * Real.pi) by
        dsimp only [A]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring) ▸ h1.trans h2
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (abs_pos.2 hdiff_ne) Real.two_pi_pos)
      htan_lb (by linarith : 2 - 2 * β ≤ 0)
    rwa [Real.div_rpow (abs_nonneg _) Real.two_pi_pos.le,
      show |x₂ - x₀| ^ (2 - 2 * β) / (2 * Real.pi) ^ (2 - 2 * β) =
        (2 * Real.pi) ^ (2 * β - 2) * |x₂ - x₀| ^ (2 - 2 * β) by
          rw [show 2 * β - 2 = -(2 - 2 * β) by ring, Real.rpow_neg Real.two_pi_pos.le,
            div_eq_mul_inv, mul_comm]] at hpow
  have h13_comb : ω₁ * ω₃ * (ω₁ ^ (-β) * ω₃ ^ (-β)) = (ω₁ * ω₃) ^ (1 - β) := by
    rw [Real.rpow_sub h13_pos, Real.rpow_one, Real.mul_rpow hw₁.le hw₃.le, Real.rpow_neg hw₁.le,
      Real.rpow_neg hw₃.le]; field_simp [(Real.rpow_pos_of_pos hw₁ _).ne',
      (Real.rpow_pos_of_pos hw₃ _).ne']
  have hprod_le := disp_prod_diff_le hβ1 hβ54 h₀ h₂
  have ht1 : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
      (ω₁ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β)) ≤
      2 * (2 * Real.pi) ^ (2 * β - 2) * (|x₂ - x₀| ^ (2 - 2 * β) + ω₂ ^ (3 / 2 - 2 * β)) := by
    have hstep : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (ω₁ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β)) ≤
        (1 / 2) * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β) * |Real.tan A| ^ (2 - 2 * β) := by
      have hnum : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃) * (ω₁ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β)) =
          ω₀ ^ (1 + β) * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β) := by
        rw [← h13_comb, Real.rpow_add hw₀, Real.rpow_sub hw₂, Real.rpow_one, Real.rpow_one,
          Real.rpow_neg hw₂.le]; field_simp [(Real.rpow_pos_of_pos hw₂ _).ne']; ring
      refine (show ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₁ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β)) = ω₀ ^ (1 + β) * ω₂ ^ (1 - β) * (ω₁ * ω₃) ^ (1 - β)
            / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) by rw [← hnum]; ring) ▸
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_lb).trans_eq ?_)
      rw [hpow13, Real.mul_rpow hw₀.le hw₂.le,
        show ω₀ ^ (1 + β) * ω₂ ^ (1 - β) * (|Real.tan A| ^ (2 - 2 * β) * ω₀ ^ (1 - β) *
            ω₂ ^ (1 - β)) / (2 * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ))) =
          (1 / 2) * (ω₀ ^ (1 + β) * ω₀ ^ (1 - β) / ω₀ ^ (1 / 2 : ℝ)) *
            (ω₂ ^ (1 - β) * ω₂ ^ (1 - β) / ω₂ ^ (1 / 2 : ℝ)) * |Real.tan A| ^ (2 - 2 * β) by ring,
        ← Real.rpow_add hw₀, ← Real.rpow_sub hw₀, ← Real.rpow_add hw₂, ← Real.rpow_sub hw₂,
        show 1 + β + (1 - β) - (1 / 2 : ℝ) = 3 / 2 by ring,
        show 1 - β + (1 - β) - (1 / 2 : ℝ) = 3 / 2 - 2 * β by ring]
    linarith [mul_le_mul_of_nonneg_left htan_le
        (by positivity : 0 ≤ (1 / 2) * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (3 / 2 - 2 * β)),
      mul_le_mul_of_nonneg_left hprod_le
        (by positivity : 0 ≤ (1 / 2) * (2 * Real.pi) ^ (2 * β - 2))]
  have hc : ω₀ ^ β * ω₀ ^ (-β) = 1 := by rw [← Real.rpow_add hw₀, add_neg_cancel, Real.rpow_zero]
  have ht4 : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
      (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) ≤
      (2 * Real.pi) ^ (2 * β - 2) * (|x₂ - x₀| ^ (2 - 2 * β) + ω₂ ^ (3 / 2 - 2 * β)) := by
    have hstep : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) ≤ (1 / 2) * |Real.tan A| ^ (2 - 2 * β) := by
      have hnum : ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃) * (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) =
          ω₀ * ω₂ * (ω₁ * ω₃) ^ (1 - β) := by
        rw [← h13_comb, show ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃) * (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) =
          (ω₀ ^ β * ω₀ ^ (-β)) * (ω₀ * ω₂ * (ω₁ * ω₃ * (ω₁ ^ (-β) * ω₃ ^ (-β)))) by ring,
          hc, one_mul]
      refine (show ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) = ω₀ * ω₂ * (ω₁ * ω₃) ^ (1 - β) /
            Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) by rw [← hnum]; ring) ▸
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_lb).trans ?_)
      rw [hpow13, Real.mul_rpow hw₀.le hw₂.le,
        show ω₀ * ω₂ * (|Real.tan A| ^ (2 - 2 * β) * ω₀ ^ (1 - β) * ω₂ ^ (1 - β)) /
            (2 * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ))) =
          (1 / 2) * ((ω₀ ^ (1 : ℝ) * ω₀ ^ (1 - β) / ω₀ ^ (1 / 2 : ℝ)) *
            (ω₂ ^ (1 : ℝ) * ω₂ ^ (1 - β) / ω₂ ^ (1 / 2 : ℝ))) * |Real.tan A| ^ (2 - 2 * β)
          by simp only [Real.rpow_one]; ring,
        ← Real.rpow_add hw₀, ← Real.rpow_sub hw₀, ← Real.rpow_add hw₂, ← Real.rpow_sub hw₂,
        show (1 : ℝ) + (1 - β) - (1 / 2 : ℝ) = 3 / 2 - β by ring]
      have h0le1 : ω₀ ^ (3 / 2 - β) ≤ 1 := Real.rpow_le_one hw₀.le hw0_le (by linarith)
      have h2le1 : ω₂ ^ (3 / 2 - β) ≤ 1 := Real.rpow_le_one hw₂.le hw2_le (by linarith)
      have hle1 : ω₀ ^ (3 / 2 - β) * ω₂ ^ (3 / 2 - β) ≤ 1 :=
        mul_le_one_of_nonneg h0le1 (Real.rpow_nonneg hw₂.le _) h2le1
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (by norm_num))
        (by positivity)).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left htan_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.rpow_nonneg Real.two_pi_pos.le (2 * β - 2),
      Real.rpow_nonneg (abs_nonneg (x₂ - x₀)) (2 - 2 * β), Real.rpow_nonneg hw₂.le (3 / 2 - 2 * β)]
  have ht23 := fputCollisionWeight_mid_le hβ1 hβ54 h₀ h₂ hne htanA_pos hpow13
  have hdecomp : fputCollisionWeight α ξ₀ ξ₂ =
      ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₁ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β)) +
        ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₀ ^ (-β) * ω₂ ^ (-β) * ω₃ ^ (-β) + ω₀ ^ (-β) * ω₁ ^ (-β) * ω₂ ^ (-β)) +
        ω₀ ^ β * (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₀ ^ (-β) * ω₁ ^ (-β) * ω₃ ^ (-β)) := by
    dsimp only [fputCollisionWeight, β, ξ₁, ξ₃, ω₀, ω₁, ω₂, ω₃]
    rw [neg_neg]; ring
  linarith [hdecomp, ht1, ht23, ht4]

private lemma ae_Ioo_coe_ne (ξ₀ : AddCircle (2 * Real.pi)) :
    ∀ᵐ x₂ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))),
      (x₂ : AddCircle (2 * Real.pi)) ≠ ξ₀ := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.2 (by simp : volume ({toIcoTwoPi ξ₀} : Set ℝ) = 0)] with x₂ hx₂
    hmem heq
  exact hx₂ (by rw [mem_singleton_iff, ← toIcoTwoPi_coe_of_mem ⟨hmem.1.le, hmem.2⟩, heq])

private lemma exists_uniform_fputCollisionWeight_bound {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ : AddCircle (2 * Real.pi), ξ₀ ≠ 0 →
      ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂) ∂brillouinMeasure ≤
        ENNReal.ofReal C := by
  suffices hlow : ∀ γ : ℝ, -(5 / 4 : ℝ) < γ → γ < -1 →
      ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ : AddCircle (2 * Real.pi), ξ₀ ≠ 0 →
        ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight γ ξ₀ ξ₂) ∂brillouinMeasure ≤
          ENNReal.ofReal C by
    set γ : ℝ := min α (-(9 / 8 : ℝ))
    obtain ⟨C, hC_pos, hC⟩ := hlow γ (lt_min hα (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num))
    refine ⟨4 ^ (α - γ) * C, by positivity, fun ξ₀ h₀ ↦ ?_⟩
    have h4nn : 0 ≤ (4 : ℝ) ^ (α - γ) := by positivity
    have hne_ae : ∀ᵐ ξ₂ ∂brillouinMeasure, ξ₀ ≠ ξ₂ := by
      rw [ae_iff, show {ξ₂ : AddCircle (2 * Real.pi) | ¬ξ₀ ≠ ξ₂} = {ξ₀} by ext; simp,
        ← lintegral_indicator_one (measurableSet_singleton ξ₀),
        lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
      exact (lintegral_congr_ae (ae_Ioo_coe_ne ξ₀ |>.mono fun _ h ↦ by simp [h])).trans
        lintegral_zero
    have hm_w : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputCollisionWeight γ ξ₀ ξ₂)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_fputCollisionWeight_uncurry γ).comp (measurable_const.prodMk measurable_id))
    calc ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂) ∂brillouinMeasure
        ≤ ∫⁻ ξ₂, ENNReal.ofReal (4 ^ (α - γ)) *
            ENNReal.ofReal (fputCollisionWeight γ ξ₀ ξ₂) ∂brillouinMeasure :=
          lintegral_mono_ae (by
            filter_upwards [ae_ne_zero_brillouinMeasure, hne_ae] with ξ₂ h₂ hne
            rw [← ENNReal.ofReal_mul h4nn]
            exact ENNReal.ofReal_le_ofReal (fputCollisionWeight_mono (min_le_left _ _) h₀ h₂ hne))
      _ = ENNReal.ofReal (4 ^ (α - γ)) *
            ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight γ ξ₀ ξ₂) ∂brillouinMeasure :=
          lintegral_const_mul _ hm_w
      _ ≤ ENNReal.ofReal (4 ^ (α - γ)) * ENNReal.ofReal C := by gcongr; exact hC ξ₀ h₀
      _ = ENNReal.ofReal (4 ^ (α - γ) * C) := (ENNReal.ofReal_mul h4nn).symm
  intro γ hγ_gt hγ_lt
  set β := -γ; set A₀ := 3 * (2 * Real.pi) ^ (2 * β - 2)
  set I₁ := ∫⁻ u in Ioo 0 (2 * Real.pi), ENNReal.ofReal (u ^ (2 - 2 * β)) ∂volume
  set I₂ := ∫⁻ x in Ioo 0 (2 * Real.pi),
    ENNReal.ofReal (Real.sin (x / 2) ^ (3 / 2 - 2 * β)) ∂volume
  set I₃ := ∫⁻ x in Ioo 0 (2 * Real.pi),
    ENNReal.ofReal (Real.sin (x / 2) ^ (1 - 3 * β / 2)) ∂volume
  have hI₁ : I₁ < ⊤ := setLIntegral_Ioo_rpow_lt_top Real.two_pi_pos (by linarith)
  have hI₂ : I₂ < ⊤ := setLIntegral_Ioo_sin_half_rpow_lt_top (by linarith)
  have hI₃ : I₃ < ⊤ := setLIntegral_Ioo_sin_half_rpow_lt_top (by linarith)
  have hA₀_nn : 0 ≤ A₀ := by positivity
  set M := A₀ * (2 * I₁.toReal + I₂.toReal) + 8 * I₃.toReal + 1
  refine ⟨M, by dsimp only [M]; positivity [ENNReal.toReal_nonneg (a := I₁),
    ENNReal.toReal_nonneg (a := I₂), ENNReal.toReal_nonneg (a := I₃)], fun ξ₀ h₀ ↦ ?_⟩
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  set x₀ := toIcoTwoPi ξ₀
  have hm1 : Measurable (fun x₂ : ℝ ↦ ENNReal.ofReal (|x₂ - x₀| ^ (2 - 2 * β))) := by fun_prop
  have hm2 : Measurable (fun x₂ : ℝ ↦
      ENNReal.ofReal (Real.sin (x₂ / 2) ^ (3 / 2 - 2 * β))) := by fun_prop
  have hm3 : Measurable (fun x₂ : ℝ ↦
      ENNReal.ofReal (Real.sin (x₂ / 2) ^ (1 - 3 * β / 2))) := by fun_prop
  have hpoint : ∀ᵐ x₂ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))),
      ENNReal.ofReal (fputCollisionWeight γ ξ₀ (x₂ : AddCircle (2 * Real.pi))) ≤
        ENNReal.ofReal A₀ * ENNReal.ofReal (|x₂ - x₀| ^ (2 - 2 * β)) +
          ENNReal.ofReal A₀ * ENNReal.ofReal (Real.sin (x₂ / 2) ^ (3 / 2 - 2 * β)) +
          ENNReal.ofReal 8 * ENNReal.ofReal (Real.sin (x₂ / 2) ^ (1 - 3 * β / 2)) := by
    filter_upwards [ae_Ioo_coe_ne ξ₀, ae_restrict_mem measurableSet_Ioo] with x₂ hne hx₂
    have h2 : (x₂ : AddCircle (2 * Real.pi)) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2⟩]; exact hx₂.1
    have hb := fputCollisionWeight_le_of_Ioo_neg_five_fourths hγ_gt hγ_lt h₀ h2 hne.symm
    rw [fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2⟩] at hb
    change fputCollisionWeight γ ξ₀ (x₂ : AddCircle (2 * Real.pi)) ≤
      A₀ * (|x₂ - x₀| ^ (2 - 2 * β) + Real.sin (x₂ / 2) ^ (3 / 2 - 2 * β)) +
        8 * Real.sin (x₂ / 2) ^ (1 - 3 * β / 2) at hb
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (x := x₂ / 2)
      (by linarith [hx₂.1]) (by linarith [hx₂.2])
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    have hp1 : 0 ≤ |x₂ - x₀| ^ (2 - 2 * β) := Real.rpow_nonneg (abs_nonneg _) _
    have hp2 : 0 ≤ Real.sin (x₂ / 2) ^ (3 / 2 - 2 * β) := Real.rpow_nonneg hsin_nn _
    have hp3 : 0 ≤ Real.sin (x₂ / 2) ^ (1 - 3 * β / 2) := Real.rpow_nonneg hsin_nn _
    rw [mul_add, ENNReal.ofReal_add (add_nonneg (mul_nonneg hA₀_nn hp1) (mul_nonneg hA₀_nn hp2))
        (by positivity),
      ENNReal.ofReal_add (mul_nonneg hA₀_nn hp1) (mul_nonneg hA₀_nn hp2), ENNReal.ofReal_mul hA₀_nn,
      ENNReal.ofReal_mul hA₀_nn, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  calc ∫⁻ x₂ in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (fputCollisionWeight γ ξ₀ (x₂ : AddCircle (2 * Real.pi))) ∂volume
      ≤ ENNReal.ofReal A₀ * (2 * I₁) + ENNReal.ofReal A₀ * I₂ + ENNReal.ofReal 8 * I₃ := by
        refine (lintegral_mono_ae hpoint).trans ?_
        have hsum1 := lintegral_add_left (μ := volume.restrict (Ioo 0 (2 * Real.pi)))
          (f := fun a ↦ ENNReal.ofReal A₀ * ENNReal.ofReal (|a - x₀| ^ (2 - 2 * β)) +
            ENNReal.ofReal A₀ * ENNReal.ofReal (Real.sin (a / 2) ^ (3 / 2 - 2 * β)))
          ((measurable_const.mul hm1).add (measurable_const.mul hm2))
          (fun a ↦ ENNReal.ofReal 8 * ENNReal.ofReal (Real.sin (a / 2) ^ (1 - 3 * β / 2)))
        have hsum2 := lintegral_add_left (μ := volume.restrict (Ioo 0 (2 * Real.pi)))
          (f := fun a ↦ ENNReal.ofReal A₀ * ENNReal.ofReal (|a - x₀| ^ (2 - 2 * β)))
          (measurable_const.mul hm1)
          (fun a ↦ ENNReal.ofReal A₀ * ENNReal.ofReal (Real.sin (a / 2) ^ (3 / 2 - 2 * β)))
        rw [hsum1, hsum2, lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
          lintegral_const_mul _ hm3]
        gcongr; exact setLIntegral_abs_sub_rpow_le
          ⟨toIcoTwoPi_nonneg ξ₀, (toIcoTwoPi_lt_two_pi ξ₀).le⟩
    _ = ENNReal.ofReal (A₀ * (2 * I₁.toReal + I₂.toReal) + 8 * I₃.toReal) := by
        rw [← ENNReal.ofReal_toReal hI₁.ne, ← ENNReal.ofReal_toReal hI₂.ne,
          ← ENNReal.ofReal_toReal hI₃.ne, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hA₀_nn,
          ← ENNReal.ofReal_mul hA₀_nn, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg (a := I₁)),
          ENNReal.toReal_ofReal (ENNReal.toReal_nonneg (a := I₂)),
          ENNReal.toReal_ofReal (ENNReal.toReal_nonneg (a := I₃))]; congr 1; ring
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)

/-- Optimality of the threshold $\alpha > -5/4$ for the Section 8.2 majorant kernel $Q_\alpha$:
whenever $\alpha \le -5/4$, for every $\xi_0 \in \mathbb{T} \setminus \{0\}$, the majorant
$\xi_2 \mapsto Q_\alpha(\xi_0, \xi_2)$ is not integrable on $\mathbb{T}$. -/
theorem fputMajorantKernel_not_integrable_of_le_neg_five_fourths {α : ℝ}
    (hα : α ≤ -(5 / 4 : ℝ)) {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) :
    ¬Integrable (fputMajorantKernel α ξ₀) brillouinMeasure := by
  intro hint
  set x₀ := toIcoTwoPi ξ₀; set ω₀ := fputDispersion ξ₀
  have hx₀_pos : 0 < x₀ := (toIcoTwoPi_pos_iff ξ₀).2 h₀
  have hx₀_lt : x₀ < 2 * Real.pi := toIcoTwoPi_lt_two_pi ξ₀
  have hw₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
  set δ : ℝ := min (x₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hx₀_pos) (by positivity)
  have hδ_lt_x₀ : δ < x₀ := (min_le_left _ _).trans_lt (half_lt_self hx₀_pos)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := min_le_right _ _
  set c₀ := ω₀ ^ (3 / 2 : ℝ) * Real.tan (x₀ / 4) ^ (2 + 2 * α) * (1 / 2 : ℝ) ^ (3 / 2 + 2 * α)
  have htan0_pos : 0 < Real.tan (x₀ / 4) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hc₀_pos : 0 < c₀ := by positivity
  have hlb : ∀ x₂ ∈ Ioo 0 δ,
      c₀ * x₂ ^ (3 / 2 + 2 * α) ≤ fputMajorantKernel α ξ₀ (x₂ : AddCircle (2 * Real.pi)) := by
    intro x₂ hx₂
    set ξ₂ : AddCircle (2 * Real.pi) := (x₂ : AddCircle (2 * Real.pi))
    set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
    set ω₁ := fputDispersion ξ₁; set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion ξ₃
    have hcoe2 : toIcoTwoPi ξ₂ = x₂ :=
      toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, by linarith [hx₂.2, hδ_lt_x₀, hx₀_lt]⟩
    have hw₂_eq : ω₂ = Real.sin (x₂ / 2) := by
      dsimp only [ω₂]; rw [fputDispersion_eq_sin_half, hcoe2]
    have hw₂_pos : 0 < ω₂ := by
      rw [hw₂_eq]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₂.1])
        (by linarith [hx₂.2, hδ_le_pi2])
    have h2 : ξ₂ ≠ 0 := by rw [← toIcoTwoPi_pos_iff, hcoe2]; exact hx₂.1
    have hne : ξ₀ ≠ ξ₂ := fun h ↦ by linarith [show x₀ = x₂ by rw [← hcoe2, ← h], hx₂.2, hδ_lt_x₀]
    obtain ⟨hw₁_pos, hw₃_pos⟩ := resonant_disp_pos h₀ h2 hne
    have h13_eq : ω₁ * ω₃ = |Real.tan ((x₂ - x₀) / 4)| ^ 2 * (ω₀ * ω₂) := by
      rw [sq_abs, ← hcoe2]; exact fputDispersion_mul_resonant_eq ξ₀ ξ₂
    have hIoo_sub : (x₀ - x₂) / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hx₂.2, hδ_lt_x₀], by linarith [hx₂.1, hx₀_lt]⟩
    have hIoo_0 : x₀ / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hx₀_pos], by linarith [hx₀_lt]⟩
    have htan_eq : |Real.tan ((x₂ - x₀) / 4)| = Real.tan ((x₀ - x₂) / 4) := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₂.2, hδ_lt_x₀] : 0 < (x₀ - x₂) / 4)
        (by linarith [hx₂.1, hx₀_lt])
      have hc := Real.cos_pos_of_mem_Ioo hIoo_sub
      rw [show (x₂ - x₀) / 4 = -((x₀ - x₂) / 4) by ring, Real.tan_neg, abs_neg,
        Real.tan_eq_sin_div_cos, abs_of_pos (div_pos hp hc)]
    have htan_pos : 0 < |Real.tan ((x₂ - x₀) / 4)| := by
      rw [htan_eq, Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₂.2, hδ_lt_x₀])
          (by linarith [hx₂.1, hx₀_lt])) (Real.cos_pos_of_mem_Ioo hIoo_sub)
    have hterm1_eq : Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃ * ω₀ ^ (-α) * (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α) =
        ω₀ ^ (3 / 2 : ℝ) * |Real.tan ((x₂ - x₀) / 4)| ^ (2 + 2 * α) * ω₂ ^ (3 / 2 + 2 * α) := by
      have hpow13 : (ω₁ * ω₃) ^ (1 + α) =
          |Real.tan ((x₂ - x₀) / 4)| ^ (2 + 2 * α) * ω₀ ^ (1 + α) * ω₂ ^ (1 + α) := by
        rw [h13_eq, Real.mul_rpow (sq_nonneg _) (mul_pos hw₀ hw₂_pos).le,
          Real.mul_rpow hw₀.le hw₂_pos.le, ← Real.rpow_natCast |Real.tan ((x₂ - x₀) / 4)| 2,
          ← Real.rpow_mul htan_pos.le, show ((2 : ℕ) : ℝ) * (1 + α) = 2 + 2 * α by push_cast; ring,
          ← mul_assoc]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hw₀.le hw₂_pos.le,
        show ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * ω₁ * ω₃ * ω₀ ^ (-α) *
            (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α) =
          (ω₀ ^ (1 / 2 : ℝ) * ω₀ ^ (-α)) * (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ α) *
            (ω₁ * ω₃ * (ω₁ ^ α * ω₃ ^ α)) by ring,
        show ω₁ * ω₃ * (ω₁ ^ α * ω₃ ^ α) = (ω₁ * ω₃) ^ (1 + α) by
          rw [Real.rpow_add (mul_pos hw₁_pos hw₃_pos), Real.rpow_one,
            Real.mul_rpow hw₁_pos.le hw₃_pos.le], hpow13,
        show (ω₀ ^ (1 / 2 : ℝ) * ω₀ ^ (-α)) * (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ α) *
            (|Real.tan ((x₂ - x₀) / 4)| ^ (2 + 2 * α) * ω₀ ^ (1 + α) * ω₂ ^ (1 + α)) =
          (ω₀ ^ (1 / 2 : ℝ) * ω₀ ^ (-α) * ω₀ ^ (1 + α)) *
            |Real.tan ((x₂ - x₀) / 4)| ^ (2 + 2 * α) *
            (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ α * ω₂ ^ (1 + α)) by ring,
        ← Real.rpow_add hw₀, ← Real.rpow_add hw₀, ← Real.rpow_add hw₂_pos, ← Real.rpow_add hw₂_pos,
        show (1 / 2 : ℝ) + -α + (1 + α) = 3 / 2 by ring,
        show (1 / 2 : ℝ) + α + (1 + α) = 3 / 2 + 2 * α by ring]
    have htan_pow := Real.rpow_le_rpow_of_nonpos htan_pos
      (htan_eq ▸ Real.strictMonoOn_tan.monotoneOn hIoo_sub hIoo_0 (by linarith [hx₂.1]))
      (by linarith : 2 + 2 * α ≤ 0)
    have hw2_pow : (1 / 2 : ℝ) ^ (3 / 2 + 2 * α) * x₂ ^ (3 / 2 + 2 * α) ≤ ω₂ ^ (3 / 2 + 2 * α) := by
      have h := Real.rpow_le_rpow_of_nonpos hw₂_pos
        (hw₂_eq ▸ Real.sin_le (by linarith [hx₂.1])) (by linarith : 3 / 2 + 2 * α ≤ 0)
      rwa [show x₂ / 2 = (1 / 2 : ℝ) * x₂ by ring, Real.mul_rpow (by norm_num) hx₂.1.le] at h
    have hx₂_nn : 0 ≤ x₂ := hx₂.1.le
    calc c₀ * x₂ ^ (3 / 2 + 2 * α)
        = ω₀ ^ (3 / 2 : ℝ) * Real.tan (x₀ / 4) ^ (2 + 2 * α) *
            ((1 / 2 : ℝ) ^ (3 / 2 + 2 * α) * x₂ ^ (3 / 2 + 2 * α)) := by dsimp only [c₀]; ring
      _ ≤ ω₀ ^ (3 / 2 : ℝ) * |Real.tan ((x₂ - x₀) / 4)| ^ (2 + 2 * α) *
            ω₂ ^ (3 / 2 + 2 * α) := by gcongr
      _ ≤ fputMajorantKernel α ξ₀ ξ₂ := by
          rw [← hterm1_eq, fputMajorantKernel_def]; dsimp only
          nlinarith [show 0 ≤ ω₀ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₁ ^ α * ω₂ ^ α +
              ω₀ ^ α * ω₁ ^ α * ω₃ ^ α by positivity,
            show 0 ≤ Real.sqrt (ω₀ * ω₂) * ω₁ * ω₃ * ω₀ ^ (-α) by positivity]
  have hfin : ∫⁻ x₂ in Ioo 0 δ, ENNReal.ofReal (c₀ * x₂ ^ (3 / 2 + 2 * α)) ∂volume < ⊤ := by
    have htop : ∫⁻ ξ₂, ‖fputMajorantKernel α ξ₀ ξ₂‖ₑ ∂brillouinMeasure < ⊤ := hint.2
    rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add] at htop
    refine (setLIntegral_mono' measurableSet_Ioo fun x₂ hx₂ ↦ ?_).trans_lt
      ((lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [hδ_le_pi2, Real.pi_pos]))).trans_lt
        htop)
    rw [Real.eNorm_eq_ofReal ((by positivity [hx₂.1.le] : 0 ≤ c₀ * x₂ ^ (3 / 2 + 2 * α)).trans
      (hlb x₂ hx₂))]
    exact ENNReal.ofReal_le_ofReal (hlb x₂ hx₂)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (3 / 2 + 2 * α)) (Ioo 0 δ) volume := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    have hmn : Measurable (fun x : ℝ ↦ ‖x ^ (3 / 2 + 2 * α)‖ₑ) := by fun_prop
    have hmul : ENNReal.ofReal c₀ * ∫⁻ x in Ioo 0 δ, ‖x ^ (3 / 2 + 2 * α)‖ₑ ∂volume < ⊤ := by
      rw [← lintegral_const_mul _ hmn]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).symm.trans_lt hfin
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _), ENNReal.ofReal_mul hc₀_pos.le]
    change ∫⁻ x in Ioo 0 δ, ‖x ^ (3 / 2 + 2 * α)‖ₑ ∂volume < ⊤
    by_contra hnot; rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₀_pos).ne'] at hmul; exact lt_irrefl ⊤ hmul
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos).1 hint_rpow]

/-- Polarized trilinear integrand of the four-phonon kinetic FPUT collision operator. -/
def fputCollisionTrilinearIntegrand (f g h : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
    (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂ - f ξ₀ * g ξ₁ * h ξ₃)

theorem fputCollisionTrilinearIntegrand_def (f g h : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂ =
      let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂ - f ξ₀ * g ξ₁ * h ξ₃) := by
  rfl

@[simp, grind =] theorem fputCollisionTrilinearIntegrand_diag (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputCollisionTrilinearIntegrand f f f ξ₀ ξ₂ = fputCollisionIntegrand f ξ₀ ξ₂ := by
  rw [fputCollisionTrilinearIntegrand_def, fputCollisionIntegrand_def]

/-- Polarized trilinear four-phonon kinetic FPUT collision operator. -/
def fputCollisionTrilinear (f g h : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ ξ₂, fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂ ∂brillouinMeasure

theorem fputCollisionTrilinear_def (f g h : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputCollisionTrilinear f g h ξ₀ =
      ∫ ξ₂, fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem fputCollisionTrilinear_diag (f : AddCircle (2 * Real.pi) → ℝ) :
    fputCollisionTrilinear f f f = fputCollisionOp f := by
  ext ξ₀; rw [fputCollisionTrilinear_def, fputCollisionOp_def]
  simp only [fputCollisionTrilinearIntegrand_diag]

private lemma measurable_fputCollisionTrilinearIntegrand_prod
    {f g h : AddCircle (2 * Real.pi) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) :
    Measurable (Function.uncurry (fputCollisionTrilinearIntegrand f g h)) := by
  have h1 := measurable_fputResonantMap_uncurry
  have h3 := measurable_fputFourthFreq_uncurry
  have hF := Real.continuous_sqrt.measurable.comp measurable_fputDenominatorPlus_uncurry
  have hfst : Measurable (Prod.fst : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi)) := measurable_fst
  have hsnd : Measurable (Prod.snd : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) →
      AddCircle (2 * Real.pi)) := measurable_snd
  have h0 := measurable_fputDispersion.comp hfst
  have h2 := measurable_fputDispersion.comp hsnd
  have hd1 := measurable_fputDispersion.comp h1
  have hd3 := measurable_fputDispersion.comp h3
  have hf0 := hf.comp hfst
  have hf1 := hf.comp h1
  have hg1 := hg.comp h1
  have hg2 := hg.comp hsnd
  have hh2 := hh.comp hsnd
  have hh3 := hh.comp h3
  change Measurable fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
    fputCollisionTrilinearIntegrand f g h p.1 p.2
  dsimp only [fputCollisionTrilinearIntegrand]; fun_prop

private lemma aestronglyMeasurable_fputCollisionTrilinearIntegrand_prod
    {f g h : AddCircle (2 * Real.pi) → ℝ}
    (hf : AEStronglyMeasurable f brillouinMeasure)
    (hg : AEStronglyMeasurable g brillouinMeasure)
    (hh : AEStronglyMeasurable h brillouinMeasure) :
    AEStronglyMeasurable (Function.uncurry (fputCollisionTrilinearIntegrand f g h))
      (brillouinMeasure.prod brillouinMeasure) := by
  refine (measurable_fputCollisionTrilinearIntegrand_prod hf.stronglyMeasurable_mk.measurable
    hg.stronglyMeasurable_mk.measurable hh.stronglyMeasurable_mk.measurable).aestronglyMeasurable
    |>.congr ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf.ae_eq_mk,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg.ae_eq_mk,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hh.ae_eq_mk,
    ae_prod_resonant_map_notMem (ae_iff.1 hf.ae_eq_mk) false,
    ae_prod_resonant_map_notMem (ae_iff.1 hg.ae_eq_mk) false,
    ae_prod_resonant_map_notMem (ae_iff.1 hh.ae_eq_mk) true] with p hf0 hg2 hh2 hf1 hg1 hh3
  simp only [Bool.false_eq_true, ↓reduceIte, not_not] at hf1 hg1 hh3
  dsimp only [Function.uncurry, fputCollisionTrilinearIntegrand]
  rw [hf0, hg2, hh2, hf1, hg1, hh3]

private lemma pointwise_trilinear_integrand_bound {α A B C : ℝ}
    {f g h : AddCircle (2 * Real.pi) → ℝ}
    {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h0 : 0 < fputDispersion ξ₀)
    (hf0 : |f ξ₀| ≤ A * fputDispersion ξ₀ ^ α)
    (hf1 : |f (fputResonantMap ξ₀ ξ₂)| ≤ A * fputDispersion (fputResonantMap ξ₀ ξ₂) ^ α)
    (hg1 : |g (fputResonantMap ξ₀ ξ₂)| ≤ B * fputDispersion (fputResonantMap ξ₀ ξ₂) ^ α)
    (hg2 : |g ξ₂| ≤ B * fputDispersion ξ₂ ^ α) (hh2 : |h ξ₂| ≤ C * fputDispersion ξ₂ ^ α)
    (hh3 : |h (fputFourthFreq ξ₀ ξ₂)| ≤ C * fputDispersion (fputFourthFreq ξ₀ ξ₂) ^ α) :
    |fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂| ≤
      (A * B * C) * fputDispersion ξ₀ ^ α * fputCollisionWeight α ξ₀ ξ₂ := by
  set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion ξ₁
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion ξ₃
  have hker_nn : 0 ≤ ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
    positivity [fputDispersion_nonneg ξ₀, fputDispersion_nonneg ξ₁,
      fputDispersion_nonneg ξ₂, fputDispersion_nonneg ξ₃]
  have hmul3 : ∀ {a b c X Y Z : ℝ}, |a| ≤ X → |b| ≤ Y → |c| ≤ Z →
      |a| * |b| * |c| ≤ X * Y * Z := fun ha hb hc ↦
    mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) hc (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))
  have hbr_le : |f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂ -
      f ξ₀ * g ξ₁ * h ξ₃| ≤ (A * B * C) * (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
        ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α) := by
    have t1 := abs_sub (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃ - f ξ₀ * g ξ₁ * h ξ₂)
      (f ξ₀ * g ξ₁ * h ξ₃)
    have t2 := abs_sub (f ξ₁ * g ξ₂ * h ξ₃ + f ξ₀ * g ξ₂ * h ξ₃) (f ξ₀ * g ξ₁ * h ξ₂)
    have t3 := abs_add_le (f ξ₁ * g ξ₂ * h ξ₃) (f ξ₀ * g ξ₂ * h ξ₃)
    simp only [abs_mul] at t1 t2 t3
    linarith [(hmul3 hf1 hg2 hh3).trans_eq (by ring :
        (A * ω₁ ^ α) * (B * ω₂ ^ α) * (C * ω₃ ^ α) = (A * B * C) * (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α)),
      (hmul3 hf0 hg2 hh3).trans_eq (by ring :
        (A * ω₀ ^ α) * (B * ω₂ ^ α) * (C * ω₃ ^ α) = (A * B * C) * (ω₀ ^ α * ω₂ ^ α * ω₃ ^ α)),
      (hmul3 hf0 hg1 hh2).trans_eq (by ring :
        (A * ω₀ ^ α) * (B * ω₁ ^ α) * (C * ω₂ ^ α) = (A * B * C) * (ω₀ ^ α * ω₁ ^ α * ω₂ ^ α)),
      (hmul3 hf0 hg1 hh3).trans_eq (by ring :
        (A * ω₀ ^ α) * (B * ω₁ ^ α) * (C * ω₃ ^ α) = (A * B * C) * (ω₀ ^ α * ω₁ ^ α * ω₃ ^ α))]
  have hc : ω₀ ^ α * ω₀ ^ (-α) = 1 := by rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
  rw [fputCollisionTrilinearIntegrand_def]; dsimp only; rw [abs_mul, abs_of_nonneg hker_nn]
  refine (mul_le_mul_of_nonneg_left hbr_le hker_nn).trans_eq ?_
  rw [show (ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        ((A * B * C) * (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
          ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α)) =
      (A * B * C) * (ω₀ ^ α * ω₀ ^ (-α)) *
        ((ω₀ * ω₁ * ω₂ * ω₃ / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (ω₁ ^ α * ω₂ ^ α * ω₃ ^ α + ω₀ ^ α * ω₂ ^ α * ω₃ ^ α +
            ω₀ ^ α * ω₁ ^ α * ω₂ ^ α + ω₀ ^ α * ω₁ ^ α * ω₃ ^ α)) by rw [hc]; ring]
  dsimp only [fputCollisionWeight]; ring

private lemma ae_prod_trilinear_integrand_bound {α : ℝ} {f g h : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) (hh : MemWeightedLinfty α h) :
    ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
      ∂(brillouinMeasure.prod brillouinMeasure),
      |fputCollisionTrilinearIntegrand f g h p.1 p.2| ≤
        (weightedLinftyNorm α f * weightedLinftyNorm α g * weightedLinftyNorm α h) *
          fputDispersion p.1 ^ α * fputCollisionWeight α p.1 p.2 := by
  have hbf := ae_abs_le_weightedLinftyNorm_mul_rpow hf
  have hbg := ae_abs_le_weightedLinftyNorm_mul_rpow hg
  have hbh := ae_abs_le_weightedLinftyNorm_mul_rpow hh
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      ae_fputDispersion_pos,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hbf,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hbg,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hbh,
    ae_prod_resonant_map_notMem (ae_iff.1 hbf) false,
    ae_prod_resonant_map_notMem (ae_iff.1 hbg) false,
    ae_prod_resonant_map_notMem (ae_iff.1 hbh) true] with p h0 hf0 hg2 hh2 hf1 hg1 hh3
  simp only [Bool.false_eq_true, ↓reduceIte, not_not] at hf1 hg1 hh3
  exact pointwise_trilinear_integrand_bound h0 hf0 hf1 hg1 hg2 hh2 hh3

private lemma lintegral_enorm_trilinear_le {α K C : ℝ} {f g h : AddCircle (2 * Real.pi) → ℝ}
    {ξ₀ : AddCircle (2 * Real.pi)} (hK : 0 ≤ K)
    (hW : ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂) ∂brillouinMeasure ≤ ENNReal.ofReal C)
    (hslice : ∀ᵐ ξ₂ ∂brillouinMeasure,
      |fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂| ≤
        K * fputDispersion ξ₀ ^ α * fputCollisionWeight α ξ₀ ξ₂) :
    ∫⁻ ξ₂, ‖fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂‖ₑ ∂brillouinMeasure ≤
      ENNReal.ofReal ((C * K) * fputDispersion ξ₀ ^ α) := by
  have hw₀_nn : 0 ≤ fputDispersion ξ₀ ^ α := Real.rpow_nonneg (fputDispersion_nonneg ξ₀) α
  have hm_w : Measurable (fun ξ₂ ↦ ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fputCollisionWeight_uncurry α).comp (measurable_const.prodMk measurable_id))
  calc ∫⁻ ξ₂, ‖fputCollisionTrilinearIntegrand f g h ξ₀ ξ₂‖ₑ ∂brillouinMeasure
      ≤ ∫⁻ ξ₂, ENNReal.ofReal (K * fputDispersion ξ₀ ^ α) *
          ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂) ∂brillouinMeasure :=
        lintegral_mono_ae (hslice.mono fun ξ₂ hξ₂ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hξ₂)
    _ = ENNReal.ofReal (K * fputDispersion ξ₀ ^ α) *
          ∫⁻ ξ₂, ENNReal.ofReal (fputCollisionWeight α ξ₀ ξ₂) ∂brillouinMeasure :=
        lintegral_const_mul _ hm_w
    _ ≤ ENNReal.ofReal (K * fputDispersion ξ₀ ^ α) * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal ((C * K) * fputDispersion ξ₀ ^ α) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Polarized trilinear boundedness on $\omega^\alpha L^\infty(\mathbb{T})$ for $\alpha > -5/4$**.
-/
theorem fputCollisionTrilinear_bounded_weightedLinfty {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g h : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty α f → MemWeightedLinfty α g → MemWeightedLinfty α h →
      MemWeightedLinfty α (fputCollisionTrilinear f g h) ∧
        weightedLinftyNorm α (fputCollisionTrilinear f g h) ≤
          C * weightedLinftyNorm α f * weightedLinftyNorm α g * weightedLinftyNorm α h := by
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_uniform_fputCollisionWeight_bound hα
  refine ⟨C, hC_pos, fun f g h hf hg hh ↦ ?_⟩
  have htril_meas : AEStronglyMeasurable (fputCollisionTrilinear f g h) brillouinMeasure :=
    (aestronglyMeasurable_fputCollisionTrilinearIntegrand_prod hf.1 hg.1 hh.1).integral_prod_right'
  have hNf := weightedLinftyNorm_nonneg α f; have hNg := weightedLinftyNorm_nonneg α g
  have hNh := weightedLinftyNorm_nonneg α h
  refine weightedLinftyNorm_le_of_ae_bound htril_meas (by positivity) ?_
  filter_upwards [ae_ne_zero_brillouinMeasure,
    Measure.ae_ae_of_ae_prod (ae_prod_trilinear_integrand_bound hf hg hh)] with ξ₀ h₀ hslice
  have hw₀_nn : 0 ≤ fputDispersion ξ₀ ^ α := Real.rpow_nonneg (fputDispersion_nonneg ξ₀) α
  have hen := (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_trilinear_le (by positivity) (hC_bound ξ₀ h₀) hslice)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
  exact hen.trans_eq (by ring)

/-- Almost-everywhere congruence of `fputCollisionTrilinear` in all three arguments. -/
theorem fputCollisionTrilinear_congr_ae {f₁ f₂ g₁ g₂ h₁ h₂ : AddCircle (2 * Real.pi) → ℝ}
    (hf : f₁ =ᵐ[brillouinMeasure] f₂) (hg : g₁ =ᵐ[brillouinMeasure] g₂)
    (hh : h₁ =ᵐ[brillouinMeasure] h₂) :
    fputCollisionTrilinear f₁ g₁ h₁ =ᵐ[brillouinMeasure] fputCollisionTrilinear f₂ g₂ h₂ := by
  have hae_prod : ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
      ∂(brillouinMeasure.prod brillouinMeasure),
      fputCollisionTrilinearIntegrand f₁ g₁ h₁ p.1 p.2 =
        fputCollisionTrilinearIntegrand f₂ g₂ h₂ p.1 p.2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hh,
      ae_prod_resonant_map_notMem (ae_iff.1 hf) false,
      ae_prod_resonant_map_notMem (ae_iff.1 hg) false,
      ae_prod_resonant_map_notMem (ae_iff.1 hh) true] with p a b c d e f'
    simp only [Bool.false_eq_true, ↓reduceIte, not_not] at d e f'
    dsimp only [fputCollisionTrilinearIntegrand]; rw [a, b, c, d, e, f']
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with ξ₀ hslice
  exact integral_congr_ae hslice

private lemma fputCollisionTrilinear_integrable_ae {α : ℝ} (hα : -(5 / 4 : ℝ) < α)
    {f g h : AddCircle (2 * Real.pi) → ℝ}
    (hf : MemWeightedLinfty α f) (hg : MemWeightedLinfty α g) (hh : MemWeightedLinfty α h) :
    ∀ᵐ ξ₀ ∂brillouinMeasure,
      Integrable (fputCollisionTrilinearIntegrand f g h ξ₀) brillouinMeasure := by
  obtain ⟨C, _, hC_bound⟩ := exists_uniform_fputCollisionWeight_bound hα
  have hNf := weightedLinftyNorm_nonneg α f; have hNg := weightedLinftyNorm_nonneg α g
  have hNh := weightedLinftyNorm_nonneg α h
  filter_upwards [ae_ne_zero_brillouinMeasure,
    Measure.ae_ae_of_ae_prod (ae_prod_trilinear_integrand_bound hf hg hh),
    (aestronglyMeasurable_fputCollisionTrilinearIntegrand_prod hf.1 hg.1 hh.1).prodMk_left]
    with ξ₀ h₀ hslice hm_slice
  exact ⟨hm_slice, (lintegral_enorm_trilinear_le (by positivity) (hC_bound ξ₀ h₀)
    hslice).trans_lt ENNReal.ofReal_lt_top⟩

/-- **Lemma 8.1 (boundedness of $\mathcal{C}$ on $\omega^\alpha L^\infty(\mathbb{T})$ for
$\alpha > -5/4$)**: there exists $C_\alpha > 0$ such that for all
$f \in \omega^\alpha L^\infty(\mathbb{T})$, $\mathcal{C}(f) \in \omega^\alpha L^\infty(\mathbb{T})$
with $\|\omega^{-\alpha} \mathcal{C}(f)\|_{L^\infty} \le C_\alpha
\|\omega^{-\alpha} f\|_{L^\infty}^3$. -/
theorem fputCollisionOp_bounded_weightedLinfty {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : AddCircle (2 * Real.pi) → ℝ, MemWeightedLinfty α f →
      MemWeightedLinfty α (fputCollisionOp f) ∧
        weightedLinftyNorm α (fputCollisionOp f) ≤ C * weightedLinftyNorm α f ^ 3 := by
  obtain ⟨C, hC_pos, hC⟩ := fputCollisionTrilinear_bounded_weightedLinfty hα
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hC f f f hf hf hf
  rw [fputCollisionTrilinear_diag] at hmem hle
  exact ⟨hmem, hle.trans_eq (by ring)⟩

/-- **Local cubic Lipschitz bound for $\mathcal{C}$ on $\omega^\alpha L^\infty(\mathbb{T})$ for
$\alpha > -5/4$**. -/
theorem fputCollisionOp_lipschitz_weightedLinfty {α : ℝ} (hα : -(5 / 4 : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty α f → MemWeightedLinfty α g →
      weightedLinftyNorm α (fputCollisionOp f - fputCollisionOp g) ≤
        C * (weightedLinftyNorm α f ^ 2 + weightedLinftyNorm α f * weightedLinftyNorm α g +
          weightedLinftyNorm α g ^ 2) * weightedLinftyNorm α (f - g) := by
  obtain ⟨C, hC_pos, hC⟩ := fputCollisionTrilinear_bounded_weightedLinfty hα
  refine ⟨C, hC_pos, fun f g hf hg ↦ ?_⟩
  have hfg : MemWeightedLinfty α (f - g) := hf.sub hg
  have h1 := hC (f - g) f f hfg hf hf
  have h2 := hC g (f - g) f hg hfg hf
  have h3 := hC g g (f - g) hg hg hfg
  have htele_ae : (fputCollisionOp f - fputCollisionOp g) =ᵐ[brillouinMeasure]
      (fputCollisionTrilinear (f - g) f f + fputCollisionTrilinear g (f - g) f +
        fputCollisionTrilinear g g (f - g)) := by
    filter_upwards [fputCollisionTrilinear_integrable_ae hα hf hf hf,
      fputCollisionTrilinear_integrable_ae hα hg hg hg,
      fputCollisionTrilinear_integrable_ae hα hfg hf hf,
      fputCollisionTrilinear_integrable_ae hα hg hfg hf,
      fputCollisionTrilinear_integrable_ae hα hg hg hfg] with ξ₀ hff hgg hi1 hi2 hi3
    simp only [Pi.sub_apply, Pi.add_apply, ← fputCollisionTrilinear_diag,
      fputCollisionTrilinear_def]
    rw [← integral_sub hff hgg, ← integral_add hi1 hi2,
      ← integral_add (f := fun ξ₂ ↦ fputCollisionTrilinearIntegrand (f - g) f f ξ₀ ξ₂ +
        fputCollisionTrilinearIntegrand g (f - g) f ξ₀ ξ₂) (hi1.add hi2) hi3]
    refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
    dsimp only [fputCollisionTrilinearIntegrand, Pi.sub_apply]; ring
  rw [weightedLinftyNorm_congr_ae htele_ae]
  linarith [weightedLinftyNorm_add_le (h1.1.add h2.1) h3.1,
    weightedLinftyNorm_add_le h1.1 h2.1, h1.2, h2.2, h3.2]

end CollisionBoundedness

end Papers.arxiv_2606_01358
