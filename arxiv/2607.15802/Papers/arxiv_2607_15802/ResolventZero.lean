module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15802.ResolventBVP
public import Papers.arxiv_2607_15802.StaticResponse

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity of the Timoshenko Operator Resolvent Set at `s = 0`

Constructs the continuous inverse `(0 • I - A)⁻¹` on `TimoshenkoStateSpace P` and proves
`zero_mem_resolventSet_timoshenkoOperator`, witnessing non-vacuity of
`unique_laplaceBVP_of_resolvent`.

## Main declarations

- `zero_mem_resolventSet_timoshenkoOperator`: `(0 : ℂ) ∈ (timoshenkoOperator P).resolventSet`.

## Source correspondence

- `Preprint.tex:196-211, 345`: `zero_mem_resolventSet_timoshenkoOperator`.

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open Filter MeasureTheory NormedSpace Set Matrix Topology Complex
open scoped InnerProductSpace

private noncomputable def beamIntConst (P : TimoshenkoBeamParams) : ℝ :=
  ‖(indicatorConstLp (2 : ENNReal) MeasurableSet.univ
    (by have := isFiniteMeasure_beamMeasure P; exact measure_ne_top _ _) (1 : ℝ) :
      Lp ℝ 2 (beamMeasure P))‖

private lemma beamIntConst_nonneg (P : TimoshenkoBeamParams) : 0 ≤ beamIntConst P := by
  unfold beamIntConst; exact norm_nonneg _

private lemma norm_intervalIntegral_beam_le (P : TimoshenkoBeamParams) (u : L2Beam P) {a b : ℝ}
    (ha : a ∈ Icc 0 P.length) (hb : b ∈ Icc 0 P.length) :
    ‖∫ t in a..b, (u : ℝ → ℂ) t‖ ≤ beamIntConst P * ‖u‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact this hb ha (le_of_not_ge hab)
  have : IsFiniteMeasure (beamMeasure P) := isFiniteMeasure_beamMeasure P
  have hint_norm : IntegrableOn (fun t ↦ ‖(u : ℝ → ℂ) t‖) (Icc 0 P.length) volume :=
    ((Lp.memLp u).integrable one_le_two).norm
  have hmono : ∫ t in Ioc a b, ‖(u : ℝ → ℂ) t‖ ∂volume ≤
      ∫ t in Icc 0 P.length, ‖(u : ℝ → ℂ) t‖ ∂volume := by
    refine setIntegral_mono_set hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ht ↦ Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self ht))
  have hnorm_le : ‖∫ t in a..b, (u : ℝ → ℂ) t‖ ≤
      ∫ t in Icc 0 P.length, ‖(u : ℝ → ℂ) t‖ ∂volume := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    rw [intervalIntegral.integral_of_le hab]
    exact hmono
  let uAbs : Lp ℝ 2 (beamMeasure P) := (Lp.memLp u).norm.toLp (fun t ↦ ‖(u : ℝ → ℂ) t‖)
  have huAbs_norm : ‖uAbs‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
      eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable]
  have hae_uAbs : (uAbs : ℝ → ℝ) =ᵐ[beamMeasure P] fun t ↦ ‖(u : ℝ → ℂ) t‖ :=
    MemLp.coeFn_toLp _
  let k : Lp ℝ 2 (beamMeasure P) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
  have hk_inner : ⟪k, uAbs⟫_ℝ = ∫ t in Icc 0 P.length, ‖(u : ℝ → ℂ) t‖ ∂volume := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top _ _) uAbs,
      Measure.restrict_univ]
    exact integral_congr_ae hae_uAbs
  have hcs : ∫ t in Icc 0 P.length, ‖(u : ℝ → ℂ) t‖ ∂volume ≤ ‖k‖ * ‖uAbs‖ := by
    rw [← hk_inner]
    exact (Real.le_norm_self _).trans (norm_inner_le_norm k uAbs)
  rw [huAbs_norm] at hcs
  exact hnorm_le.trans hcs

private noncomputable def beamLpConst (P : TimoshenkoBeamParams) : ℝ :=
  ((beamMeasure P Set.univ) ^ ((1 : ℝ) / 2)).toReal

private lemma beamLpConst_nonneg (P : TimoshenkoBeamParams) : 0 ≤ beamLpConst P := by
  unfold beamLpConst; exact ENNReal.toReal_nonneg

private lemma norm_toLp_beam_le {P : TimoshenkoBeamParams} {f : ℝ → ℂ}
    (hf : MemLp f 2 (beamMeasure P)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x ∈ Icc 0 P.length, ‖f x‖ ≤ B) :
    ‖hf.toLp f‖ ≤ beamLpConst P * B := by
  have hae : ∀ᵐ x ∂(beamMeasure P), ‖f x‖ ≤ B * ‖(1 : ℝ)‖ := by
    rw [ae_beamMeasure_iff]
    exact Eventually.of_forall fun x hx ↦ by simpa using hbound x hx
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := beamMeasure P) hf.aestronglyMeasurable hae 2
  have hc : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 (beamMeasure P) =
      (beamMeasure P Set.univ) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by simp)]
    simp
  rw [hc] at he
  have hfin : (beamMeasure P Set.univ) ^ ((1 : ℝ) / 2) ≠ ⊤ := by
    have : IsFiniteMeasure (beamMeasure P) := isFiniteMeasure_beamMeasure P
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
  unfold beamLpConst; ring

private noncomputable def χL (P : TimoshenkoBeamParams) : L2Beam P :=
  (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (P := P) (hL := fun _ ↦ (1 : ℂ)) (hR := fun _ ↦ (0 : ℂ))
    continuousOn_const continuousOn_const).toLp _

private noncomputable def χR (P : TimoshenkoBeamParams) : L2Beam P :=
  (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (P := P) (hL := fun _ ↦ (0 : ℂ)) (hR := fun _ ↦ (1 : ℂ))
    continuousOn_const continuousOn_const).toLp _

private lemma χL_ae (P : TimoshenkoBeamParams) :
    (χL P : ℝ → ℂ) =ᵐ[beamMeasure P] fun t ↦ if t ≤ P.shakerPos then (1 : ℂ) else 0 := by
  unfold χL; exact MemLp.coeFn_toLp _

private lemma χR_ae (P : TimoshenkoBeamParams) :
    (χR P : ℝ → ℂ) =ᵐ[beamMeasure P] fun t ↦ if t ≤ P.shakerPos then (0 : ℂ) else 1 := by
  unfold χR; exact MemLp.coeFn_toLp _

private lemma integral_χL_left (P : TimoshenkoBeamParams) {x : ℝ} (hx : x ∈ Icc 0 P.shakerPos) :
    ∫ t in (0 : ℝ)..x, (χL P : ℝ → ℂ) t = (x : ℂ) := by
  rw [intervalIntegral_piecewise_left (χL_ae P) hx]
  simp

private lemma integral_χL_right (P : TimoshenkoBeamParams) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    ∫ t in x..P.length, (χL P : ℝ → ℂ) t = 0 := by
  rw [intervalIntegral_piecewise_right (χL_ae P) hx]
  simp

private lemma integral_χR_left (P : TimoshenkoBeamParams) {x : ℝ} (hx : x ∈ Icc 0 P.shakerPos) :
    ∫ t in (0 : ℝ)..x, (χR P : ℝ → ℂ) t = 0 := by
  rw [intervalIntegral_piecewise_left (χR_ae P) hx]
  simp

private lemma integral_χR_right (P : TimoshenkoBeamParams) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    ∫ t in x..P.length, (χR P : ℝ → ℂ) t = ((P.length - x : ℝ) : ℂ) := by
  rw [intervalIntegral_piecewise_right (χR_ae P) hx]
  simp [Complex.ofReal_sub]

private lemma integral_ofReal_linear_left (a : ℝ) :
    ∫ t in (0 : ℝ)..a, (t : ℂ) = (a : ℂ) ^ 2 / 2 := by
  rw [intervalIntegral.integral_ofReal, integral_id]
  norm_num

private lemma integral_ofReal_sq_left (a : ℝ) :
    ∫ t in (0 : ℝ)..a, (t : ℂ) ^ 2 / 2 = (a : ℂ) ^ 3 / 6 := by
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2) = fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_div, integral_pow]
  push_cast; ring

private lemma integral_ofReal_shift_right (x ℓ : ℝ) :
    ∫ t in x..ℓ, ((t : ℂ) - (ℓ : ℂ)) = -((x : ℂ) - (ℓ : ℂ)) ^ 2 / 2 := by
  have heq : (fun t : ℝ ↦ (t : ℂ) - (ℓ : ℂ)) = fun t : ℝ ↦ ((t - ℓ : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [heq, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) ℓ, integral_id]
  push_cast; ring

private lemma integral_ofReal_shift_sq_right (x ℓ : ℝ) :
    ∫ t in x..ℓ, ((t : ℂ) - (ℓ : ℂ)) ^ 2 / 2 = -((x : ℂ) - (ℓ : ℂ)) ^ 3 / 6 := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) - (ℓ : ℂ)) ^ 2 / 2) =
      fun t : ℝ ↦ (((t - ℓ) ^ 2 / 2 : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) ℓ, integral_pow]
  push_cast; ring

private noncomputable def fxxHom (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) : L2Beam P :=
  (coeffB P * (η 0 - η 1)) • χL P + (coeffB P * (η 2 - η 3)) • χR P

private noncomputable def dHom (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) :
    TimoshenkoDomainData P :=
  ⟨(TimoshenkoDomainData.mk 0 (fxxHom P η) 0 0 0 0).fxLp, fxxHom P η, η 0, η 2, η 1, η 3⟩

private lemma fxxHom_add (P : TimoshenkoBeamParams) (η₁ η₂ : Fin 4 → ℂ) :
    fxxHom P (η₁ + η₂) = fxxHom P η₁ + fxxHom P η₂ := by
  unfold fxxHom
  simp only [Pi.add_apply]
  have h1 : coeffB P * (η₁ 0 + η₂ 0 - (η₁ 1 + η₂ 1)) =
      coeffB P * (η₁ 0 - η₁ 1) + coeffB P * (η₂ 0 - η₂ 1) := by ring
  have h2 : coeffB P * (η₁ 2 + η₂ 2 - (η₁ 3 + η₂ 3)) =
      coeffB P * (η₁ 2 - η₁ 3) + coeffB P * (η₂ 2 - η₂ 3) := by ring
  rw [h1, h2, add_smul, add_smul]
  abel

private lemma fxxHom_smul (P : TimoshenkoBeamParams) (c : ℂ) (η : Fin 4 → ℂ) :
    fxxHom P (c • η) = c • fxxHom P η := by
  unfold fxxHom
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : coeffB P * (c * η 0 - c * η 1) = c * (coeffB P * (η 0 - η 1)) := by ring
  have h2 : coeffB P * (c * η 2 - c * η 3) = c * (coeffB P * (η 2 - η 3)) := by ring
  rw [h1, h2, smul_add, smul_smul, smul_smul]

private lemma dHom_add (P : TimoshenkoBeamParams) (η₁ η₂ : Fin 4 → ℂ) :
    dHom P (η₁ + η₂) = dHom P η₁ + dHom P η₂ := by
  unfold dHom
  have hsum : TimoshenkoDomainData.mk (P := P) 0 (fxxHom P (η₁ + η₂)) 0 0 0 0 =
      TimoshenkoDomainData.mk 0 (fxxHom P η₁) 0 0 0 0 +
      TimoshenkoDomainData.mk 0 (fxxHom P η₂) 0 0 0 0 := by
    change TimoshenkoDomainData.mk 0 (fxxHom P (η₁ + η₂)) 0 0 0 0 =
      TimoshenkoDomainData.mk (0 + 0) (fxxHom P η₁ + fxxHom P η₂) (0 + 0) (0 + 0) (0 + 0) (0 + 0)
    rw [fxxHom_add]
    simp only [add_zero]
  rw [hsum, TimoshenkoDomainData.fxLp_add]
  change TimoshenkoDomainData.mk _ (fxxHom P (η₁ + η₂)) (η₁ 0 + η₂ 0) (η₁ 2 + η₂ 2)
      (η₁ 1 + η₂ 1) (η₁ 3 + η₂ 3) =
    TimoshenkoDomainData.mk _ (fxxHom P η₁ + fxxHom P η₂) (η₁ 0 + η₂ 0) (η₁ 2 + η₂ 2)
      (η₁ 1 + η₂ 1) (η₁ 3 + η₂ 3)
  rw [fxxHom_add]

private lemma dHom_smul (P : TimoshenkoBeamParams) (c : ℂ) (η : Fin 4 → ℂ) :
    dHom P (c • η) = c • dHom P η := by
  unfold dHom
  have hsm : TimoshenkoDomainData.mk (P := P) 0 (fxxHom P (c • η)) 0 0 0 0 =
      c • TimoshenkoDomainData.mk 0 (fxxHom P η) 0 0 0 0 := by
    change TimoshenkoDomainData.mk 0 (fxxHom P (c • η)) 0 0 0 0 =
      TimoshenkoDomainData.mk (c • 0) (c • fxxHom P η) (c * 0) (c * 0) (c * 0) (c * 0)
    rw [fxxHom_smul, smul_zero, mul_zero]
  rw [hsm, TimoshenkoDomainData.fxLp_smul]
  change TimoshenkoDomainData.mk _ (fxxHom P (c • η)) (c * η 0) (c * η 2) (c * η 1) (c * η 3) =
    TimoshenkoDomainData.mk _ (c • fxxHom P η) (c * η 0) (c * η 2) (c * η 1) (c * η 3)
  rw [fxxHom_smul]

private lemma dHom_fxL (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dHom P η).fxL x = coeffB P * (η 0 - η 1) * (x : ℂ) := by
  rw [TimoshenkoDomainData.fxL_def]
  have hfxx : (dHom P η).fxx = fxxHom P η := rfl
  rw [hfxx]
  unfold fxxHom
  have hx' : x ∈ Icc 0 P.length := Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length) hx
  rw [TimoshenkoDomainData.intervalIntegral_beam_add _ _ TimoshenkoDomainData.zero_mem_beam hx',
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ TimoshenkoDomainData.zero_mem_beam hx',
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ TimoshenkoDomainData.zero_mem_beam hx',
    integral_χL_left P hx, integral_χR_left P hx]
  ring

private lemma dHom_fxR (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dHom P η).fxR x = coeffB P * (η 2 - η 3) * ((x : ℂ) - (P.length : ℂ)) := by
  rw [TimoshenkoDomainData.fxR_def]
  have hfxx : (dHom P η).fxx = fxxHom P η := rfl
  rw [hfxx]
  unfold fxxHom
  have hx' : x ∈ Icc 0 P.length := Icc_subset_Icc_left (le_of_lt P.shakerPos_pos) hx
  rw [TimoshenkoDomainData.intervalIntegral_beam_add _ _ hx' TimoshenkoDomainData.length_mem_beam,
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ hx' TimoshenkoDomainData.length_mem_beam,
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ hx' TimoshenkoDomainData.length_mem_beam,
    integral_χL_right P hx, integral_χR_right P hx]
  push_cast
  ring

private lemma dHom_fL (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dHom P η).fL x = η 1 + coeffB P * (η 0 - η 1) * (x : ℂ) ^ 2 / 2 := by
  rw [TimoshenkoDomainData.fL_def]
  have hf0 : (dHom P η).f₀ = η 1 := rfl
  rw [hf0]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    dHom_fxL P η (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_ofReal_linear_left]
  ring

private lemma dHom_fR (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dHom P η).fR x = η 3 + coeffB P * (η 2 - η 3) * ((x : ℂ) - (P.length : ℂ)) ^ 2 / 2 := by
  rw [TimoshenkoDomainData.fR_def]
  have hfℓ : (dHom P η).fℓ = η 3 := rfl
  rw [hfℓ]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    dHom_fxR P η (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_ofReal_shift_right]
  ring

private lemma dHom_uxL (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dHom P η).uxL x = η 0 + coeffB P * (η 0 - η 1) * (x : ℂ) ^ 2 / 2 := by
  rw [TimoshenkoDomainData.uxL_def]
  have hc1 : (dHom P η).c₁ = η 0 := rfl
  rw [hc1]
  let d0 : TimoshenkoDomainData P := ⟨0, fxxHom P η, 0, 0, 0, 0⟩
  have huxx : (dHom P η).uxx = d0.fxLp := rfl
  rw [huxx, intervalIntegral_piecewise_left d0.fxLp_coeFn hx]
  have hfx_eq : ∀ t ∈ Icc 0 P.shakerPos, d0.fxL t = coeffB P * (η 0 - η 1) * (t : ℂ) := by
    intro t ht
    rw [TimoshenkoDomainData.fxL_def]
    have h0 := dHom_fxL P η ht
    rwa [TimoshenkoDomainData.fxL_def] at h0
  rw [intervalIntegral.integral_congr (fun t ht ↦
    hfx_eq t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_ofReal_linear_left]
  ring

private lemma dHom_uxR (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dHom P η).uxR x = η 2 + coeffB P * (η 2 - η 3) * ((x : ℂ) - (P.length : ℂ)) ^ 2 / 2 := by
  rw [TimoshenkoDomainData.uxR_def]
  have hc2 : (dHom P η).c₂ = η 2 := rfl
  rw [hc2]
  let d0 : TimoshenkoDomainData P := ⟨0, fxxHom P η, 0, 0, 0, 0⟩
  have huxx : (dHom P η).uxx = d0.fxLp := rfl
  rw [huxx, intervalIntegral_piecewise_right d0.fxLp_coeFn hx]
  have hfx_eq : ∀ t ∈ Icc P.shakerPos P.length,
      d0.fxR t = coeffB P * (η 2 - η 3) * ((t : ℂ) - (P.length : ℂ)) := by
    intro t ht
    rw [TimoshenkoDomainData.fxR_def]
    have h0 := dHom_fxR P η ht
    rwa [TimoshenkoDomainData.fxR_def] at h0
  rw [intervalIntegral.integral_congr (fun t ht ↦
    hfx_eq t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_ofReal_shift_right]
  ring

private lemma dHom_uL (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dHom P η).uL x = η 0 * (x : ℂ) + coeffB P * (η 0 - η 1) * (x : ℂ) ^ 3 / 6 := by
  rw [TimoshenkoDomainData.uL_def]
  have heq : (fun t : ℝ ↦ η 0 + coeffB P * (η 0 - η 1) * (t : ℂ) ^ 2 / 2) =
      fun t : ℝ ↦ η 0 + (coeffB P * (η 0 - η 1)) * ((t : ℂ) ^ 2 / 2) := by
    ext t; ring
  rw [intervalIntegral.integral_congr (fun t ht ↦
    dHom_uxL P η (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht))), heq]
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (coeffB P * (η 0 - η 1)) * ((t : ℂ) ^ 2 / 2)) volume 0 x := by
    have hc : Continuous
        (fun t : ℝ ↦ (coeffB P * (η 0 - η 1)) * ((t : ℂ) ^ 2 / 2)) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    Complex.real_smul, sub_zero, integral_ofReal_sq_left]
  ring

private lemma dHom_uR (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dHom P η).uR x =
      η 2 * ((x : ℂ) - (P.length : ℂ)) +
        coeffB P * (η 2 - η 3) * ((x : ℂ) - (P.length : ℂ)) ^ 3 / 6 := by
  rw [TimoshenkoDomainData.uR_def]
  have heq : (fun t : ℝ ↦ η 2 + coeffB P * (η 2 - η 3) * ((t : ℂ) - (P.length : ℂ)) ^ 2 / 2) =
      fun t : ℝ ↦ η 2 + (coeffB P * (η 2 - η 3)) * (((t : ℂ) - (P.length : ℂ)) ^ 2 / 2) := by
    ext t; ring
  rw [intervalIntegral.integral_congr (fun t ht ↦
    dHom_uxR P η (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht))), heq]
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (coeffB P * (η 2 - η 3)) * (((t : ℂ) - (P.length : ℂ)) ^ 2 / 2))
      volume x P.length := by
    have hc : Continuous
        (fun t : ℝ ↦ (coeffB P * (η 2 - η 3)) * (((t : ℂ) - (P.length : ℂ)) ^ 2 / 2)) := by
      fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    Complex.real_smul, integral_ofReal_shift_sq_right]
  push_cast
  ring

private noncomputable def interfaceResidual (P : TimoshenkoBeamParams)
    (d : TimoshenkoDomainData P) : Fin 4 → ℂ :=
  ![d.uL P.shakerPos - d.uR P.shakerPos,
    d.fL P.shakerPos - d.fR P.shakerPos,
    d.fxL P.shakerPos - d.fxR P.shakerPos,
    (P.springStiffness : ℂ) * d.uL P.shakerPos +
      (P.shearStiffness : ℂ) * (d.uxL P.shakerPos - d.uxR P.shakerPos)]

private lemma interfaceResidual_add (P : TimoshenkoBeamParams)
    (d₁ d₂ : TimoshenkoDomainData P) :
    interfaceResidual P (d₁ + d₂) = interfaceResidual P d₁ + interfaceResidual P d₂ := by
  ext i
  fin_cases i <;> dsimp [interfaceResidual]
  · rw [TimoshenkoDomainData.uL_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uR_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.fL_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.fR_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.fxL_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.fxR_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.uL_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uxL_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uxR_add d₁ d₂ TimoshenkoDomainData.shaker_mem_beam]; ring

private lemma interfaceResidual_smul (P : TimoshenkoBeamParams) (c : ℂ)
    (d : TimoshenkoDomainData P) :
    interfaceResidual P (c • d) = c • interfaceResidual P d := by
  ext i
  fin_cases i <;> dsimp [interfaceResidual]
  · rw [TimoshenkoDomainData.uL_smul c d TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uR_smul c d TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.fL_smul c d TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.fR_smul c d TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.fxL_smul c d TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.fxR_smul c d TimoshenkoDomainData.shaker_mem_beam]; ring
  · rw [TimoshenkoDomainData.uL_smul c d TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uxL_smul c d TimoshenkoDomainData.shaker_mem_beam,
      TimoshenkoDomainData.uxR_smul c d TimoshenkoDomainData.shaker_mem_beam]; ring

private lemma interfaceResidual_dHom (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) :
    interfaceResidual P (dHom P η) = (boundaryMatrix P 0).mulVec η := by
  have hL_mem : P.shakerPos ∈ Icc 0 P.shakerPos := ⟨le_of_lt P.shakerPos_pos, le_rfl⟩
  have hR_mem : P.shakerPos ∈ Icc P.shakerPos P.length := ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩
  ext i
  fin_cases i <;>
    simp only [interfaceResidual, boundaryMatrix_def, stateTransition_zero_freq,
      staticTransitionMatrix_def, mulVec, dotProduct, Fin.sum_univ_four,
      dHom_uL P η hL_mem, dHom_uR P η hR_mem, dHom_fL P η hL_mem, dHom_fR P η hR_mem,
      dHom_fxL P η hL_mem, dHom_fxR P η hR_mem, dHom_uxL P η hL_mem, dHom_uxR P η hR_mem] <;>
    dsimp <;> push_cast <;> ring

private lemma dHom_uxL_sub_fL (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dHom P η).uxL x - (dHom P η).fL x = η 0 - η 1 := by
  rw [dHom_uxL P η hx, dHom_fL P η hx]; ring

private lemma dHom_uxR_sub_fR (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dHom P η).uxR x - (dHom P η).fR x = η 2 - η 3 := by
  rw [dHom_uxR P η hx, dHom_fR P η hx]; ring

private lemma dHom_uxLp_sub_fLp (P : TimoshenkoBeamParams) (η : Fin 4 → ℂ) :
    (dHom P η).uxLp - (dHom P η).fLp = (η 0 - η 1) • χL P + (η 2 - η 3) • χR P := by
  apply Lp.ext
  have h1 := TimoshenkoDomainData.uxLp_coeFn (d := dHom P η)
  have h2 := TimoshenkoDomainData.fLp_coeFn (d := dHom P η)
  have hsub := Lp.coeFn_sub (dHom P η).uxLp (dHom P η).fLp
  have hadd := Lp.coeFn_add ((η 0 - η 1) • χL P) ((η 2 - η 3) • χR P)
  have hsm1 := Lp.coeFn_smul (η 0 - η 1) (χL P)
  have hsm2 := Lp.coeFn_smul (η 2 - η 3) (χR P)
  have hχL := χL_ae P
  have hχR := χR_ae P
  simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at h1 h2 hsub hadd hsm1 ⊢
  simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hsm2 hχL hχR
  filter_upwards [h1, h2, hsub, hadd, hsm1, hsm2, hχL, hχR] with t h1t h2t hsubt haddt
    hsm1t hsm2t hLt hRt ht
  rw [hsubt ht, haddt ht]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [h1t ht, h2t ht, hsm1t ht, hsm2t ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hLt ht, hRt ht]
  by_cases hle : t ≤ P.shakerPos
  · simp only [hle, ↓reduceIte, dHom_uxL_sub_fL P η ⟨ht.1, hle⟩]
    ring
  · simp only [hle, ↓reduceIte, dHom_uxR_sub_fR P η ⟨le_of_not_ge hle, ht.2⟩]
    ring

private noncomputable def vIntL (P : TimoshenkoBeamParams) (v₀ : L2Beam P) (x : ℝ) : ℂ :=
  ((P.linearDensity : ℂ) / P.shearStiffness) * ∫ t in (0 : ℝ)..x, (v₀ : ℝ → ℂ) t

private noncomputable def vIntR (P : TimoshenkoBeamParams) (v₀ : L2Beam P) (x : ℝ) : ℂ :=
  -((P.linearDensity : ℂ) / P.shearStiffness) * ∫ t in x..P.length, (v₀ : ℝ → ℂ) t

private lemma continuousOn_vIntL (P : TimoshenkoBeamParams) (v₀ : L2Beam P) :
    ContinuousOn (vIntL P v₀) (Icc 0 P.length) := by
  have := isFiniteMeasure_beamMeasure P
  have hint : IntegrableOn (fun x ↦ (v₀ : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp v₀).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.mul hprim

private lemma continuousOn_vIntR (P : TimoshenkoBeamParams) (v₀ : L2Beam P) :
    ContinuousOn (vIntR P v₀) (Icc 0 P.length) := by
  have := isFiniteMeasure_beamMeasure P
  have hint : IntegrableOn (fun x ↦ (v₀ : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp v₀).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.mul hprim

private noncomputable def vIntLp (P : TimoshenkoBeamParams) (v₀ : L2Beam P) : L2Beam P :=
  (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    ((continuousOn_vIntL P v₀).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P v₀).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _

private lemma vIntL_add (P : TimoshenkoBeamParams) (v₁ v₂ : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc 0 P.length) :
    vIntL P (v₁ + v₂) x = vIntL P v₁ x + vIntL P v₂ x := by
  simp only [vIntL, TimoshenkoDomainData.intervalIntegral_beam_add v₁ v₂
    TimoshenkoDomainData.zero_mem_beam hx]
  ring

private lemma vIntR_add (P : TimoshenkoBeamParams) (v₁ v₂ : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc 0 P.length) :
    vIntR P (v₁ + v₂) x = vIntR P v₁ x + vIntR P v₂ x := by
  simp only [vIntR, TimoshenkoDomainData.intervalIntegral_beam_add v₁ v₂
    hx TimoshenkoDomainData.length_mem_beam]
  ring

private lemma vIntL_smul (P : TimoshenkoBeamParams) (c : ℂ) (v : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc 0 P.length) :
    vIntL P (c • v) x = c * vIntL P v x := by
  simp only [vIntL, TimoshenkoDomainData.intervalIntegral_beam_smul c v
    TimoshenkoDomainData.zero_mem_beam hx]
  ring

private lemma vIntR_smul (P : TimoshenkoBeamParams) (c : ℂ) (v : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc 0 P.length) :
    vIntR P (c • v) x = c * vIntR P v x := by
  simp only [vIntR, TimoshenkoDomainData.intervalIntegral_beam_smul c v
    hx TimoshenkoDomainData.length_mem_beam]
  ring

private lemma vIntLp_add (P : TimoshenkoBeamParams) (v₁ v₂ : L2Beam P) :
    vIntLp P (v₁ + v₂) = vIntLp P v₁ + vIntLp P v₂ := by
  unfold vIntLp
  exact TimoshenkoDomainData.piecewise_toLp_add
    ((continuousOn_vIntL P v₁).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P v₁).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((continuousOn_vIntL P v₂).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P v₂).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((continuousOn_vIntL P (v₁ + v₂)).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P (v₁ + v₂)).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ vIntL_add P v₁ v₂ hx) (fun _ hx ↦ vIntR_add P v₁ v₂ hx)

private lemma vIntLp_smul (P : TimoshenkoBeamParams) (c : ℂ) (v : L2Beam P) :
    vIntLp P (c • v) = c • vIntLp P v := by
  unfold vIntLp
  exact TimoshenkoDomainData.piecewise_toLp_smul c
    ((continuousOn_vIntL P v).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P v).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((continuousOn_vIntL P (c • v)).mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((continuousOn_vIntR P (c • v)).mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ vIntL_smul P c v hx) (fun _ hx ↦ vIntR_smul P c v hx)

private lemma norm_vIntLp_le (P : TimoshenkoBeamParams) (v₀ : L2Beam P) :
    ‖vIntLp P v₀‖ ≤
      beamLpConst P * (‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * beamIntConst P * ‖v₀‖) := by
  unfold vIntLp
  have hB : 0 ≤ ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * beamIntConst P * ‖v₀‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (beamIntConst_nonneg P)) (norm_nonneg _)
  refine norm_toLp_beam_le _ hB fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp only [hle, ↓reduceIte, vIntL, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_intervalIntegral_beam_le P v₀ TimoshenkoDomainData.zero_mem_beam hx) (norm_nonneg _)
  · simp only [hle, ↓reduceIte, vIntR, norm_mul, norm_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_intervalIntegral_beam_le P v₀ hx TimoshenkoDomainData.length_mem_beam) (norm_nonneg _)

private noncomputable def fxxInhom (P : TimoshenkoBeamParams) (v₀ g₀ : L2Beam P) : L2Beam P :=
  -((P.rotaryInertia : ℂ) / P.bendingStiffness) • g₀ - coeffB P • vIntLp P v₀

private noncomputable def dInhom (P : TimoshenkoBeamParams) (v₀ g₀ : L2Beam P) :
    TimoshenkoDomainData P :=
  ⟨(TimoshenkoDomainData.mk 0 (fxxInhom P v₀ g₀) 0 0 0 0).fxLp -
      ((P.linearDensity : ℂ) / P.shearStiffness) • v₀,
    fxxInhom P v₀ g₀, 0, 0, 0, 0⟩

private lemma fxxInhom_add (P : TimoshenkoBeamParams) (v₁ v₂ g₁ g₂ : L2Beam P) :
    fxxInhom P (v₁ + v₂) (g₁ + g₂) = fxxInhom P v₁ g₁ + fxxInhom P v₂ g₂ := by
  unfold fxxInhom
  rw [vIntLp_add, smul_add, smul_add]
  abel

private lemma fxxInhom_smul (P : TimoshenkoBeamParams) (c : ℂ) (v₀ g₀ : L2Beam P) :
    fxxInhom P (c • v₀) (c • g₀) = c • fxxInhom P v₀ g₀ := by
  unfold fxxInhom
  rw [vIntLp_smul, smul_sub, smul_comm c, smul_comm c]

private lemma dInhom_add (P : TimoshenkoBeamParams) (v₁ v₂ g₁ g₂ : L2Beam P) :
    dInhom P (v₁ + v₂) (g₁ + g₂) = dInhom P v₁ g₁ + dInhom P v₂ g₂ := by
  unfold dInhom
  have hsum : TimoshenkoDomainData.mk (P := P) 0 (fxxInhom P (v₁ + v₂) (g₁ + g₂)) 0 0 0 0 =
      TimoshenkoDomainData.mk 0 (fxxInhom P v₁ g₁) 0 0 0 0 +
      TimoshenkoDomainData.mk 0 (fxxInhom P v₂ g₂) 0 0 0 0 := by
    change TimoshenkoDomainData.mk 0 (fxxInhom P (v₁ + v₂) (g₁ + g₂)) 0 0 0 0 =
      TimoshenkoDomainData.mk (0 + 0) (fxxInhom P v₁ g₁ + fxxInhom P v₂ g₂)
        (0 + 0) (0 + 0) (0 + 0) (0 + 0)
    rw [fxxInhom_add]
    simp only [add_zero]
  rw [hsum, TimoshenkoDomainData.fxLp_add]
  change TimoshenkoDomainData.mk _ (fxxInhom P (v₁ + v₂) (g₁ + g₂)) 0 0 0 0 =
    TimoshenkoDomainData.mk (_ + _) (fxxInhom P v₁ g₁ + fxxInhom P v₂ g₂) (0 + 0) (0 + 0)
      (0 + 0) (0 + 0)
  rw [fxxInhom_add, smul_add]
  simp only [add_zero]
  congr 1
  abel

private lemma dInhom_smul (P : TimoshenkoBeamParams) (c : ℂ) (v₀ g₀ : L2Beam P) :
    dInhom P (c • v₀) (c • g₀) = c • dInhom P v₀ g₀ := by
  unfold dInhom
  have hsm : TimoshenkoDomainData.mk (P := P) 0 (fxxInhom P (c • v₀) (c • g₀)) 0 0 0 0 =
      c • TimoshenkoDomainData.mk 0 (fxxInhom P v₀ g₀) 0 0 0 0 := by
    change TimoshenkoDomainData.mk 0 (fxxInhom P (c • v₀) (c • g₀)) 0 0 0 0 =
      TimoshenkoDomainData.mk (c • 0) (c • fxxInhom P v₀ g₀) (c * 0) (c * 0) (c * 0) (c * 0)
    rw [fxxInhom_smul, smul_zero, mul_zero]
  rw [hsm, TimoshenkoDomainData.fxLp_smul]
  change TimoshenkoDomainData.mk _ (fxxInhom P (c • v₀) (c • g₀)) 0 0 0 0 =
    TimoshenkoDomainData.mk (c • _) (c • fxxInhom P v₀ g₀) (c * 0) (c * 0) (c * 0) (c * 0)
  rw [fxxInhom_smul, mul_zero, smul_sub, smul_comm c]

private lemma dInhom_uxL_sub_fL (P : TimoshenkoBeamParams) (v₀ g₀ : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc 0 P.shakerPos) :
    (dInhom P v₀ g₀).uxL x - (dInhom P v₀ g₀).fL x = -vIntL P v₀ x := by
  rw [TimoshenkoDomainData.uxL_def, TimoshenkoDomainData.fL_def]
  have hc1 : (dInhom P v₀ g₀).c₁ = 0 := rfl
  have hf0 : (dInhom P v₀ g₀).f₀ = 0 := rfl
  rw [hc1, hf0, zero_add, zero_add]
  let d0 : TimoshenkoDomainData P := ⟨0, fxxInhom P v₀ g₀, 0, 0, 0, 0⟩
  have huxx : (dInhom P v₀ g₀).uxx =
      d0.fxLp + (-((P.linearDensity : ℂ) / P.shearStiffness)) • v₀ := by
    change d0.fxLp - ((P.linearDensity : ℂ) / P.shearStiffness) • v₀ = _
    rw [sub_eq_add_neg, neg_smul]
  have hx' : x ∈ Icc 0 P.length := Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length) hx
  rw [huxx,
    TimoshenkoDomainData.intervalIntegral_beam_add _ _ TimoshenkoDomainData.zero_mem_beam hx',
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ TimoshenkoDomainData.zero_mem_beam hx',
    intervalIntegral_piecewise_left d0.fxLp_coeFn hx]
  have hfx_eq : ∀ t ∈ Icc 0 P.shakerPos, (dInhom P v₀ g₀).fxL t = d0.fxL t := fun t _ ↦ by
    simp only [TimoshenkoDomainData.fxL_def]; rfl
  rw [intervalIntegral.integral_congr (fun t ht ↦
    hfx_eq t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))]
  simp only [vIntL]; ring

private lemma dInhom_uxR_sub_fR (P : TimoshenkoBeamParams) (v₀ g₀ : L2Beam P) {x : ℝ}
    (hx : x ∈ Icc P.shakerPos P.length) :
    (dInhom P v₀ g₀).uxR x - (dInhom P v₀ g₀).fR x = -vIntR P v₀ x := by
  rw [TimoshenkoDomainData.uxR_def, TimoshenkoDomainData.fR_def]
  have hc2 : (dInhom P v₀ g₀).c₂ = 0 := rfl
  have hfℓ : (dInhom P v₀ g₀).fℓ = 0 := rfl
  rw [hc2, hfℓ, zero_sub, zero_sub]
  let d0 : TimoshenkoDomainData P := ⟨0, fxxInhom P v₀ g₀, 0, 0, 0, 0⟩
  have huxx : (dInhom P v₀ g₀).uxx =
      d0.fxLp + (-((P.linearDensity : ℂ) / P.shearStiffness)) • v₀ := by
    change d0.fxLp - ((P.linearDensity : ℂ) / P.shearStiffness) • v₀ = _
    rw [sub_eq_add_neg, neg_smul]
  have hx' : x ∈ Icc 0 P.length := Icc_subset_Icc_left (le_of_lt P.shakerPos_pos) hx
  rw [huxx,
    TimoshenkoDomainData.intervalIntegral_beam_add _ _ hx' TimoshenkoDomainData.length_mem_beam,
    TimoshenkoDomainData.intervalIntegral_beam_smul _ _ hx' TimoshenkoDomainData.length_mem_beam,
    intervalIntegral_piecewise_right d0.fxLp_coeFn hx]
  have hfx_eq : ∀ t ∈ Icc P.shakerPos P.length, (dInhom P v₀ g₀).fxR t = d0.fxR t := fun t _ ↦ by
    simp only [TimoshenkoDomainData.fxR_def]; rfl
  rw [intervalIntegral.integral_congr (fun t ht ↦
    hfx_eq t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))]
  simp only [vIntR]; ring

private lemma dInhom_uxLp_sub_fLp (P : TimoshenkoBeamParams) (v₀ g₀ : L2Beam P) :
    (dInhom P v₀ g₀).uxLp - (dInhom P v₀ g₀).fLp = -vIntLp P v₀ := by
  apply Lp.ext
  have h1 := TimoshenkoDomainData.uxLp_coeFn (d := dInhom P v₀ g₀)
  have h2 := TimoshenkoDomainData.fLp_coeFn (d := dInhom P v₀ g₀)
  have hsub := Lp.coeFn_sub (dInhom P v₀ g₀).uxLp (dInhom P v₀ g₀).fLp
  have hneg := Lp.coeFn_neg (vIntLp P v₀)
  have hv : (vIntLp P v₀ : ℝ → ℂ) =ᵐ[beamMeasure P]
      fun t ↦ if t ≤ P.shakerPos then vIntL P v₀ t else vIntR P v₀ t := by
    unfold vIntLp; exact MemLp.coeFn_toLp _
  simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at h1 h2 hsub hneg hv ⊢
  filter_upwards [h1, h2, hsub, hneg, hv] with t h1t h2t hsubt hnegt hvt ht
  rw [hsubt ht, hnegt ht]
  simp only [Pi.sub_apply, Pi.neg_apply]
  rw [h1t ht, h2t ht, hvt ht]
  by_cases hle : t ≤ P.shakerPos
  · simp only [hle, ↓reduceIte, dInhom_uxL_sub_fL P v₀ g₀ ⟨ht.1, hle⟩]
  · simp only [hle, ↓reduceIte, dInhom_uxR_sub_fR P v₀ g₀ ⟨le_of_not_ge hle, ht.2⟩]

private lemma norm_data_fx_le {P : TimoshenkoBeamParams} (d : TimoshenkoDomainData P) :
    (∀ x ∈ Icc 0 P.shakerPos, ‖d.fxL x‖ ≤ beamIntConst P * ‖d.fxx‖) ∧
    (∀ x ∈ Icc P.shakerPos P.length, ‖d.fxR x‖ ≤ beamIntConst P * ‖d.fxx‖) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [TimoshenkoDomainData.fxL_def]
    exact norm_intervalIntegral_beam_le P d.fxx TimoshenkoDomainData.zero_mem_beam
      (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length) hx)
  · rw [TimoshenkoDomainData.fxR_def, norm_neg]
    exact norm_intervalIntegral_beam_le P d.fxx
      (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos) hx) TimoshenkoDomainData.length_mem_beam

private lemma norm_data_f_le {P : TimoshenkoBeamParams} (d : TimoshenkoDomainData P)
    (hf0 : d.f₀ = 0) (hfℓ : d.fℓ = 0) :
    (∀ x ∈ Icc 0 P.shakerPos, ‖d.fL x‖ ≤ beamIntConst P * P.length * ‖d.fxx‖) ∧
    (∀ x ∈ Icc P.shakerPos P.length, ‖d.fR x‖ ≤ beamIntConst P * P.length * ‖d.fxx‖) ∧
    ‖d.fLp‖ ≤ beamLpConst P * (beamIntConst P * P.length * ‖d.fxx‖) := by
  obtain ⟨hL, hR⟩ := norm_data_fx_le d
  have h0P : 0 ≤ beamIntConst P * ‖d.fxx‖ := mul_nonneg (beamIntConst_nonneg P) (norm_nonneg _)
  have hfL : ∀ x ∈ Icc 0 P.shakerPos, ‖d.fL x‖ ≤ beamIntConst P * P.length * ‖d.fxx‖ := by
    intro x hx
    rw [TimoshenkoDomainData.fL_def, hf0, zero_add]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := beamIntConst P * ‖d.fxx‖) fun t ht ↦ by
        rw [uIoc_of_le hx.1] at ht
        exact hL t ⟨le_of_lt ht.1, ht.2.trans hx.2⟩
    have hxlen : |x - 0| ≤ P.length := by
      rw [sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans (le_of_lt P.shakerPos_lt_length)
    calc ‖∫ t in (0 : ℝ)..x, d.fxL t‖
        ≤ beamIntConst P * ‖d.fxx‖ * |x - 0| := h1
      _ ≤ beamIntConst P * ‖d.fxx‖ * P.length := mul_le_mul_of_nonneg_left hxlen h0P
      _ = beamIntConst P * P.length * ‖d.fxx‖ := by ring
  have hfR : ∀ x ∈ Icc P.shakerPos P.length, ‖d.fR x‖ ≤ beamIntConst P * P.length * ‖d.fxx‖ := by
    intro x hx
    rw [TimoshenkoDomainData.fR_def, hfℓ, zero_sub, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := P.length)
      (C := beamIntConst P * ‖d.fxx‖) fun t ht ↦ by
        rw [uIoc_of_le hx.2] at ht
        exact hR t ⟨hx.1.trans (le_of_lt ht.1), ht.2⟩
    have hxlen : |P.length - x| ≤ P.length := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith [P.shakerPos_pos, hx.1]
    calc ‖∫ t in x..P.length, d.fxR t‖
        ≤ beamIntConst P * ‖d.fxx‖ * |P.length - x| := h1
      _ ≤ beamIntConst P * ‖d.fxx‖ * P.length := mul_le_mul_of_nonneg_left hxlen h0P
      _ = beamIntConst P * P.length * ‖d.fxx‖ := by ring
  refine ⟨hfL, hfR, ?_⟩
  rw [TimoshenkoDomainData.fLp_def]
  refine norm_toLp_beam_le _
    (mul_nonneg (mul_nonneg (beamIntConst_nonneg P) (le_of_lt P.length_pos)) (norm_nonneg _))
    fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp only [hle, ↓reduceIte]; exact hfL x ⟨hx.1, hle⟩
  · simp only [hle, ↓reduceIte]; exact hfR x ⟨le_of_not_ge hle, hx.2⟩

private lemma norm_data_u_le {P : TimoshenkoBeamParams} (d : TimoshenkoDomainData P)
    (hc1 : d.c₁ = 0) (hc2 : d.c₂ = 0) :
    (∀ x ∈ Icc 0 P.shakerPos, ‖d.uxL x‖ ≤ beamIntConst P * ‖d.uxx‖) ∧
    (∀ x ∈ Icc P.shakerPos P.length, ‖d.uxR x‖ ≤ beamIntConst P * ‖d.uxx‖) ∧
    (∀ x ∈ Icc 0 P.shakerPos, ‖d.uL x‖ ≤ beamIntConst P * P.length * ‖d.uxx‖) ∧
    (∀ x ∈ Icc P.shakerPos P.length, ‖d.uR x‖ ≤ beamIntConst P * P.length * ‖d.uxx‖) ∧
    ‖d.uLp‖ ≤ beamLpConst P * (beamIntConst P * P.length * ‖d.uxx‖) := by
  have huxL : ∀ x ∈ Icc 0 P.shakerPos, ‖d.uxL x‖ ≤ beamIntConst P * ‖d.uxx‖ := fun x hx ↦ by
    rw [TimoshenkoDomainData.uxL_def, hc1, zero_add]
    exact norm_intervalIntegral_beam_le P d.uxx TimoshenkoDomainData.zero_mem_beam
      (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length) hx)
  have huxR : ∀ x ∈ Icc P.shakerPos P.length, ‖d.uxR x‖ ≤ beamIntConst P * ‖d.uxx‖ := by
    intro x hx
    rw [TimoshenkoDomainData.uxR_def, hc2, zero_sub, norm_neg]
    exact norm_intervalIntegral_beam_le P d.uxx
      (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos) hx) TimoshenkoDomainData.length_mem_beam
  have h0P : 0 ≤ beamIntConst P * ‖d.uxx‖ := mul_nonneg (beamIntConst_nonneg P) (norm_nonneg _)
  have huL : ∀ x ∈ Icc 0 P.shakerPos, ‖d.uL x‖ ≤ beamIntConst P * P.length * ‖d.uxx‖ := by
    intro x hx
    rw [TimoshenkoDomainData.uL_def]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := beamIntConst P * ‖d.uxx‖) fun t ht ↦ by
        rw [uIoc_of_le hx.1] at ht; exact huxL t ⟨le_of_lt ht.1, ht.2.trans hx.2⟩
    have hxlen : |x - 0| ≤ P.length := by
      rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans (le_of_lt P.shakerPos_lt_length)
    calc ‖∫ t in (0 : ℝ)..x, d.uxL t‖
        ≤ beamIntConst P * ‖d.uxx‖ * |x - 0| := h1
      _ ≤ beamIntConst P * ‖d.uxx‖ * P.length := mul_le_mul_of_nonneg_left hxlen h0P
      _ = beamIntConst P * P.length * ‖d.uxx‖ := by ring
  have huR : ∀ x ∈ Icc P.shakerPos P.length, ‖d.uR x‖ ≤ beamIntConst P * P.length * ‖d.uxx‖ := by
    intro x hx
    rw [TimoshenkoDomainData.uR_def, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := P.length)
      (C := beamIntConst P * ‖d.uxx‖) fun t ht ↦ by
        rw [uIoc_of_le hx.2] at ht; exact huxR t ⟨hx.1.trans (le_of_lt ht.1), ht.2⟩
    have hxlen : |P.length - x| ≤ P.length := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [P.shakerPos_pos, hx.1]
    calc ‖∫ t in x..P.length, d.uxR t‖
        ≤ beamIntConst P * ‖d.uxx‖ * |P.length - x| := h1
      _ ≤ beamIntConst P * ‖d.uxx‖ * P.length := mul_le_mul_of_nonneg_left hxlen h0P
      _ = beamIntConst P * P.length * ‖d.uxx‖ := by ring
  refine ⟨huxL, huxR, huL, huR, ?_⟩
  rw [TimoshenkoDomainData.uLp_def]
  refine norm_toLp_beam_le _
    (mul_nonneg (mul_nonneg (beamIntConst_nonneg P) (le_of_lt P.length_pos)) (norm_nonneg _))
    fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp only [hle, ↓reduceIte]; exact huL x ⟨hx.1, hle⟩
  · simp only [hle, ↓reduceIte]; exact huR x ⟨le_of_not_ge hle, hx.2⟩

private noncomputable def rhsVec (P : TimoshenkoBeamParams) (y : TimoshenkoStateSpace P) :
    Fin 4 → ℂ :=
  ![0, 0, 0, (P.shakerMass : ℂ) * stateQ y + (P.dampingCoeff : ℂ) * stateP y]

private lemma rhsVec_add (P : TimoshenkoBeamParams) (y₁ y₂ : TimoshenkoStateSpace P) :
    rhsVec P (y₁ + y₂) = rhsVec P y₁ + rhsVec P y₂ := by
  ext i
  fin_cases i
  · simp [rhsVec]
  · simp [rhsVec]
  · simp [rhsVec]
  · simp [rhsVec, stateQ_add, stateP_add]; ring

private lemma rhsVec_smul (P : TimoshenkoBeamParams) (c : ℂ) (y : TimoshenkoStateSpace P) :
    rhsVec P (c • y) = c • rhsVec P y := by
  ext i
  fin_cases i
  · simp [rhsVec]
  · simp [rhsVec]
  · simp [rhsVec]
  · simp [rhsVec, stateQ_smul, stateP_smul]; ring

private noncomputable def ηOfState (P : TimoshenkoBeamParams) (y : TimoshenkoStateSpace P) :
    Fin 4 → ℂ :=
  (boundaryMatrix P 0)⁻¹.mulVec
    (rhsVec P y - interfaceResidual P (dInhom P (stateV y) (stateG y)))

private lemma ηOfState_add (P : TimoshenkoBeamParams) (y₁ y₂ : TimoshenkoStateSpace P) :
    ηOfState P (y₁ + y₂) = ηOfState P y₁ + ηOfState P y₂ := by
  unfold ηOfState
  rw [stateV_add, stateG_add, dInhom_add, interfaceResidual_add, rhsVec_add,
    ← sub_add_sub_comm, mulVec_add]

private lemma ηOfState_smul (P : TimoshenkoBeamParams) (c : ℂ) (y : TimoshenkoStateSpace P) :
    ηOfState P (c • y) = c • ηOfState P y := by
  unfold ηOfState
  rw [stateV_smul, stateG_smul, dInhom_smul, interfaceResidual_smul, rhsVec_smul,
    ← smul_sub, mulVec_smul]

private noncomputable def dataOfState (P : TimoshenkoBeamParams) (y : TimoshenkoStateSpace P) :
    TimoshenkoDomainData P :=
  dHom P (ηOfState P y) + dInhom P (stateV y) (stateG y)

private lemma data_add_add_comm {P : TimoshenkoBeamParams} (a b c d : TimoshenkoDomainData P) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  have h1 : (a + b) + (c + d) =
      ⟨(a.uxx + b.uxx) + (c.uxx + d.uxx), (a.fxx + b.fxx) + (c.fxx + d.fxx),
        (a.c₁ + b.c₁) + (c.c₁ + d.c₁), (a.c₂ + b.c₂) + (c.c₂ + d.c₂),
        (a.f₀ + b.f₀) + (c.f₀ + d.f₀), (a.fℓ + b.fℓ) + (c.fℓ + d.fℓ)⟩ := rfl
  have h2 : (a + c) + (b + d) =
      ⟨(a.uxx + c.uxx) + (b.uxx + d.uxx), (a.fxx + c.fxx) + (b.fxx + d.fxx),
        (a.c₁ + c.c₁) + (b.c₁ + d.c₁), (a.c₂ + c.c₂) + (b.c₂ + d.c₂),
        (a.f₀ + c.f₀) + (b.f₀ + d.f₀), (a.fℓ + c.fℓ) + (b.fℓ + d.fℓ)⟩ := rfl
  rw [h1, h2]
  congr 1 <;> abel

private lemma data_smul_add {P : TimoshenkoBeamParams} (c : ℂ) (a b : TimoshenkoDomainData P) :
    c • (a + b) = c • a + c • b := by
  have h1 : c • (a + b) =
      ⟨c • (a.uxx + b.uxx), c • (a.fxx + b.fxx), c * (a.c₁ + b.c₁), c * (a.c₂ + b.c₂),
        c * (a.f₀ + b.f₀), c * (a.fℓ + b.fℓ)⟩ := rfl
  have h2 : c • a + c • b =
      ⟨c • a.uxx + c • b.uxx, c • a.fxx + c • b.fxx, c * a.c₁ + c * b.c₁,
        c * a.c₂ + c * b.c₂, c * a.f₀ + c * b.f₀, c * a.fℓ + c * b.fℓ⟩ := rfl
  rw [h1, h2]
  congr 1 <;> first | exact smul_add _ _ _ | exact mul_add _ _ _

private lemma dataOfState_add (P : TimoshenkoBeamParams) (y₁ y₂ : TimoshenkoStateSpace P) :
    dataOfState P (y₁ + y₂) = dataOfState P y₁ + dataOfState P y₂ := by
  unfold dataOfState
  rw [ηOfState_add, dHom_add, stateV_add, stateG_add, dInhom_add, data_add_add_comm]

private lemma dataOfState_smul (P : TimoshenkoBeamParams) (c : ℂ) (y : TimoshenkoStateSpace P) :
    dataOfState P (c • y) = c • dataOfState P y := by
  unfold dataOfState
  rw [ηOfState_smul, dHom_smul, stateV_smul, stateG_smul, dInhom_smul, ← data_smul_add]

private noncomputable def resolventZeroFun (P : TimoshenkoBeamParams)
    (y : TimoshenkoStateSpace P) : TimoshenkoStateSpace P :=
  let d := dataOfState P y
  mkState d.uLp (-stateU y) d.fLp (-stateF y) (d.uL P.shakerPos) (-stateP y)

private lemma resolventZeroFun_add (P : TimoshenkoBeamParams) (y₁ y₂ : TimoshenkoStateSpace P) :
    resolventZeroFun P (y₁ + y₂) = resolventZeroFun P y₁ + resolventZeroFun P y₂ := by
  unfold resolventZeroFun
  apply state_ext <;> simp only [stateU_mkState, stateV_mkState, stateF_mkState, stateG_mkState,
    stateP_mkState, stateQ_mkState, stateU_add, stateV_add, stateF_add, stateG_add, stateP_add,
    stateQ_add, dataOfState_add, TimoshenkoDomainData.uLp_add, TimoshenkoDomainData.fLp_add,
    TimoshenkoDomainData.uL_add _ _ TimoshenkoDomainData.shaker_mem_beam, neg_add]

private lemma resolventZeroFun_smul (P : TimoshenkoBeamParams) (c : ℂ)
    (y : TimoshenkoStateSpace P) :
    resolventZeroFun P (c • y) = c • resolventZeroFun P y := by
  unfold resolventZeroFun
  apply state_ext <;> simp only [stateU_mkState, stateV_mkState, stateF_mkState, stateG_mkState,
    stateP_mkState, stateQ_mkState, stateU_smul, stateV_smul, stateF_smul, stateG_smul, stateP_smul,
    stateQ_smul, dataOfState_smul, TimoshenkoDomainData.uLp_smul, TimoshenkoDomainData.fLp_smul,
    TimoshenkoDomainData.uL_smul c _ TimoshenkoDomainData.shaker_mem_beam, smul_neg, mul_neg]

private lemma interfaceResidual_dataOfState (P : TimoshenkoBeamParams)
    (y : TimoshenkoStateSpace P) :
    interfaceResidual P (dataOfState P y) = rhsVec P y := by
  unfold dataOfState
  rw [interfaceResidual_add, interfaceResidual_dHom]
  have hunit : IsUnit (boundaryMatrix P 0).det :=
    isUnit_iff_ne_zero.mpr ((mem_regularFreqSet_iff P 0).mp (zero_mem_regularFreqSet P))
  have hmul : (boundaryMatrix P 0).mulVec (ηOfState P y) =
      rhsVec P y - interfaceResidual P (dInhom P (stateV y) (stateG y)) := by
    unfold ηOfState
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hmul, sub_add_cancel]

private lemma dataOfState_isAdmissible (P : TimoshenkoBeamParams) (y : TimoshenkoStateSpace P) :
    (dataOfState P y).IsAdmissible := by
  have hres := interfaceResidual_dataOfState P y
  have h0 : (interfaceResidual P (dataOfState P y)) 0 = rhsVec P y 0 := congrFun hres 0
  have h1 : (interfaceResidual P (dataOfState P y)) 1 = rhsVec P y 1 := congrFun hres 1
  have h2 : (interfaceResidual P (dataOfState P y)) 2 = rhsVec P y 2 := congrFun hres 2
  dsimp [interfaceResidual, rhsVec] at h0 h1 h2
  rw [TimoshenkoDomainData.isAdmissible_iff]
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private lemma resolventZeroFun_mem_domain (P : TimoshenkoBeamParams)
    (y : TimoshenkoStateSpace P) :
    resolventZeroFun P y ∈ (timoshenkoOperator P).domain := by
  rw [timoshenkoOperator_domain_eq, mem_timoshenkoOperatorDomain_iff]
  refine ⟨dataOfState P y, dataOfState_isAdmissible P y, ?_, ?_, ?_⟩ <;>
    simp [resolventZeroFun]

private lemma apply_resolventZeroFun (P : TimoshenkoBeamParams) (y : TimoshenkoStateSpace P) :
    (0 : ℂ) • resolventZeroFun P y -
      timoshenkoOperator P ⟨resolventZeroFun P y, resolventZeroFun_mem_domain P y⟩ = y := by
  rw [zero_smul, zero_sub]
  have happly := timoshenkoOperator_apply_eq (resolventZeroFun P y) (dataOfState P y)
    (dataOfState_isAdmissible P y) (by simp [resolventZeroFun])
    (by simp [resolventZeroFun]) (by simp [resolventZeroFun])
  have hsub : timoshenkoOperator P ⟨resolventZeroFun P y, resolventZeroFun_mem_domain P y⟩ =
      TimoshenkoDomainData.applyWithData (resolventZeroFun P y) (dataOfState P y) := happly
  rw [hsub]
  have hm : (P.shakerMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shakerMass_pos)
  have hρ : (P.linearDensity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.linearDensity_pos)
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  rw [← neg_one_smul ℂ (TimoshenkoDomainData.applyWithData _ _)]
  apply state_ext <;> simp only [stateU_smul, stateV_smul, stateF_smul, stateG_smul,
    stateP_smul, stateQ_smul, TimoshenkoDomainData.stateU_applyWithData,
    TimoshenkoDomainData.stateV_applyWithData, TimoshenkoDomainData.stateF_applyWithData,
    TimoshenkoDomainData.stateG_applyWithData, TimoshenkoDomainData.stateP_applyWithData,
    TimoshenkoDomainData.stateQ_applyWithData]
  · simp [resolventZeroFun]
  · have huxx : (dataOfState P y).uxx - (dataOfState P y).fxLp =
        (-((P.linearDensity : ℂ) / P.shearStiffness)) • stateV y := by
      let dh0 : TimoshenkoDomainData P := ⟨0, fxxHom P (ηOfState P y), 0, 0, 0, 0⟩
      let di0 : TimoshenkoDomainData P := ⟨0, fxxInhom P (stateV y) (stateG y), 0, 0, 0, 0⟩
      have h1 : (dataOfState P y).uxx =
          dh0.fxLp + (di0.fxLp - ((P.linearDensity : ℂ) / P.shearStiffness) • stateV y) := rfl
      have h2 : (dataOfState P y).fxLp = dh0.fxLp + di0.fxLp := by
        unfold dataOfState
        rw [TimoshenkoDomainData.fxLp_add]
        have ha : (dHom P (ηOfState P y)).fxLp = dh0.fxLp :=
          TimoshenkoDomainData.fxLp_eq_of_fxx_eq rfl
        have hb : (dInhom P (stateV y) (stateG y)).fxLp = di0.fxLp :=
          TimoshenkoDomainData.fxLp_eq_of_fxx_eq rfl
        rw [ha, hb]
      rw [h1, h2, add_sub_add_left_eq_sub, sub_sub_cancel_left, ← neg_smul]
    rw [huxx, smul_smul, smul_smul, mul_assoc]
    have hinv' : (-1 : ℂ) * (((P.shearStiffness : ℂ) / P.linearDensity) *
        -((P.linearDensity : ℂ) / P.shearStiffness)) = 1 := by
      field_simp [hρ, hK]
    rw [hinv', one_smul]
  · simp [resolventZeroFun]
  · have hfxx : (dataOfState P y).fxx =
        fxxHom P (ηOfState P y) + fxxInhom P (stateV y) (stateG y) := rfl
    have huxf : (dataOfState P y).uxLp - (dataOfState P y).fLp =
        ((ηOfState P y 0 - ηOfState P y 1) • χL P + (ηOfState P y 2 - ηOfState P y 3) • χR P) -
          vIntLp P (stateV y) := by
      unfold dataOfState
      rw [TimoshenkoDomainData.uxLp_add, TimoshenkoDomainData.fLp_add, add_sub_add_comm,
        dHom_uxLp_sub_fLp, dInhom_uxLp_sub_fLp]
      abel
    rw [hfxx, huxf]
    unfold fxxHom fxxInhom
    rw [coeffB_def]
    have hgoal :
        (-1 : ℂ) • ((((P.bendingStiffness : ℂ) / P.rotaryInertia) •
              ((-(P.shearStiffness : ℂ) / P.bendingStiffness *
                (ηOfState P y 0 - ηOfState P y 1)) • χL P +
              (-(P.shearStiffness : ℂ) / P.bendingStiffness *
                (ηOfState P y 2 - ηOfState P y 3)) • χR P +
              (-((P.rotaryInertia : ℂ) / P.bendingStiffness) • stateG y -
                (-(P.shearStiffness : ℂ) / P.bendingStiffness) • vIntLp P (stateV y)))) +
            (((P.shearStiffness : ℂ) / P.rotaryInertia) •
              ((ηOfState P y 0 - ηOfState P y 1) • χL P +
                (ηOfState P y 2 - ηOfState P y 3) • χR P - vIntLp P (stateV y)))) =
          ((-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
              (-((P.shearStiffness : ℂ) / P.bendingStiffness) *
                (ηOfState P y 0 - ηOfState P y 1))) +
            (-1 : ℂ) * ((P.shearStiffness : ℂ) / P.rotaryInertia *
              (ηOfState P y 0 - ηOfState P y 1))) • χL P +
          ((-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
              (-((P.shearStiffness : ℂ) / P.bendingStiffness) *
                (ηOfState P y 2 - ηOfState P y 3))) +
            (-1 : ℂ) * ((P.shearStiffness : ℂ) / P.rotaryInertia *
              (ηOfState P y 2 - ηOfState P y 3))) • χR P +
          ((-1 : ℂ) * -((P.bendingStiffness : ℂ) / P.rotaryInertia *
              -((P.shearStiffness : ℂ) / P.bendingStiffness)) +
            (-1 : ℂ) * -((P.shearStiffness : ℂ) / P.rotaryInertia)) • vIntLp P (stateV y) +
          ((-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
              -((P.rotaryInertia : ℂ) / P.bendingStiffness))) • stateG y := by
      module
    have hc1 : (-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
          (-((P.shearStiffness : ℂ) / P.bendingStiffness) * (ηOfState P y 0 - ηOfState P y 1))) +
        (-1 : ℂ) * ((P.shearStiffness : ℂ) / P.rotaryInertia *
          (ηOfState P y 0 - ηOfState P y 1)) = 0 := by
      field_simp [hEI, hIρ]; ring
    have hc2 : (-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
          (-((P.shearStiffness : ℂ) / P.bendingStiffness) * (ηOfState P y 2 - ηOfState P y 3))) +
        (-1 : ℂ) * ((P.shearStiffness : ℂ) / P.rotaryInertia *
          (ηOfState P y 2 - ηOfState P y 3)) = 0 := by
      field_simp [hEI, hIρ]; ring
    have hc3 : (-1 : ℂ) * -((P.bendingStiffness : ℂ) / P.rotaryInertia *
          -((P.shearStiffness : ℂ) / P.bendingStiffness)) +
        (-1 : ℂ) * -((P.shearStiffness : ℂ) / P.rotaryInertia) = 0 := by
      field_simp [hEI, hIρ]; ring
    have hc4 : (-1 : ℂ) * ((P.bendingStiffness : ℂ) / P.rotaryInertia *
        -((P.rotaryInertia : ℂ) / P.bendingStiffness)) = 1 := by
      field_simp [hEI, hIρ]
    rw [hgoal, hc1, hc2, hc3, hc4, zero_smul, zero_smul, zero_smul, one_smul,
      zero_add, zero_add, zero_add]
  · simp [resolventZeroFun]
  · have hres3 := congrFun (interfaceResidual_dataOfState P y) 3
    dsimp [interfaceResidual, rhsVec] at hres3
    simp only [resolventZeroFun, stateP_mkState, stateQ_mkState]
    field_simp [hm]
    linear_combination hres3

private lemma norm_resolventZeroFun_bound (P : TimoshenkoBeamParams) :
    ∃ C : ℝ, ∀ y : TimoshenkoStateSpace P, ‖resolventZeroFun P y‖ ≤ C * ‖y‖ := by
  let cFxx : ℝ := ‖((P.rotaryInertia : ℂ) / P.bendingStiffness)‖ +
    ‖coeffB P‖ * beamLpConst P * ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * beamIntConst P
  let cUxx : ℝ := beamLpConst P * beamIntConst P * cFxx +
    ‖((P.linearDensity : ℂ) / P.shearStiffness)‖
  let cIr : ℝ := 2 * beamIntConst P * P.length * cUxx + 2 * beamIntConst P * P.length * cFxx +
    2 * beamIntConst P * cFxx + 2 * (‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length +
      ‖(P.shearStiffness : ℂ)‖ * beamIntConst P) * cUxx
  let cRhs : ℝ := ‖(P.shakerMass : ℂ)‖ + ‖(P.dampingCoeff : ℂ)‖
  let cEta : ℝ := ∑ j : Fin 4,
    (∑ i : Fin 4, ‖(boundaryMatrix P 0)⁻¹ i j‖) * (cRhs + cIr)
  let cHom : ℝ := ∑ i : Fin 4, ‖(mkState (dHom P (Pi.single i 1)).uLp 0
    (dHom P (Pi.single i 1)).fLp 0 ((dHom P (Pi.single i 1)).uL P.shakerPos) 0 :
      TimoshenkoStateSpace P)‖
  let cIn : ℝ := beamLpConst P * beamIntConst P * P.length * cUxx +
    beamLpConst P * beamIntConst P * P.length * cFxx +
    beamIntConst P * P.length * cUxx + 3
  refine ⟨cHom * cEta + cIn, fun y ↦ ?_⟩
  have hvy : ‖stateV y‖ ≤ ‖y‖ := norm_stateV_le y
  have hgy : ‖stateG y‖ ≤ ‖y‖ := norm_stateG_le y
  let d0 : TimoshenkoDomainData P := ⟨0, fxxInhom P (stateV y) (stateG y), 0, 0, 0, 0⟩
  let di := dInhom P (stateV y) (stateG y)
  have hfxx_le : ‖di.fxx‖ ≤ cFxx * ‖y‖ := by
    have h1 : di.fxx = fxxInhom P (stateV y) (stateG y) := rfl
    rw [h1]
    unfold fxxInhom
    have hv := norm_vIntLp_le P (stateV y)
    have hcoeff_nn : 0 ≤ ‖coeffB P‖ * beamLpConst P *
        ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * beamIntConst P :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (beamLpConst_nonneg P))
        (norm_nonneg _)) (beamIntConst_nonneg P)
    have hpart1 : ‖-((P.rotaryInertia : ℂ) / P.bendingStiffness) • stateG y‖ ≤
        ‖((P.rotaryInertia : ℂ) / P.bendingStiffness)‖ * ‖y‖ := by
      rw [norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_left hgy (norm_nonneg _)
    have hpart2 : ‖coeffB P • vIntLp P (stateV y)‖ ≤
        ‖coeffB P‖ * beamLpConst P * ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ *
          beamIntConst P * ‖y‖ := by
      rw [norm_smul]
      calc ‖coeffB P‖ * ‖vIntLp P (stateV y)‖
          ≤ ‖coeffB P‖ * (beamLpConst P *
              (‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * beamIntConst P * ‖stateV y‖)) :=
            mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = (‖coeffB P‖ * beamLpConst P * ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ *
              beamIntConst P) * ‖stateV y‖ := by ring
        _ ≤ (‖coeffB P‖ * beamLpConst P * ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ *
              beamIntConst P) * ‖y‖ := mul_le_mul_of_nonneg_left hvy hcoeff_nn
    calc ‖-((P.rotaryInertia : ℂ) / P.bendingStiffness) • stateG y -
            coeffB P • vIntLp P (stateV y)‖
        ≤ ‖-((P.rotaryInertia : ℂ) / P.bendingStiffness) • stateG y‖ +
            ‖coeffB P • vIntLp P (stateV y)‖ := norm_sub_le _ _
      _ ≤ ‖((P.rotaryInertia : ℂ) / P.bendingStiffness)‖ * ‖y‖ +
            ‖coeffB P‖ * beamLpConst P * ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ *
              beamIntConst P * ‖y‖ := add_le_add hpart1 hpart2
      _ = cFxx * ‖y‖ := by dsimp [cFxx]; ring
  have hfxLp0 : ‖d0.fxLp‖ ≤ beamLpConst P * (beamIntConst P * ‖di.fxx‖) := by
    obtain ⟨hL0, hR0⟩ := norm_data_fx_le d0
    have hd0fxx : d0.fxx = di.fxx := rfl
    rw [TimoshenkoDomainData.fxLp_def]
    refine norm_toLp_beam_le _ (mul_nonneg (beamIntConst_nonneg P) (norm_nonneg _)) fun x hx ↦ ?_
    by_cases hle : x ≤ P.shakerPos
    · simp only [hle, ↓reduceIte]; exact hd0fxx ▸ hL0 x ⟨hx.1, hle⟩
    · simp only [hle, ↓reduceIte]; exact hd0fxx ▸ hR0 x ⟨le_of_not_ge hle, hx.2⟩
  have huxx_le : ‖di.uxx‖ ≤ cUxx * ‖y‖ := by
    have h1 : di.uxx = d0.fxLp - ((P.linearDensity : ℂ) / P.shearStiffness) • stateV y := rfl
    rw [h1]
    calc ‖d0.fxLp - ((P.linearDensity : ℂ) / P.shearStiffness) • stateV y‖
        ≤ ‖d0.fxLp‖ + ‖((P.linearDensity : ℂ) / P.shearStiffness) • stateV y‖ := norm_sub_le _ _
      _ ≤ beamLpConst P * (beamIntConst P * ‖di.fxx‖) +
            ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * ‖stateV y‖ := by
          rw [norm_smul]; exact add_le_add hfxLp0 le_rfl
      _ ≤ beamLpConst P * (beamIntConst P * (cFxx * ‖y‖)) +
            ‖((P.linearDensity : ℂ) / P.shearStiffness)‖ * ‖y‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfxx_le (beamIntConst_nonneg P))
              (beamLpConst_nonneg P))
            (mul_le_mul_of_nonneg_left hvy (norm_nonneg _))
      _ = cUxx * ‖y‖ := by dsimp [cUxx]; ring
  obtain ⟨hfxL, hfxR⟩ := norm_data_fx_le di
  obtain ⟨hfL, hfR, hfLp⟩ := norm_data_f_le di rfl rfl
  obtain ⟨huxL, huxR, huL, huR, huLp⟩ := norm_data_u_le di rfl rfl
  have hLmem : P.shakerPos ∈ Icc 0 P.shakerPos := ⟨le_of_lt P.shakerPos_pos, le_rfl⟩
  have hRmem : P.shakerPos ∈ Icc P.shakerPos P.length := ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩
  have hbi_nn : 0 ≤ beamIntConst P := beamIntConst_nonneg P
  have hbl_nn : 0 ≤ beamLpConst P := beamLpConst_nonneg P
  have hlen_nn : 0 ≤ P.length := le_of_lt P.length_pos
  have hcFxx_nn : 0 ≤ cFxx := by dsimp [cFxx]; positivity
  have hcUxx_nn : 0 ≤ cUxx := by dsimp [cUxx]; positivity
  have hir_le : ∀ j : Fin 4, ‖interfaceResidual P di j‖ ≤ cIr * ‖y‖ := by
    have ht1 : 0 ≤ beamIntConst P * P.length * cUxx * ‖y‖ := by positivity
    have ht2 : 0 ≤ beamIntConst P * P.length * cFxx * ‖y‖ := by positivity
    have ht3 : 0 ≤ beamIntConst P * cFxx * ‖y‖ := by positivity
    have ht4 : 0 ≤ ‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length * cUxx * ‖y‖ := by
      positivity
    have ht5 : 0 ≤ ‖(P.shearStiffness : ℂ)‖ * beamIntConst P * cUxx * ‖y‖ := by positivity
    have hcIr_eq : cIr * ‖y‖ =
        2 * (beamIntConst P * P.length * cUxx * ‖y‖) +
        2 * (beamIntConst P * P.length * cFxx * ‖y‖) +
        2 * (beamIntConst P * cFxx * ‖y‖) +
        2 * (‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length * cUxx * ‖y‖) +
        2 * (‖(P.shearStiffness : ℂ)‖ * beamIntConst P * cUxx * ‖y‖) := by
      dsimp [cIr]; ring
    intro j
    fin_cases j <;> dsimp [interfaceResidual]
    · have hL : ‖di.uL P.shakerPos‖ ≤ beamIntConst P * P.length * cUxx * ‖y‖ :=
        calc ‖di.uL P.shakerPos‖
            ≤ beamIntConst P * P.length * ‖di.uxx‖ := huL P.shakerPos hLmem
          _ ≤ beamIntConst P * P.length * (cUxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left huxx_le (mul_nonneg hbi_nn hlen_nn)
          _ = beamIntConst P * P.length * cUxx * ‖y‖ := by ring
      have hR : ‖di.uR P.shakerPos‖ ≤ beamIntConst P * P.length * cUxx * ‖y‖ :=
        calc ‖di.uR P.shakerPos‖
            ≤ beamIntConst P * P.length * ‖di.uxx‖ := huR P.shakerPos hRmem
          _ ≤ beamIntConst P * P.length * (cUxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left huxx_le (mul_nonneg hbi_nn hlen_nn)
          _ = beamIntConst P * P.length * cUxx * ‖y‖ := by ring
      calc ‖di.uL P.shakerPos - di.uR P.shakerPos‖
          ≤ ‖di.uL P.shakerPos‖ + ‖di.uR P.shakerPos‖ := norm_sub_le _ _
        _ ≤ 2 * (beamIntConst P * P.length * cUxx * ‖y‖) := by linarith
        _ ≤ cIr * ‖y‖ := by rw [hcIr_eq]; linarith
    · have hL : ‖di.fL P.shakerPos‖ ≤ beamIntConst P * P.length * cFxx * ‖y‖ :=
        calc ‖di.fL P.shakerPos‖
            ≤ beamIntConst P * P.length * ‖di.fxx‖ := hfL P.shakerPos hLmem
          _ ≤ beamIntConst P * P.length * (cFxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left hfxx_le (mul_nonneg hbi_nn hlen_nn)
          _ = beamIntConst P * P.length * cFxx * ‖y‖ := by ring
      have hR : ‖di.fR P.shakerPos‖ ≤ beamIntConst P * P.length * cFxx * ‖y‖ :=
        calc ‖di.fR P.shakerPos‖
            ≤ beamIntConst P * P.length * ‖di.fxx‖ := hfR P.shakerPos hRmem
          _ ≤ beamIntConst P * P.length * (cFxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left hfxx_le (mul_nonneg hbi_nn hlen_nn)
          _ = beamIntConst P * P.length * cFxx * ‖y‖ := by ring
      calc ‖di.fL P.shakerPos - di.fR P.shakerPos‖
          ≤ ‖di.fL P.shakerPos‖ + ‖di.fR P.shakerPos‖ := norm_sub_le _ _
        _ ≤ 2 * (beamIntConst P * P.length * cFxx * ‖y‖) := by linarith
        _ ≤ cIr * ‖y‖ := by rw [hcIr_eq]; linarith
    · have hL := (hfxL P.shakerPos hLmem).trans (mul_le_mul_of_nonneg_left hfxx_le hbi_nn)
      have hR := (hfxR P.shakerPos hRmem).trans (mul_le_mul_of_nonneg_left hfxx_le hbi_nn)
      calc ‖di.fxL P.shakerPos - di.fxR P.shakerPos‖
          ≤ ‖di.fxL P.shakerPos‖ + ‖di.fxR P.shakerPos‖ := norm_sub_le _ _
        _ ≤ 2 * (beamIntConst P * cFxx * ‖y‖) := by linarith
        _ ≤ cIr * ‖y‖ := by rw [hcIr_eq]; linarith
    · have hU : ‖di.uL P.shakerPos‖ ≤ beamIntConst P * P.length * cUxx * ‖y‖ :=
        calc ‖di.uL P.shakerPos‖
            ≤ beamIntConst P * P.length * ‖di.uxx‖ := huL P.shakerPos hLmem
          _ ≤ beamIntConst P * P.length * (cUxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left huxx_le (mul_nonneg hbi_nn hlen_nn)
          _ = beamIntConst P * P.length * cUxx * ‖y‖ := by ring
      have hUL := (huxL P.shakerPos hLmem).trans (mul_le_mul_of_nonneg_left huxx_le hbi_nn)
      have hUR := (huxR P.shakerPos hRmem).trans (mul_le_mul_of_nonneg_left huxx_le hbi_nn)
      have h1 : ‖(P.springStiffness : ℂ) * di.uL P.shakerPos‖ ≤
          ‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length * cUxx * ‖y‖ :=
        calc ‖(P.springStiffness : ℂ) * di.uL P.shakerPos‖
            = ‖(P.springStiffness : ℂ)‖ * ‖di.uL P.shakerPos‖ := norm_mul _ _
          _ ≤ ‖(P.springStiffness : ℂ)‖ * (beamIntConst P * P.length * cUxx * ‖y‖) :=
              mul_le_mul_of_nonneg_left hU (norm_nonneg _)
          _ = ‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length * cUxx * ‖y‖ := by ring
      have h2 : ‖(P.shearStiffness : ℂ) * (di.uxL P.shakerPos - di.uxR P.shakerPos)‖ ≤
          2 * (‖(P.shearStiffness : ℂ)‖ * beamIntConst P * cUxx * ‖y‖) := by
        rw [norm_mul]
        calc ‖(P.shearStiffness : ℂ)‖ * ‖di.uxL P.shakerPos - di.uxR P.shakerPos‖
            ≤ ‖(P.shearStiffness : ℂ)‖ * (‖di.uxL P.shakerPos‖ + ‖di.uxR P.shakerPos‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ ‖(P.shearStiffness : ℂ)‖ *
                (beamIntConst P * (cUxx * ‖y‖) + beamIntConst P * (cUxx * ‖y‖)) :=
              mul_le_mul_of_nonneg_left (add_le_add hUL hUR) (norm_nonneg _)
          _ = 2 * (‖(P.shearStiffness : ℂ)‖ * beamIntConst P * cUxx * ‖y‖) := by ring
      calc ‖(P.springStiffness : ℂ) * di.uL P.shakerPos +
              (P.shearStiffness : ℂ) * (di.uxL P.shakerPos - di.uxR P.shakerPos)‖
          ≤ ‖(P.springStiffness : ℂ) * di.uL P.shakerPos‖ +
              ‖(P.shearStiffness : ℂ) * (di.uxL P.shakerPos - di.uxR P.shakerPos)‖ :=
            norm_add_le _ _
        _ ≤ ‖(P.springStiffness : ℂ)‖ * beamIntConst P * P.length * cUxx * ‖y‖ +
              2 * (‖(P.shearStiffness : ℂ)‖ * beamIntConst P * cUxx * ‖y‖) := add_le_add h1 h2
        _ ≤ cIr * ‖y‖ := by rw [hcIr_eq]; linarith
  have hrhs_le : ∀ j : Fin 4, ‖rhsVec P y j‖ ≤ cRhs * ‖y‖ := by
    intro j
    fin_cases j <;> dsimp [rhsVec]
    · rw [norm_zero]; exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg y)
    · rw [norm_zero]; exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg y)
    · rw [norm_zero]; exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg y)
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hqy := norm_stateQ_le y; have hpy := norm_stateP_le y
      have hm_le := mul_le_mul_of_nonneg_left hqy (norm_nonneg (P.shakerMass : ℂ))
      have hd_le := mul_le_mul_of_nonneg_left hpy (norm_nonneg (P.dampingCoeff : ℂ))
      dsimp [cRhs]
      linarith
  have heta_sum : ∑ i : Fin 4, ‖ηOfState P y i‖ ≤ cEta * ‖y‖ := by
    have hsingle : ∀ i : Fin 4,
        ‖ηOfState P y i‖ ≤ ∑ j : Fin 4, ‖(boundaryMatrix P 0)⁻¹ i j‖ * ((cRhs + cIr) * ‖y‖) := by
      intro i
      unfold ηOfState
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [hrhs_le j, hir_le j])
    calc ∑ i : Fin 4, ‖ηOfState P y i‖
        ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖(boundaryMatrix P 0)⁻¹ i j‖ * ((cRhs + cIr) * ‖y‖) :=
          Finset.sum_le_sum fun i _ ↦ hsingle i
      _ = ∑ j : Fin 4, (∑ i : Fin 4, ‖(boundaryMatrix P 0)⁻¹ i j‖) * ((cRhs + cIr) * ‖y‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ = cEta * ‖y‖ := by simp only [cEta, Finset.sum_mul, mul_assoc]
  let R_hom : (Fin 4 → ℂ) →ₗ[ℂ] TimoshenkoStateSpace P :=
    { toFun := fun η ↦ mkState (dHom P η).uLp 0 (dHom P η).fLp 0 ((dHom P η).uL P.shakerPos) 0
      map_add' := fun η₁ η₂ ↦ by
        apply state_ext <;> simp [dHom_add, TimoshenkoDomainData.uLp_add,
          TimoshenkoDomainData.fLp_add,
          TimoshenkoDomainData.uL_add _ _ TimoshenkoDomainData.shaker_mem_beam]
      map_smul' := fun c η ↦ by
        apply state_ext <;> simp [dHom_smul, TimoshenkoDomainData.uLp_smul,
          TimoshenkoDomainData.fLp_smul,
          TimoshenkoDomainData.uL_smul c _ TimoshenkoDomainData.shaker_mem_beam] }
  let R_in : TimoshenkoStateSpace P :=
    mkState di.uLp (-stateU y) di.fLp (-stateF y) (di.uL P.shakerPos) (-stateP y)
  have hsplit : resolventZeroFun P y = R_hom (ηOfState P y) + R_in := by
    unfold resolventZeroFun dataOfState
    dsimp only [R_hom, R_in, di]
    apply state_ext <;> simp [TimoshenkoDomainData.uLp_add, TimoshenkoDomainData.fLp_add,
      TimoshenkoDomainData.uL_add _ _ TimoshenkoDomainData.shaker_mem_beam]
  have hhom_le : ‖R_hom (ηOfState P y)‖ ≤ cHom * cEta * ‖y‖ := by
    have hdecomp : ηOfState P y = ∑ i : Fin 4, ηOfState P y i • Pi.single i (1 : ℂ) :=
      pi_eq_sum_univ' (ηOfState P y)
    conv_lhs => rw [hdecomp, map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_smul, norm_smul]
    calc ∑ i : Fin 4, ‖ηOfState P y i‖ * ‖R_hom (Pi.single i 1)‖
        ≤ ∑ i : Fin 4, ‖ηOfState P y i‖ * cHom := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ norm_nonneg (R_hom (Pi.single k 1)))
              (Finset.mem_univ i)) (norm_nonneg _)
      _ = (∑ i : Fin 4, ‖ηOfState P y i‖) * cHom := (Finset.sum_mul _ _ _).symm
      _ ≤ (cEta * ‖y‖) * cHom :=
          mul_le_mul_of_nonneg_right heta_sum (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = cHom * cEta * ‖y‖ := by ring
  have hin_le : ‖R_in‖ ≤ cIn * ‖y‖ := by
    refine (norm_mkState_le _ _ _ _ _ _).trans ?_
    simp only [norm_neg]
    have h1 := norm_stateU_le y; have h2 := norm_stateF_le y; have h3 := norm_stateP_le y
    have h4 : ‖di.uLp‖ ≤ beamLpConst P * beamIntConst P * P.length * cUxx * ‖y‖ :=
      calc ‖di.uLp‖
          ≤ beamLpConst P * (beamIntConst P * P.length * ‖di.uxx‖) := huLp
        _ ≤ beamLpConst P * (beamIntConst P * P.length * (cUxx * ‖y‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left huxx_le (mul_nonneg hbi_nn hlen_nn)) hbl_nn
        _ = beamLpConst P * beamIntConst P * P.length * cUxx * ‖y‖ := by ring
    have h5 : ‖di.fLp‖ ≤ beamLpConst P * beamIntConst P * P.length * cFxx * ‖y‖ :=
      calc ‖di.fLp‖
          ≤ beamLpConst P * (beamIntConst P * P.length * ‖di.fxx‖) := hfLp
        _ ≤ beamLpConst P * (beamIntConst P * P.length * (cFxx * ‖y‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfxx_le (mul_nonneg hbi_nn hlen_nn)) hbl_nn
        _ = beamLpConst P * beamIntConst P * P.length * cFxx * ‖y‖ := by ring
    have h6 : ‖di.uL P.shakerPos‖ ≤ beamIntConst P * P.length * cUxx * ‖y‖ :=
      calc ‖di.uL P.shakerPos‖
          ≤ beamIntConst P * P.length * ‖di.uxx‖ := huL P.shakerPos hLmem
        _ ≤ beamIntConst P * P.length * (cUxx * ‖y‖) :=
            mul_le_mul_of_nonneg_left huxx_le (mul_nonneg hbi_nn hlen_nn)
        _ = beamIntConst P * P.length * cUxx * ‖y‖ := by ring
    dsimp [cIn]
    linarith
  rw [hsplit]
  calc ‖R_hom (ηOfState P y) + R_in‖
      ≤ ‖R_hom (ηOfState P y)‖ + ‖R_in‖ := norm_add_le _ _
    _ ≤ cHom * cEta * ‖y‖ + cIn * ‖y‖ := add_le_add hhom_le hin_le
    _ = (cHom * cEta + cIn) * ‖y‖ := by ring

private lemma timoshenkoOperator_eq_zero_imp (P : TimoshenkoBeamParams)
    (x : (timoshenkoOperator P).domain) (hx : timoshenkoOperator P x = 0) :
    (x : TimoshenkoStateSpace P) = 0 := by
  have hmem : (x : TimoshenkoStateSpace P) ∈ timoshenkoOperatorDomain P :=
    (timoshenkoOperator_domain_eq P) ▸ x.2
  obtain ⟨d, hadm, hu, hf, hp⟩ :=
    (mem_timoshenkoOperatorDomain_iff (x : TimoshenkoStateSpace P)).mp hmem
  have happly : TimoshenkoDomainData.applyWithData (x : TimoshenkoStateSpace P) d = 0 := by
    rw [← timoshenkoOperator_apply_eq (x : TimoshenkoStateSpace P) d hadm hu hf hp]
    exact hx
  have hv : stateV (x : TimoshenkoStateSpace P) = 0 := by
    have := congrArg stateU happly; simpa using this
  have hg : stateG (x : TimoshenkoStateSpace P) = 0 := by
    have := congrArg stateF happly; simpa using this
  have hq : stateQ (x : TimoshenkoStateSpace P) = 0 := by
    have := congrArg stateP happly; simpa using this
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hρ : (P.linearDensity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.linearDensity_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  have huxx : d.uxx = d.fxLp := by
    have hV0 := congrArg stateV happly
    simp only [TimoshenkoDomainData.stateV_applyWithData, stateV_zero] at hV0
    have hc : ((P.shearStiffness : ℂ) / P.linearDensity) ≠ 0 := div_ne_zero hK hρ
    exact sub_eq_zero.mp ((smul_eq_zero.mp hV0).resolve_left hc)
  have hux_sub : d.uxLp - d.fLp = (d.c₁ - d.f₀) • χL P + (d.c₂ - d.fℓ) • χR P := by
    apply Lp.ext
    have h1 := TimoshenkoDomainData.uxLp_coeFn (d := d)
    have h2 := TimoshenkoDomainData.fLp_coeFn (d := d)
    have hsub := Lp.coeFn_sub d.uxLp d.fLp
    have hadd := Lp.coeFn_add ((d.c₁ - d.f₀) • χL P) ((d.c₂ - d.fℓ) • χR P)
    have hsm1 := Lp.coeFn_smul (d.c₁ - d.f₀) (χL P)
    have hsm2 := Lp.coeFn_smul (d.c₂ - d.fℓ) (χR P)
    have hχL := χL_ae P; have hχR := χR_ae P
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at h1 h2 hsub hadd hsm1 ⊢
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hsm2 hχL hχR
    filter_upwards [h1, h2, hsub, hadd, hsm1, hsm2, hχL, hχR] with t h1t h2t hsubt haddt
      hsm1t hsm2t hLt hRt ht
    rw [hsubt ht, haddt ht]; simp only [Pi.sub_apply, Pi.add_apply]
    rw [h1t ht, h2t ht, hsm1t ht, hsm2t ht]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [hLt ht, hRt ht]
    by_cases hle : t ≤ P.shakerPos
    · simp only [hle, ↓reduceIte, TimoshenkoDomainData.uxL_def, TimoshenkoDomainData.fL_def, huxx,
        intervalIntegral_piecewise_left d.fxLp_coeFn ⟨ht.1, hle⟩]
      ring
    · simp only [hle, ↓reduceIte, TimoshenkoDomainData.uxR_def, TimoshenkoDomainData.fR_def, huxx,
        intervalIntegral_piecewise_right d.fxLp_coeFn ⟨le_of_not_ge hle, ht.2⟩]
      ring
  let η : Fin 4 → ℂ := ![d.c₁, d.f₀, d.c₂, d.fℓ]
  have hfxx_eq : d.fxx = fxxHom P η := by
    have hG0 := congrArg stateG happly
    simp only [TimoshenkoDomainData.stateG_applyWithData, stateG_zero] at hG0
    have h1 : d.fxx = -((P.shearStiffness : ℂ) / P.bendingStiffness) • (d.uxLp - d.fLp) := by
      have hsc := congrArg (((P.rotaryInertia : ℂ) / P.bendingStiffness) • ·) hG0
      simp only [smul_add, smul_smul, smul_zero] at hsc
      have hinv1 : ((P.rotaryInertia : ℂ) / P.bendingStiffness) *
          ((P.bendingStiffness : ℂ) / P.rotaryInertia) = 1 := by field_simp [hEI, hIρ]
      have hinv2 : ((P.rotaryInertia : ℂ) / P.bendingStiffness) *
          ((P.shearStiffness : ℂ) / P.rotaryInertia) =
          (P.shearStiffness : ℂ) / P.bendingStiffness := by field_simp [hEI, hIρ]
      rw [hinv1, hinv2, one_smul, add_eq_zero_iff_eq_neg, ← neg_smul] at hsc
      exact hsc
    rw [h1, hux_sub, smul_add, smul_smul, smul_smul]
    unfold fxxHom
    dsimp [η]
    simp only [coeffB_def, neg_div]
  have hd_eq : d = dHom P η := by
    have hfxLp_eq : d.fxLp = (dHom P η).fxLp :=
      TimoshenkoDomainData.fxLp_eq_of_fxx_eq hfxx_eq
    have hfxLp_hom : (dHom P η).fxLp =
        (TimoshenkoDomainData.mk (P := P) 0 (fxxHom P η) 0 0 0 0).fxLp :=
      TimoshenkoDomainData.fxLp_eq_of_fxx_eq rfl
    cases d with | mk uxx fxx c₁ c₂ f₀ fℓ =>
    dsimp only at huxx hfxx_eq hfxLp_eq
    have huxx' : uxx = (TimoshenkoDomainData.mk (P := P) 0 (fxxHom P η) 0 0 0 0).fxLp :=
      huxx.trans (hfxLp_eq.trans hfxLp_hom)
    rw [huxx', hfxx_eq]
    rfl
  have hres0 : interfaceResidual P d = 0 := by
    rw [TimoshenkoDomainData.isAdmissible_iff] at hadm
    have hQ0 := congrArg stateQ happly
    simp only [TimoshenkoDomainData.stateQ_applyWithData, stateQ_zero, hp, hq, mul_zero,
      sub_zero] at hQ0
    have h3 : (P.springStiffness : ℂ) * d.uL P.shakerPos +
        (P.shearStiffness : ℂ) * (d.uxL P.shakerPos - d.uxR P.shakerPos) = 0 := by
      have hm : (P.shakerMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shakerMass_pos)
      have hmul := congrArg ((P.shakerMass : ℂ) * ·) hQ0
      field_simp [hm] at hmul
      linear_combination -hmul
    ext i
    fin_cases i <;> dsimp [interfaceResidual]
    · exact sub_eq_zero.mpr hadm.1
    · exact sub_eq_zero.mpr hadm.2.1
    · exact sub_eq_zero.mpr hadm.2.2
    · exact h3
  have hη0 : η = 0 := by
    rw [hd_eq, interfaceResidual_dHom] at hres0
    exact Matrix.eq_zero_of_mulVec_eq_zero
      ((mem_regularFreqSet_iff P 0).mp (zero_mem_regularFreqSet P)) hres0
  have hc1 : d.c₁ = 0 := congrFun hη0 0
  have hf0 : d.f₀ = 0 := congrFun hη0 1
  have hc2 : d.c₂ = 0 := congrFun hη0 2
  have hfℓ : d.fℓ = 0 := congrFun hη0 3
  have hfxx0 : d.fxx = 0 := by rw [hfxx_eq, hη0]; unfold fxxHom; simp
  have hfxLp0 : d.fxLp = 0 :=
    (TimoshenkoDomainData.fxLp_eq_of_fxx_eq hfxx0).trans TimoshenkoDomainData.fxLp_zero
  have huxx0 : d.uxx = 0 := huxx.trans hfxLp0
  have hd0 : d = 0 := by
    cases d; dsimp only at huxx0 hfxx0 hc1 hc2 hf0 hfℓ; subst huxx0 hfxx0 hc1 hc2 hf0 hfℓ; rfl
  apply state_ext <;> simp only [stateU_zero, stateV_zero, stateF_zero, stateG_zero,
    stateP_zero, stateQ_zero]
  · rw [hu, hd0, TimoshenkoDomainData.uLp_zero]
  · exact hv
  · rw [hf, hd0, TimoshenkoDomainData.fLp_zero]
  · exact hg
  · rw [hp, hd0, TimoshenkoDomainData.uL_zero TimoshenkoDomainData.shaker_mem_beam]
  · exact hq

/-- Non-vacuity witness for `unique_laplaceBVP_of_resolvent`: the static frequency `0 : ℂ` belongs
to the resolvent set of `timoshenkoOperator P`. -/
theorem zero_mem_resolventSet_timoshenkoOperator (P : TimoshenkoBeamParams) :
    (0 : ℂ) ∈ (timoshenkoOperator P).resolventSet := by
  let Rlin : TimoshenkoStateSpace P →ₗ[ℂ] TimoshenkoStateSpace P :=
    { toFun := resolventZeroFun P
      map_add' := resolventZeroFun_add P
      map_smul' := resolventZeroFun_smul P }
  obtain ⟨C, hC⟩ := norm_resolventZeroFun_bound P
  let R : TimoshenkoStateSpace P →L[ℂ] TimoshenkoStateSpace P := Rlin.mkContinuous C hC
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R)
    { mem_domain := fun y ↦ resolventZeroFun_mem_domain P y
      smul_sub_apply := fun y ↦ apply_resolventZeroFun P y
      apply_smul_sub := fun x ↦ ?_ }
  let y : TimoshenkoStateSpace P := (0 : ℂ) • (x : TimoshenkoStateSpace P) - timoshenkoOperator P x
  have hmemy : R y ∈ (timoshenkoOperator P).domain := resolventZeroFun_mem_domain P y
  have hright := apply_resolventZeroFun P y
  have hAeq : timoshenkoOperator P ⟨R y, hmemy⟩ = timoshenkoOperator P x := by
    have h0 : -timoshenkoOperator P ⟨R y, hmemy⟩ = -timoshenkoOperator P x := by
      have h' := hright
      rw [zero_smul, zero_sub] at h'
      change -timoshenkoOperator P ⟨R y, hmemy⟩ = y at h'
      rw [h']
      simp [y]
    exact neg_inj.mp h0
  have hzero : timoshenkoOperator P (⟨R y, hmemy⟩ - x) = 0 :=
    (map_sub (timoshenkoOperator P).toFun ⟨R y, hmemy⟩ x).trans (sub_eq_zero.mpr hAeq)
  have himp := timoshenkoOperator_eq_zero_imp P (⟨R y, hmemy⟩ - x) hzero
  exact sub_eq_zero.mp himp

example (P : TimoshenkoBeamParams) :
    (∀ U : ℂ, ∃ sol : LaplaceBVP P 0 U, ∀ sol' : LaplaceBVP P 0 U,
      (∀ x ∈ Icc 0 P.shakerPos, sol'.wL x = sol.wL x ∧ sol'.ψL x = sol.ψL x) ∧
      (∀ x ∈ Icc P.shakerPos P.length, sol'.wR x = sol.wR x ∧ sol'.ψR x = sol.ψR x)) ∧
      (0 : ℂ) ∈ regularFreqSet P :=
  unique_laplaceBVP_of_resolvent P (zero_mem_resolventSet_timoshenkoOperator P)

end Papers.arxiv_2607_15802

end
