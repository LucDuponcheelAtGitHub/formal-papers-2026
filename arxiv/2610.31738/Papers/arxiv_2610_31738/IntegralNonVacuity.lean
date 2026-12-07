module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.Homogenization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Section 2.2–2.3 Joint Non-Vacuity for Integral Theorems

Constructs an explicit smooth compactly supported standing-wave configuration on `[0, 1]³`
simultaneously satisfying every hypothesis of `integral2_thirdGradEnergy_eq_secondGradEnergy`
and `boussinesq_action_identity` (`main_text.tex:388–482`).

## Main declarations
- `Papers.«arxiv-2610.31738».nonvacuity_secondGrad_and_boussinesq_action`: joint non-vacuity
  witness for the spatial integration-by-parts and Boussinesq action theorems.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Sections 2.2–2.3
  (lines 388–482).
-/

public section

namespace Papers.arxiv_2610_31738

open MeasureTheory Set
open scoped ContinuousLinearMap InnerProductSpace Interval Topology

private lemma vec2_norm_eq {x y r : ℝ} (hr : 0 ≤ r) (hsq : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖vec2 x y‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
  exact hsq

private lemma hasFDerivAt_sin_cos_rect (α β c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ c * Real.sin (α * q.1) * Real.sin (β * q.2))
      ((c * α * Real.cos (α * p.1) * Real.sin (β * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * β * Real.sin (α * p.1) * Real.cos (β * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin (α * q.1))
      ((α * Real.cos (α * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 := ((Real.hasDerivAt_sin (α * p.1)).comp p.1
      ((hasDerivAt_id p.1).const_mul α)).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp; ring
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin (β * q.2))
      ((β * Real.cos (β * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := ((Real.hasDerivAt_sin (β * p.2)).comp p.2
      ((hasDerivAt_id p.2).const_mul β)).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp; ring
  have hmul := (hx.const_mul c).mul hy
  refine (by convert hmul using 1 : HasFDerivAt
    (fun q : ℝ × ℝ ↦ c * Real.sin (α * q.1) * Real.sin (β * q.2)) _ p).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro q; simp; ring

private lemma hasFDerivAt_cos_sin_rect (α β c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ c * Real.cos (α * q.1) * Real.sin (β * q.2))
      ((-c * α * Real.sin (α * p.1) * Real.sin (β * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * β * Real.cos (α * p.1) * Real.cos (β * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos (α * q.1))
      ((-α * Real.sin (α * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 := ((Real.hasDerivAt_cos (α * p.1)).comp p.1
      ((hasDerivAt_id p.1).const_mul α)).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp; ring
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin (β * q.2))
      ((β * Real.cos (β * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := ((Real.hasDerivAt_sin (β * p.2)).comp p.2
      ((hasDerivAt_id p.2).const_mul β)).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q; simp; ring
  have hmul := (hx.const_mul c).mul hy
  refine (by convert hmul using 1 : HasFDerivAt
    (fun q : ℝ × ℝ ↦ c * Real.cos (α * q.1) * Real.sin (β * q.2)) _ p).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro q; simp; ring

private lemma chainPotentialHess_unit_e0 (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Matrix.toEuclideanLin (chainPotentialHess 1 1 (vec2 1 0) (r • vec2 1 0)) (vec2 1 0) =
      vec2 1 0 := by
  have ha : ‖vec2 1 0‖ = 1 := vec2_norm_eq (by norm_num) (by norm_num)
  have hb : r • vec2 1 0 = vec2 r 0 := by
    rw [vec2_ext_iff]; simp [vec2_zero, vec2_one]
  have hnb : ‖r • vec2 1 0‖ = r := by
    rw [hb]; exact vec2_norm_eq hr0.le (by ring)
  have hcomp : compression (vec2 1 0) (r • vec2 1 0) = 1 - r := by
    rw [compression_def, ha, hnb, max_eq_left (sub_nonneg.mpr hr1.le)]
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, chainPotentialHess_apply, hcomp, hnb]
  have hb0 : (r • vec2 1 0) 0 = r := by simp [hb]
  have hb1 : (r • vec2 1 0) 1 = 0 := by simp [hb]
  fin_cases i
  · simp [hb0, hb1, Real.rpow_zero, Real.rpow_one]
    field_simp [hr0.ne']
    ring
  · simp [hb0, hb1]

private lemma integrable_prod_rect_of_continuous {g : ℝ × (ℝ × ℝ) → ℝ}
    (hg : Continuous g) :
    Integrable g ((volume.restrict (Ι (0 : ℝ) 1)).prod
      (volume.restrict ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]))) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint : IntegrableOn g
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    hg.continuousOn.integrableOn_compact hcomp
  have hsub : Ι (0 : ℝ) 1 ×ˢ ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro ⟨t, p⟩ htp
    refine ⟨?_, ?_⟩
    · rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Set.uIoc_subset_uIcc htp.1
    · simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using htp.2
  rw [MeasureTheory.Measure.prod_restrict]
  exact hint.mono_set hsub

private noncomputable def nvEps : ℝ := 1 / 128

private noncomputable def nvE0 : EuclideanSpace ℝ (Fin 2) := vec2 1 0

private noncomputable def nvVS (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  -nvEps * Real.pi * Real.sin (Real.pi * t) * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)

private noncomputable def nvBS (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 + nvEps * Real.pi * Real.cos (Real.pi * t) * Real.cos (Real.pi * p.1) *
    Real.sin (Real.pi * p.2)

private noncomputable def nvGS (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  -nvEps * Real.pi ^ 2 * Real.cos (Real.pi * t) * Real.sin (Real.pi * p.1) *
    Real.sin (Real.pi * p.2)

private noncomputable def nvFS (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  -nvEps * Real.pi ^ 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * p.1) *
    Real.sin (Real.pi * p.2)

private noncomputable def nvDGS (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  nvEps * Real.pi ^ 3 * Real.sin (Real.pi * t) * Real.sin (Real.pi * p.1) *
    Real.sin (Real.pi * p.2)

private noncomputable def nvDbF (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-(nvEps * Real.pi * Real.cos (Real.pi * t)) * Real.pi * Real.sin (Real.pi * p.1) *
      Real.sin (Real.pi * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((nvEps * Real.pi * Real.cos (Real.pi * t)) * Real.pi * Real.cos (Real.pi * p.1) *
      Real.cos (Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight nvE0

private noncomputable def nvDgF (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * t)) * Real.pi * Real.cos (Real.pi * p.1) *
      Real.sin (Real.pi * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * t)) * Real.pi * Real.sin (Real.pi * p.1) *
      Real.cos (Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight nvE0

private noncomputable def nvDvF (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (((-nvEps * Real.pi * Real.sin (Real.pi * t)) * Real.pi * Real.cos (Real.pi * p.1) *
      Real.sin (Real.pi * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((-nvEps * Real.pi * Real.sin (Real.pi * t)) * Real.pi * Real.sin (Real.pi * p.1) *
      Real.cos (Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight nvE0

private noncomputable def nvDfF (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-(-nvEps * Real.pi ^ 2 * Real.sin (Real.pi * t)) * Real.pi * Real.sin (Real.pi * p.1) *
      Real.sin (Real.pi * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((-nvEps * Real.pi ^ 2 * Real.sin (Real.pi * t)) * Real.pi * Real.cos (Real.pi * p.1) *
      Real.cos (Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight nvE0

private lemma nvBS_bounds (t : ℝ) (p : ℝ × ℝ) : 1 / 4 < nvBS t p ∧ nvBS t p < 3 / 4 := by
  have h1 : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (Real.pi * p.1)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |Real.sin (Real.pi * p.2)| ≤ 1 := Real.abs_sin_le_one _
  have hprod : |Real.cos (Real.pi * t) * Real.cos (Real.pi * p.1) *
      Real.sin (Real.pi * p.2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h12 : |Real.cos (Real.pi * t)| * |Real.cos (Real.pi * p.1)| ≤ 1 := by
      simpa only [mul_one] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    simpa only [mul_one] using mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
  obtain ⟨hm1, hp1⟩ := abs_le.mp hprod
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have heps : 0 ≤ nvEps * Real.pi := mul_nonneg (by norm_num [nvEps]) Real.pi_pos.le
  have hlt : nvEps * Real.pi < 1 / 4 := by dsimp only [nvEps]; linarith
  have hre : nvEps * Real.pi * Real.cos (Real.pi * t) * Real.cos (Real.pi * p.1) *
      Real.sin (Real.pi * p.2) =
      (nvEps * Real.pi) * (Real.cos (Real.pi * t) * Real.cos (Real.pi * p.1) *
        Real.sin (Real.pi * p.2)) := by ring
  dsimp only [nvBS]
  rw [hre]
  constructor <;> nlinarith

private lemma nv_cont_scalars :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvBS q.1 q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvVS q.1 q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvGS q.1 q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvFS q.1 q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvDGS q.1 q.2) := by
  have hfst : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := continuous_fst
  have hsnd1 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) :=
    continuous_fst.comp continuous_snd
  have hsnd2 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) :=
    continuous_snd.comp continuous_snd
  have hc_t : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.cos (Real.pi * q.1)) :=
    Real.continuous_cos.comp (continuous_const.mul hfst)
  have hs_t : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.sin (Real.pi * q.1)) :=
    Real.continuous_sin.comp (continuous_const.mul hfst)
  have hc_x : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.cos (Real.pi * q.2.1)) :=
    Real.continuous_cos.comp (continuous_const.mul hsnd1)
  have hs_x : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.sin (Real.pi * q.2.1)) :=
    Real.continuous_sin.comp (continuous_const.mul hsnd1)
  have hs_y : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Real.sin (Real.pi * q.2.2)) :=
    Real.continuous_sin.comp (continuous_const.mul hsnd2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.add ((((continuous_const.mul hc_t).mul hc_x).mul hs_y))
  · exact (((continuous_const.mul hs_t).mul hs_x).mul hs_y)
  · exact (((continuous_const.mul hc_t).mul hs_x).mul hs_y)
  · exact (((continuous_const.mul hs_t).mul hc_x).mul hs_y)
  · exact (((continuous_const.mul hs_t).mul hs_x).mul hs_y)

private noncomputable def nvV (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := nvVS t p • nvE0

private noncomputable def nvB (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := nvBS t p • nvE0

private noncomputable def nvGradAb (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  nvGS t p • nvE0

private noncomputable def nvFdotA (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  nvFS t p • nvE0

private noncomputable def nvDtV (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := nvGS t p • nvE0

private noncomputable def nvDtGradAb (t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  nvDGS t p • nvE0

private lemma nv_deriv_time (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nvV s p) (nvDtV t p) t ∧
    HasDerivAt (fun s : ℝ ↦ nvGradAb s p) (nvDtGradAb t p) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t :=
    ((hasDerivAt_id t).const_mul Real.pi).congr_deriv (mul_one Real.pi)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t hlin
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      ((-Real.sin (Real.pi * t)) * Real.pi) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
  constructor
  · have hd := ((hsin.const_mul (-nvEps * Real.pi)).mul_const
        (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))).smul_const nvE0
    have heq : (fun s ↦ ((-nvEps * Real.pi * Real.sin (Real.pi * s)) *
        (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))) • nvE0) =
        fun s ↦ nvV s p := by
      ext s i; simp [nvV, nvVS, mul_assoc]
    rw [heq] at hd
    exact hd.congr_deriv (by dsimp only [nvDtV, nvGS]; congr 1; ring)
  · have hd := ((hcos.const_mul (-nvEps * Real.pi ^ 2)).mul_const
        (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))).smul_const nvE0
    have heq : (fun s ↦ ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * s)) *
        (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))) • nvE0) =
        fun s ↦ nvGradAb s p := by
      ext s i; simp [nvGradAb, nvGS, mul_assoc]
    rw [heq] at hd
    exact hd.congr_deriv (by dsimp only [nvDtGradAb, nvDGS]; congr 1; ring)

private lemma nv_fderiv_space (t : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (nvB t) (nvDbF t p) p ∧
    HasFDerivAt (nvGradAb t) (nvDgF t p) p ∧
    HasFDerivAt (nvV t) (nvDvF t p) p ∧
    HasFDerivAt (nvFdotA t) (nvDfF t p) p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb_eq : nvB t = fun q ↦ (1 / 2 : ℝ) • nvE0 +
        (nvEps * Real.pi * Real.cos (Real.pi * t) * Real.cos (Real.pi * q.1) *
          Real.sin (Real.pi * q.2)) • nvE0 := by
      ext q i; simp [nvB, nvBS, add_smul]
    rw [hb_eq]
    exact ((hasFDerivAt_cos_sin_rect Real.pi Real.pi
      (nvEps * Real.pi * Real.cos (Real.pi * t)) p).smul_const nvE0).const_add _
  · exact (hasFDerivAt_sin_cos_rect Real.pi Real.pi
      (-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * t)) p).smul_const nvE0
  · exact (hasFDerivAt_sin_cos_rect Real.pi Real.pi
      (-nvEps * Real.pi * Real.sin (Real.pi * t)) p).smul_const nvE0
  · exact (hasFDerivAt_cos_sin_rect Real.pi Real.pi
      (-nvEps * Real.pi ^ 2 * Real.sin (Real.pi * t)) p).smul_const nvE0

private lemma nv_e0_norm : ‖nvE0‖ = 1 :=
  vec2_norm_eq (by norm_num) (by norm_num)

private lemma nv_e0_01 : (nvE0 0, nvE0 1) = (1, 0) := by
  simp [nvE0]

private lemma nv_heom (t : ℝ) (p : ℝ × ℝ) :
    nvDtV t p = Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p) := by
  dsimp only [nvDtV, nvB, nvGradAb, nvE0]
  rw [map_smul, chainPotentialHess_unit_e0 (nvBS t p) (by linarith [(nvBS_bounds t p).1])
    (by linarith [(nvBS_bounds t p).2])]

private lemma nv_norm_V_sq (t : ℝ) (p : ℝ × ℝ) : ‖nvV t p‖ ^ 2 = nvVS t p ^ 2 := by
  dsimp only [nvV]
  rw [norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs, sq_abs]

private lemma nv_norm_FdotA_sq (t : ℝ) (p : ℝ × ℝ) : ‖nvFdotA t p‖ ^ 2 = nvFS t p ^ 2 := by
  dsimp only [nvFdotA]
  rw [norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs, sq_abs]

private lemma nv_hess_quad_eq (t : ℝ) (p : ℝ × ℝ) :
    ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p),
      nvGradAb t p⟫_ℝ = nvGS t p ^ 2 := by
  rw [← nv_heom t p]
  dsimp only [nvDtV, nvGradAb]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, nv_e0_norm]
  ring

private lemma nv_hess_cont :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB q.1 q.2)) (nvGradAb q.1 q.2),
        nvGradAb q.1 q.2⟫_ℝ) := by
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB q.1 q.2)) (nvGradAb q.1 q.2),
        nvGradAb q.1 q.2⟫_ℝ) = fun q ↦ nvGS q.1 q.2 ^ 2 := by
    ext ⟨t, p⟩; exact nv_hess_quad_eq t p
  rw [heq]
  exact nv_cont_scalars.2.2.1.pow 2

private lemma nv_chain_eq (t : ℝ) (p : ℝ × ℝ) :
    chainPotential 1 1 nvE0 (nvB t p) = (1 / 2 : ℝ) * (1 - nvBS t p) ^ 2 := by
  rw [chainPotential_def, compression_def, nv_e0_norm]
  have hnb : ‖nvB t p‖ = nvBS t p := by
    rw [nvB, norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [(nvBS_bounds t p).1])]
  rw [hnb, max_eq_left (sub_nonneg.mpr (by linarith [(nvBS_bounds t p).2]))]
  norm_num

private lemma nv_chain_cont :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ chainPotential 1 1 nvE0 (nvB q.1 q.2)) := by
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦ chainPotential 1 1 nvE0 (nvB q.1 q.2)) =
      fun q ↦ (1 / 2 : ℝ) * (1 - nvBS q.1 q.2) ^ 2 := by
    ext ⟨t, p⟩; exact nv_chain_eq t p
  rw [heq]
  exact continuous_const.mul ((continuous_const.sub nv_cont_scalars.1).pow 2)

private lemma nv_sec_eq (t : ℝ) (p : ℝ × ℝ) :
    secondGradEnergy 1 1 nvE0 (nvB t p) (nvGradAb t p) =
      (1 / 2 : ℝ) * (1 - nvBS t p) ^ 2 - (1 / 24 : ℝ) * nvGS t p ^ 2 := by
  rw [secondGradEnergy_def, nv_chain_eq, nv_hess_quad_eq]

private lemma nv_sec_cont :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      secondGradEnergy 1 1 nvE0 (nvB q.1 q.2) (nvGradAb q.1 q.2)) := by
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦
      secondGradEnergy 1 1 nvE0 (nvB q.1 q.2) (nvGradAb q.1 q.2)) =
      fun q ↦ (1 / 2 : ℝ) * (1 - nvBS q.1 q.2) ^ 2 - (1 / 24 : ℝ) * nvGS q.1 q.2 ^ 2 := by
    ext ⟨t, p⟩; exact nv_sec_eq t p
  rw [heq]
  exact (continuous_const.mul ((continuous_const.sub nv_cont_scalars.1).pow 2)).sub
    (continuous_const.mul (nv_cont_scalars.2.2.1.pow 2))

private lemma nv_cpg_dg_eq (p : ℝ × ℝ) :
    ⟪chainPotentialGrad 1 1 nvE0 (nvB 0 p), nvDgF 0 p (1, 0)⟫_ℝ =
      (-(1 - nvBS 0 p)) *
        ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
          Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)) := by
  have hcpg : chainPotentialGrad 1 1 nvE0 (nvB 0 p) = (-(1 - nvBS 0 p)) • nvE0 := by
    ext i
    rw [chainPotentialGrad_apply, compression_def, nv_e0_norm]
    have hnb : ‖nvB 0 p‖ = nvBS 0 p := by
      rw [nvB, norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith [(nvBS_bounds 0 p).1])]
    rw [hnb, max_eq_left (sub_nonneg.mpr (by linarith [(nvBS_bounds 0 p).2])), Real.rpow_one]
    have hb0p : nvB 0 p i = nvBS 0 p * nvE0 i := rfl
    rw [hb0p]
    have hbs_ne : nvBS 0 p ≠ 0 := by linarith [(nvBS_bounds 0 p).1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hbs_ne]
  have hdg : nvDgF 0 p (1, 0) =
      ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
        Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)) • nvE0 := by
    ext i; simp [nvDgF]
  rw [hcpg, hdg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    nv_e0_norm]
  ring

private lemma nv_third_cont :
    Continuous (fun p : ℝ × ℝ ↦
      thirdGradEnergy 1 1 nvE0 (nvB 0 p) (nvGradAb 0 p) (nvDgF 0 p (nvE0 0, nvE0 1))) := by
  obtain ⟨hbS_cont, _, hgS_cont, _, _⟩ := nv_cont_scalars
  have h0_mk : Continuous (fun p : ℝ × ℝ ↦ ((0 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  have heq : (fun p : ℝ × ℝ ↦
      thirdGradEnergy 1 1 nvE0 (nvB 0 p) (nvGradAb 0 p) (nvDgF 0 p (nvE0 0, nvE0 1))) =
      fun p ↦ (1 / 2 : ℝ) * (1 - nvBS 0 p) ^ 2 +
        (1 / 6 : ℝ) * ((-(1 - nvBS 0 p)) *
          ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
            Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2))) +
        (1 / 8 : ℝ) * nvGS 0 p ^ 2 := by
    ext p
    rw [thirdGradEnergy_def, nv_e0_01, nv_chain_eq, nv_cpg_dg_eq, nv_hess_quad_eq]
  rw [heq]
  have hc0 : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (1 - nvBS 0 p) ^ 2) :=
    continuous_const.mul ((continuous_const.sub (hbS_cont.comp h0_mk)).pow 2)
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ -(1 - nvBS 0 p)) :=
    (continuous_const.sub (hbS_cont.comp h0_mk)).neg
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
        Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)) :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  have hc3 : Continuous (fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * nvGS 0 p ^ 2) :=
    continuous_const.mul ((hgS_cont.comp h0_mk).pow 2)
  exact (hc0.add (continuous_const.mul (hc1.mul hc2))).add hc3

private lemma nv_div0_cont :
    Continuous (fun p : ℝ × ℝ ↦
      ⟪chainPotentialGrad 1 1 nvE0 (nvB 0 p), nvDgF 0 p (nvE0 0, nvE0 1)⟫_ℝ +
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB 0 p)) (nvGradAb 0 p),
        nvGradAb 0 p⟫_ℝ) := by
  obtain ⟨hbS_cont, _, hgS_cont, _, _⟩ := nv_cont_scalars
  have h0_mk : Continuous (fun p : ℝ × ℝ ↦ ((0 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  have heq : (fun p : ℝ × ℝ ↦
      ⟪chainPotentialGrad 1 1 nvE0 (nvB 0 p), nvDgF 0 p (nvE0 0, nvE0 1)⟫_ℝ +
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB 0 p)) (nvGradAb 0 p),
        nvGradAb 0 p⟫_ℝ) =
      fun p ↦ (-(1 - nvBS 0 p)) *
        ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
          Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)) +
      nvGS 0 p ^ 2 := by
    ext p; rw [nv_e0_01, nv_cpg_dg_eq, nv_hess_quad_eq]
  rw [heq]
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ -(1 - nvBS 0 p)) :=
    (continuous_const.sub (hbS_cont.comp h0_mk)).neg
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
        Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)) :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  exact (hc1.mul hc2).add ((hgS_cont.comp h0_mk).pow 2)

private lemma nv_spatial_witness :
    ContinuousOn (nvB 0) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) ∧
    ContinuousOn (nvGradAb 0) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) ∧
    (∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasFDerivAt (nvB 0) (nvDbF 0 p) p) ∧
    (∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasFDerivAt (nvGradAb 0) (nvDgF 0 p) p) ∧
    (∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], nvB 0 p ≠ 0) ∧
    (∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], ‖nvB 0 p‖ < ‖nvE0‖) ∧
    (∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      nvDbF 0 p (nvE0 0, nvE0 1) = nvGradAb 0 p) ∧
    (∀ y ∈ [[(0 : ℝ), 1]], nvGradAb 0 (0, y) = 0 ∧ nvGradAb 0 (1, y) = 0) ∧
    (∀ x ∈ [[(0 : ℝ), 1]], nvGradAb 0 (x, 0) = 0 ∧ nvGradAb 0 (x, 1) = 0) ∧
    IntegrableOn
      (fun p ↦ ⟪chainPotentialGrad 1 1 nvE0 (nvB 0 p), nvDgF 0 p (nvE0 0, nvE0 1)⟫_ℝ +
        ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB 0 p)) (nvGradAb 0 p),
          nvGradAb 0 p⟫_ℝ) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) ∧
    IntegrableOn (fun p ↦ thirdGradEnergy 1 1 nvE0 (nvB 0 p) (nvGradAb 0 p)
      (nvDgF 0 p (nvE0 0, nvE0 1))) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) ∧
    IntegrableOn (fun p ↦ secondGradEnergy 1 1 nvE0 (nvB 0 p) (nvGradAb 0 p))
      ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) := by
  obtain ⟨hbS_cont, _, hgS_cont, _, _⟩ := nv_cont_scalars
  have hb_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvB q.1 q.2) :=
    hbS_cont.smul continuous_const
  have hg_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvGradAb q.1 q.2) :=
    hgS_cont.smul continuous_const
  have hR_comp : IsCompact ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) :=
    isCompact_uIcc.prod isCompact_uIcc
  have h0_mk : Continuous (fun p : ℝ × ℝ ↦ ((0 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  refine ⟨(hb_cont.comp h0_mk).continuousOn,
    (hg_cont.comp h0_mk).continuousOn,
    fun p _ ↦ (nv_fderiv_space 0 p).1, fun p _ ↦ (nv_fderiv_space 0 p).2.1,
    fun p _ h0 ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ ?_,
    fun y _ ↦ ?_, fun x _ ↦ ?_, nv_div0_cont.continuousOn.integrableOn_compact hR_comp,
    nv_third_cont.continuousOn.integrableOn_compact hR_comp,
    (nv_sec_cont.comp h0_mk).continuousOn.integrableOn_compact hR_comp⟩
  · have hn : ‖nvB 0 p‖ = 0 := by rw [h0, norm_zero]
    rw [nvB, norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [(nvBS_bounds 0 p).1])] at hn
    linarith [(nvBS_bounds 0 p).1]
  · rw [nv_e0_norm, nvB, norm_smul, nv_e0_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [(nvBS_bounds 0 p).1])]
    linarith [(nvBS_bounds 0 p).2]
  · ext i
    simp only [nvDbF, nv_e0_01, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
      smul_apply, smul_eq_mul, PiLp.smul_apply, nvGradAb, nvGS]
    congr 1; ring
  · constructor <;> simp [nvGradAb, nvGS]
  · constructor <;> simp [nvGradAb, nvGS]

private lemma nv_lhs_cont :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      kineticEnergyDensity 1 (nvV q.1 q.2) - 1 * secondGradEnergy 1 1 nvE0 (nvB q.1 q.2)
        (nvGradAb q.1 q.2)) := by
  obtain ⟨hbS_cont, hvS_cont, hgS_cont, _, _⟩ := nv_cont_scalars
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦
      kineticEnergyDensity 1 (nvV q.1 q.2) - 1 * secondGradEnergy 1 1 nvE0 (nvB q.1 q.2)
        (nvGradAb q.1 q.2)) =
      fun q ↦ (1 / 2 : ℝ) * 1 * nvVS q.1 q.2 ^ 2 -
        1 * ((1 / 2 : ℝ) * (1 - nvBS q.1 q.2) ^ 2 - (1 / 24 : ℝ) * nvGS q.1 q.2 ^ 2) := by
    ext ⟨t, p⟩; rw [kineticEnergyDensity_def, nv_norm_V_sq, nv_sec_eq]
  rw [heq]
  exact (continuous_const.mul (hvS_cont.pow 2)).sub
    (continuous_const.mul ((continuous_const.mul ((continuous_const.sub hbS_cont).pow 2)).sub
      (continuous_const.mul (hgS_cont.pow 2))))

private lemma nv_rhs_cont :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      boussinesqLagrangian 1 1 1 nvE0 (nvV q.1 q.2) (nvB q.1 q.2) (nvFdotA q.1 q.2)) := by
  obtain ⟨hbS_cont, hvS_cont, _, hfS_cont, _⟩ := nv_cont_scalars
  have heq : (fun q : ℝ × (ℝ × ℝ) ↦
      boussinesqLagrangian 1 1 1 nvE0 (nvV q.1 q.2) (nvB q.1 q.2) (nvFdotA q.1 q.2)) =
      fun q ↦ ((1 / 2 : ℝ) * 1 * nvVS q.1 q.2 ^ 2 + (1 / 24 : ℝ) * 1 * nvFS q.1 q.2 ^ 2) -
        1 * ((1 / 2 : ℝ) * (1 - nvBS q.1 q.2) ^ 2) := by
    ext ⟨t, p⟩
    rw [boussinesqLagrangian_def, boussinesqKinetic_def, nv_norm_V_sq, nv_norm_FdotA_sq,
      nv_chain_eq]
  rw [heq]
  exact ((continuous_const.mul (hvS_cont.pow 2)).add
    (continuous_const.mul (hfS_cont.pow 2))).sub
    (continuous_const.mul (continuous_const.mul ((continuous_const.sub hbS_cont).pow 2)))

private lemma nv_lhs_slice_cont (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      kineticEnergyDensity 1 (nvV t p) - 1 * secondGradEnergy 1 1 nvE0 (nvB t p)
        (nvGradAb t p)) := by
  obtain ⟨hbS_cont, hvS_cont, hgS_cont, _, _⟩ := nv_cont_scalars
  have ht_mk : Continuous (fun p : ℝ × ℝ ↦ (t, p)) :=
    continuous_const.prodMk continuous_id
  have heq : (fun p : ℝ × ℝ ↦
      kineticEnergyDensity 1 (nvV t p) - 1 * secondGradEnergy 1 1 nvE0 (nvB t p)
        (nvGradAb t p)) =
      fun p ↦ (1 / 2 : ℝ) * 1 * nvVS t p ^ 2 -
        1 * ((1 / 2 : ℝ) * (1 - nvBS t p) ^ 2 - (1 / 24 : ℝ) * nvGS t p ^ 2) := by
    ext p; rw [kineticEnergyDensity_def, nv_norm_V_sq, nv_sec_eq]
  rw [heq]
  exact (continuous_const.mul ((hvS_cont.comp ht_mk).pow 2)).sub
    (continuous_const.mul
      ((continuous_const.mul ((continuous_const.sub (hbS_cont.comp ht_mk)).pow 2)).sub
        (continuous_const.mul ((hgS_cont.comp ht_mk).pow 2))))

private lemma nv_rhs_slice_cont (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      boussinesqLagrangian 1 1 1 nvE0 (nvV t p) (nvB t p) (nvFdotA t p)) := by
  obtain ⟨hbS_cont, hvS_cont, _, hfS_cont, _⟩ := nv_cont_scalars
  have ht_mk : Continuous (fun p : ℝ × ℝ ↦ (t, p)) :=
    continuous_const.prodMk continuous_id
  have heq : (fun p : ℝ × ℝ ↦
      boussinesqLagrangian 1 1 1 nvE0 (nvV t p) (nvB t p) (nvFdotA t p)) =
      fun p ↦ ((1 / 2 : ℝ) * 1 * nvVS t p ^ 2 + (1 / 24 : ℝ) * 1 * nvFS t p ^ 2) -
        1 * ((1 / 2 : ℝ) * (1 - nvBS t p) ^ 2) := by
    ext p
    rw [boussinesqLagrangian_def, boussinesqKinetic_def, nv_norm_V_sq, nv_norm_FdotA_sq,
      nv_chain_eq]
  rw [heq]
  exact ((continuous_const.mul ((hvS_cont.comp ht_mk).pow 2)).add
    (continuous_const.mul ((hfS_cont.comp ht_mk).pow 2))).sub
    (continuous_const.mul
      (continuous_const.mul ((continuous_const.sub (hbS_cont.comp ht_mk)).pow 2)))

private lemma nv_cont_prod (f g : ℝ → ℝ × ℝ → ℝ)
    (hf : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2))
    (hg : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2)) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ f t p * g t p) :=
  (hf.comp (continuous_const.prodMk continuous_id)).mul
    (hg.comp (continuous_const.prodMk continuous_id))

private lemma nv_dtV_grad_eq (t : ℝ) (p : ℝ × ℝ) :
    ⟪nvDtV t p, nvGradAb t p⟫_ℝ = nvGS t p ^ 2 := by
  dsimp only [nvDtV, nvGradAb]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, nv_e0_norm]
  ring

private lemma nv_v_dtGrad_eq (t : ℝ) (p : ℝ × ℝ) :
    ⟪nvV t p, nvDtGradAb t p⟫_ℝ = nvVS t p * nvDGS t p := by
  dsimp only [nvV, nvDtGradAb]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, nv_e0_norm]
  ring

private lemma nv_int_sp_fn_cont (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      ⟪nvV t p, nvDfF t p (nvE0 0, nvE0 1)⟫_ℝ +
        ⟪nvDvF t p (nvE0 0, nvE0 1), nvFdotA t p⟫_ℝ) := by
  obtain ⟨_, hvS_cont, _, hfS_cont, hdgS_cont⟩ := nv_cont_scalars
  have heq : (fun p : ℝ × ℝ ↦
      ⟪nvV t p, nvDfF t p (nvE0 0, nvE0 1)⟫_ℝ +
        ⟪nvDvF t p (nvE0 0, nvE0 1), nvFdotA t p⟫_ℝ) =
      fun p ↦ nvVS t p * nvDGS t p + nvFS t p * nvFS t p := by
    ext p
    have hDF : nvDfF t p (nvE0 0, nvE0 1) = nvDtGradAb t p := by
      ext i
      simp only [nvDfF, nv_e0_01, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul, PiLp.smul_apply, nvDtGradAb, nvDGS]
      congr 1; ring
    have hDv : nvDvF t p (nvE0 0, nvE0 1) = nvFdotA t p := by
      ext i
      simp only [nvDvF, nv_e0_01, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul, PiLp.smul_apply, nvFdotA, nvFS]
      congr 1; ring
    rw [hDF, hDv]
    dsimp only [nvV, nvDtGradAb, nvFdotA]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, nv_e0_norm, mul_one, one_pow]
    rw [sq_abs]
    ring
  rw [heq]
  exact (nv_cont_prod nvVS nvDGS hvS_cont hdgS_cont t).add
    (nv_cont_prod nvFS nvFS hfS_cont hfS_cont t)

private lemma nv_spacetime_witness :
    (∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun s ↦ nvV s p) (nvDtV t p) t) ∧
    (∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun s ↦ nvGradAb s p) (nvDtGradAb t p) t) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], ContinuousOn (nvV t) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], ContinuousOn (nvFdotA t) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    (∀ t ∈ [[(0 : ℝ), 1]],
      ∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasFDerivAt (nvV t) (nvDvF t p) p) ∧
    (∀ t ∈ [[(0 : ℝ), 1]],
      ∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasFDerivAt (nvFdotA t) (nvDfF t p) p) ∧
    (∀ t ∈ [[(0 : ℝ), 1]],
      ∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      nvDvF t p (nvE0 0, nvE0 1) = nvFdotA t p) ∧
    (∀ t ∈ [[(0 : ℝ), 1]],
      ∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      nvDfF t p (nvE0 0, nvE0 1) = nvDtGradAb t p) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], ∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]],
      nvDtV t p = Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p)) ∧
    (∀ p ∈ [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]],
      ⟪nvV 0 p, nvGradAb 0 p⟫_ℝ = 0 ∧ ⟪nvV 1 p, nvGradAb 1 p⟫_ℝ = 0) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], ∀ y ∈ [[(0 : ℝ), 1]],
      ⟪nvV t (0, y), nvFdotA t (0, y)⟫_ℝ = 0 ∧ ⟪nvV t (1, y), nvFdotA t (1, y)⟫_ℝ = 0) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], ∀ x ∈ [[(0 : ℝ), 1]],
      ⟪nvV t (x, 0), nvFdotA t (x, 0)⟫_ℝ = 0 ∧ ⟪nvV t (x, 1), nvFdotA t (x, 1)⟫_ℝ = 0) ∧
    Integrable (Function.uncurry fun t p ↦ ⟪nvDtV t p, nvGradAb t p⟫_ℝ)
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (volume.restrict ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]))) ∧
    Integrable (Function.uncurry fun t p ↦ ⟪nvV t p, nvDtGradAb t p⟫_ℝ)
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (volume.restrict ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]))) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], IntegrableOn
      (fun p ↦ ⟪nvV t p, nvDfF t p (nvE0 0, nvE0 1)⟫_ℝ +
        ⟪nvDvF t p (nvE0 0, nvE0 1), nvFdotA t p⟫_ℝ)
      ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    IntervalIntegrable (fun t ↦ ∫ p in [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]],
      (kineticEnergyDensity 1 (nvV t p) - 1 * secondGradEnergy 1 1 nvE0 (nvB t p) (nvGradAb t p)))
      volume 0 1 ∧
    IntervalIntegrable (fun t ↦ ∫ p in [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]],
      boussinesqLagrangian 1 1 1 nvE0 (nvV t p) (nvB t p) (nvFdotA t p)) volume 0 1 ∧
    IntervalIntegrable (fun t ↦ ∫ p in [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]],
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p),
        nvGradAb t p⟫_ℝ) volume 0 1 ∧
    IntervalIntegrable (fun t ↦ ∫ p in [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], ‖nvFdotA t p‖ ^ 2)
      volume 0 1 ∧
    (∀ t ∈ [[(0 : ℝ), 1]], IntegrableOn (fun p ↦
      kineticEnergyDensity 1 (nvV t p) - 1 * secondGradEnergy 1 1 nvE0 (nvB t p) (nvGradAb t p))
      ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], IntegrableOn (fun p ↦
      boussinesqLagrangian 1 1 1 nvE0 (nvV t p) (nvB t p) (nvFdotA t p))
      ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], IntegrableOn (fun p ↦
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p),
        nvGradAb t p⟫_ℝ) ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) ∧
    (∀ t ∈ [[(0 : ℝ), 1]], IntegrableOn (fun p ↦ ‖nvFdotA t p‖ ^ 2)
      ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]])) := by
  obtain ⟨_, hvS_cont, hgS_cont, hfS_cont, hdgS_cont⟩ := nv_cont_scalars
  have hv_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvV q.1 q.2) :=
    hvS_cont.smul continuous_const
  have hf_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ nvFdotA q.1 q.2) :=
    hfS_cont.smul continuous_const
  have hR_comp : IsCompact ([[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]]) :=
    isCompact_uIcc.prod isCompact_uIcc
  have h_dtV_grad_cont : Continuous (Function.uncurry fun t p ↦ ⟪nvDtV t p, nvGradAb t p⟫_ℝ) := by
    have heq : (Function.uncurry fun t p ↦ ⟪nvDtV t p, nvGradAb t p⟫_ℝ) =
        fun q : ℝ × (ℝ × ℝ) ↦ nvGS q.1 q.2 ^ 2 := by
      ext ⟨t, p⟩; exact nv_dtV_grad_eq t p
    rw [heq]; exact hgS_cont.pow 2
  have h_v_dtGrad_cont : Continuous (Function.uncurry fun t p ↦ ⟪nvV t p, nvDtGradAb t p⟫_ℝ) := by
    have heq : (Function.uncurry fun t p ↦ ⟪nvV t p, nvDtGradAb t p⟫_ℝ) =
        fun q : ℝ × (ℝ × ℝ) ↦ nvVS q.1 q.2 * nvDGS q.1 q.2 := by
      ext ⟨t, p⟩; exact nv_v_dtGrad_eq t p
    rw [heq]; exact hvS_cont.mul hdgS_cont
  have h_fdot_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ ‖nvFdotA q.1 q.2‖ ^ 2) := by
    have heq : (fun q : ℝ × (ℝ × ℝ) ↦ ‖nvFdotA q.1 q.2‖ ^ 2) = fun q ↦ nvFS q.1 q.2 ^ 2 := by
      ext ⟨t, p⟩; exact nv_norm_FdotA_sq t p
    rw [heq]; exact hfS_cont.pow 2
  have h_hess_slice_cont : ∀ t : ℝ, Continuous (fun p : ℝ × ℝ ↦
      ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p),
        nvGradAb t p⟫_ℝ) := fun t ↦ by
    have heq : (fun p : ℝ × ℝ ↦
        ⟪Matrix.toEuclideanLin (chainPotentialHess 1 1 nvE0 (nvB t p)) (nvGradAb t p),
          nvGradAb t p⟫_ℝ) = fun p ↦ nvGS t p * nvGS t p := by
      ext p; rw [nv_hess_quad_eq, sq]
    rw [heq]; exact nv_cont_prod nvGS nvGS hgS_cont hgS_cont t
  have h_fdot_slice_cont : ∀ t : ℝ, Continuous (fun p : ℝ × ℝ ↦ ‖nvFdotA t p‖ ^ 2) := fun t ↦ by
    have heq : (fun p : ℝ × ℝ ↦ ‖nvFdotA t p‖ ^ 2) = fun p ↦ nvFS t p * nvFS t p := by
      ext p; rw [nv_norm_FdotA_sq, sq]
    rw [heq]; exact nv_cont_prod nvFS nvFS hfS_cont hfS_cont t
  have hint_t : ∀ {G : ℝ × (ℝ × ℝ) → ℝ}, Continuous G →
      IntervalIntegrable (fun t ↦ ∫ p in [[(0 : ℝ), 1]] ×ˢ [[(0 : ℝ), 1]], G (t, p))
        volume (0 : ℝ) 1 := fun {G} hG ↦
    intervalIntegrable_iff.mpr (integrable_prod_rect_of_continuous hG).integral_prod_left
  refine ⟨fun p _ t _ ↦ (nv_deriv_time p t).1, fun p _ t _ ↦ (nv_deriv_time p t).2,
    fun t _ ↦ (hv_cont.comp (continuous_const.prodMk continuous_id)).continuousOn,
    fun t _ ↦ (hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn,
    fun t _ p _ ↦ (nv_fderiv_space t p).2.2.1, fun t _ p _ ↦ (nv_fderiv_space t p).2.2.2,
    fun t _ p _ ↦ ?_, fun t _ p _ ↦ ?_, fun t _ p _ ↦ nv_heom t p, fun p _ ↦ ?_,
    fun t _ y _ ↦ ?_, fun t _ x _ ↦ ?_,
    integrable_prod_rect_of_continuous h_dtV_grad_cont,
    integrable_prod_rect_of_continuous h_v_dtGrad_cont,
    fun t _ ↦ (nv_int_sp_fn_cont t).continuousOn.integrableOn_compact hR_comp,
    hint_t nv_lhs_cont, hint_t nv_rhs_cont, hint_t nv_hess_cont, hint_t h_fdot_cont,
    fun t _ ↦ (nv_lhs_slice_cont t).continuousOn.integrableOn_compact hR_comp,
    fun t _ ↦ (nv_rhs_slice_cont t).continuousOn.integrableOn_compact hR_comp,
    fun t _ ↦ (h_hess_slice_cont t).continuousOn.integrableOn_compact hR_comp,
    fun t _ ↦ (h_fdot_slice_cont t).continuousOn.integrableOn_compact hR_comp⟩
  · ext i
    simp only [nvDvF, nv_e0_01, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
      smul_apply, smul_eq_mul, PiLp.smul_apply, nvFdotA, nvFS]
    congr 1; ring
  · ext i
    simp only [nvDfF, nv_e0_01, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
      smul_apply, smul_eq_mul, PiLp.smul_apply, nvDtGradAb, nvDGS]
    congr 1; ring
  · constructor <;> simp [nvV, nvVS]
  · constructor <;> simp [nvV, nvVS]
  · constructor <;> simp [nvV, nvVS]

private lemma nv_nondegenerate_witness :
    (∃ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      nvGradAb 0 p ≠ 0 ∧ nvDgF 0 p (nvE0 0, nvE0 1) ≠ 0) ∧
    (∃ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1),
      ∃ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
        nvV t p ≠ 0 ∧ nvFdotA t p ≠ 0 ∧ nvDtV t p ≠ 0 ∧ nvDtGradAb t p ≠ 0) := by
  have he0_ne : nvE0 ≠ 0 := by
    intro h0
    have h := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [nvE0] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heps : nvEps ≠ 0 := by norm_num [nvEps]
  have hsin4 : Real.sin (Real.pi * (4⁻¹ : ℝ)) ≠ 0 := by
    have : Real.pi * (4⁻¹ : ℝ) = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
    positivity
  have hcos4 : Real.cos (Real.pi * (4⁻¹ : ℝ)) ≠ 0 := by
    have : Real.pi * (4⁻¹ : ℝ) = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]
    positivity
  have hsin2 : Real.sin (Real.pi * (2⁻¹ : ℝ)) ≠ 0 := by
    have : Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
    norm_num
  have hp_mem : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈
      Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1) := by
    simp only [Set.mem_prod, Set.mem_Ioo]
    norm_num
  have ht_mem : (1 / 4 : ℝ) ∈ Ioo (min (0 : ℝ) 1) (max 0 1) := by
    simp only [Set.mem_Ioo]
    norm_num
  constructor
  · refine ⟨(1 / 4, 1 / 2), hp_mem, ?_, ?_⟩
    · rw [nvGradAb, smul_ne_zero_iff]
      exact ⟨by simp [nvGS, heps, hpi, hsin4, hsin2], he0_ne⟩
    · have hdg : nvDgF 0 (1 / 4, 1 / 2) (nvE0 0, nvE0 1) =
          ((-nvEps * Real.pi ^ 2 * Real.cos (Real.pi * 0)) * Real.pi *
            Real.cos (Real.pi * (1 / 4)) * Real.sin (Real.pi * (1 / 2))) • nvE0 := by
        ext i; simp [nvDgF, nv_e0_01]
      rw [hdg, smul_ne_zero_iff]
      exact ⟨by simp [heps, hpi, hcos4, hsin2], he0_ne⟩
  · refine ⟨1 / 4, ht_mem, (1 / 4, 1 / 2), hp_mem, ?_, ?_, ?_, ?_⟩
    · rw [nvV, smul_ne_zero_iff]
      exact ⟨by simp [nvVS, heps, hpi, hsin4, hsin2], he0_ne⟩
    · rw [nvFdotA, smul_ne_zero_iff]
      exact ⟨by simp [nvFS, heps, hpi, hsin4, hcos4, hsin2], he0_ne⟩
    · rw [nvDtV, smul_ne_zero_iff]
      exact ⟨by simp [nvGS, heps, hpi, hcos4, hsin4, hsin2], he0_ne⟩
    · rw [nvDtGradAb, smul_ne_zero_iff]
      exact ⟨by simp [nvDGS, heps, hpi, hsin4, hsin2], he0_ne⟩

/-- Joint non-vacuity witness: explicit smooth compactly supported standing-wave configuration
on `[0, 1] × [0, 1] × [0, 1]` simultaneously satisfying every hypothesis of both
`integral2_thirdGradEnergy_eq_secondGradEnergy` and `boussinesq_action_identity` (including `h_eom`,
active nonzero contact `0 < ‖b‖ < ‖a‖`, boundary vanishing, non-vanishing interior velocity and
gradients, and all integrability/Fubini conditions). -/
theorem nonvacuity_secondGrad_and_boussinesq_action :
    ∃ (t₀ t₁ x₀ x₁ y₀ y₁ ρ₀ kH n : ℝ) (a : EuclideanSpace ℝ (Fin 2))
      (v b gradAb FdotA dtV dtGradAb : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (Db DgradAb : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Dv DFdotA : ℝ → ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      t₀ < t₁ ∧ x₀ < x₁ ∧ y₀ < y₁ ∧ 0 < ρ₀ ∧ 0 < kH ∧ 0 < n ∧
      (ContinuousOn (b t₀) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) ∧
        ContinuousOn (gradAb t₀) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) ∧
        (∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          HasFDerivAt (b t₀) (Db p) p) ∧
        (∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          HasFDerivAt (gradAb t₀) (DgradAb p) p) ∧
        (∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], b t₀ p ≠ 0) ∧
        (∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ‖b t₀ p‖ < ‖a‖) ∧
        (∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          Db p (a 0, a 1) = gradAb t₀ p) ∧
        (∀ y ∈ [[y₀, y₁]], gradAb t₀ (x₀, y) = 0 ∧ gradAb t₀ (x₁, y) = 0) ∧
        (∀ x ∈ [[x₀, x₁]], gradAb t₀ (x, y₀) = 0 ∧ gradAb t₀ (x, y₁) = 0) ∧
        IntegrableOn
          (fun p ↦ ⟪chainPotentialGrad kH n a (b t₀ p), DgradAb p (a 0, a 1)⟫_ℝ +
            ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t₀ p)) (gradAb t₀ p),
              gradAb t₀ p⟫_ℝ) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) ∧
        IntegrableOn (fun p ↦ thirdGradEnergy kH n a (b t₀ p) (gradAb t₀ p)
          (DgradAb p (a 0, a 1))) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) ∧
        IntegrableOn (fun p ↦ secondGradEnergy kH n a (b t₀ p) (gradAb t₀ p))
          ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
      ((∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ∀ t ∈ [[t₀, t₁]],
          HasDerivAt (fun s ↦ v s p) (dtV t p) t) ∧
        (∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ∀ t ∈ [[t₀, t₁]],
          HasDerivAt (fun s ↦ gradAb s p) (dtGradAb t p) t) ∧
        (∀ t ∈ [[t₀, t₁]], ContinuousOn (v t) ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        (∀ t ∈ [[t₀, t₁]], ContinuousOn (FdotA t) ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        (∀ t ∈ [[t₀, t₁]],
          ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          HasFDerivAt (v t) (Dv t p) p) ∧
        (∀ t ∈ [[t₀, t₁]],
          ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          HasFDerivAt (FdotA t) (DFdotA t p) p) ∧
        (∀ t ∈ [[t₀, t₁]],
          ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          Dv t p (a 0, a 1) = FdotA t p) ∧
        (∀ t ∈ [[t₀, t₁]],
          ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          DFdotA t p (a 0, a 1) = dtGradAb t p) ∧
        (∀ t ∈ [[t₀, t₁]], ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]],
          dtV t p = Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p)) ∧
        (∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]],
          ⟪v t₀ p, gradAb t₀ p⟫_ℝ = 0 ∧ ⟪v t₁ p, gradAb t₁ p⟫_ℝ = 0) ∧
        (∀ t ∈ [[t₀, t₁]], ∀ y ∈ [[y₀, y₁]],
          ⟪v t (x₀, y), FdotA t (x₀, y)⟫_ℝ = 0 ∧ ⟪v t (x₁, y), FdotA t (x₁, y)⟫_ℝ = 0) ∧
        (∀ t ∈ [[t₀, t₁]], ∀ x ∈ [[x₀, x₁]],
          ⟪v t (x, y₀), FdotA t (x, y₀)⟫_ℝ = 0 ∧ ⟪v t (x, y₁), FdotA t (x, y₁)⟫_ℝ = 0) ∧
        Integrable (Function.uncurry fun t p ↦ ⟪dtV t p, gradAb t p⟫_ℝ)
          ((volume.restrict (Ι t₀ t₁)).prod (volume.restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))) ∧
        Integrable (Function.uncurry fun t p ↦ ⟪v t p, dtGradAb t p⟫_ℝ)
          ((volume.restrict (Ι t₀ t₁)).prod (volume.restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))) ∧
        (∀ t ∈ [[t₀, t₁]], IntegrableOn
          (fun p ↦ ⟪v t p, DFdotA t p (a 0, a 1)⟫_ℝ + ⟪Dv t p (a 0, a 1), FdotA t p⟫_ℝ)
          ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
          (kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p)))
          volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
          boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p)) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
          ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p),
            gradAb t p⟫_ℝ) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]], ‖FdotA t p‖ ^ 2)
          volume t₀ t₁ ∧
        (∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
          kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p))
          ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        (∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
          boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p))
          ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        (∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
          ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p),
            gradAb t p⟫_ℝ) ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) ∧
        (∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦ ‖FdotA t p‖ ^ 2)
          ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))) ∧
      (∃ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
        gradAb t₀ p ≠ 0 ∧ DgradAb p (a 0, a 1) ≠ 0) ∧
      (∃ t ∈ Ioo (min t₀ t₁) (max t₀ t₁),
        ∃ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
          v t p ≠ 0 ∧ FdotA t p ≠ 0 ∧ dtV t p ≠ 0 ∧ dtGradAb t p ≠ 0) :=
  ⟨0, 1, 0, 1, 0, 1, 1, 1, 1, nvE0, nvV, nvB, nvGradAb, nvFdotA, nvDtV, nvDtGradAb, nvDbF 0,
    nvDgF 0, nvDvF, nvDfF, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, nv_spatial_witness, nv_spacetime_witness, nv_nondegenerate_witness⟩

end Papers.arxiv_2610_31738
