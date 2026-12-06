module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.IntegralQuadratics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# `x`-Dependent Weights `λ(γ, x) = f(γ(x))` and Non-Constancy Example

Formalizes the final subsection of Section 4 (`sec:applications`: "An example with coefficients
depending on `x`") from Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon*
(`arXiv:2609.24469`).

## Main declarations

- `mobiusMap`, `lamOfFun`, `lamOfFun_nonneg`, `isCompatibleWeight_lamOfFun`, `hasProp1_lamOfFun`:
  the Möbius transformation `γ(x)`, weight `λ(γ, x) = f(γ(x))` with `f(∞) = 0`, generator
  compatibility, and Property `(1)`.
- `stabH0`, `stabH1`, `stabH0_union_stabH1`, `stabH1_eq_coset`, `stabLogHom`,
  `stabH0_finite_or_cyclic`: decomposition of `Γ_P` into root-fixing `H₀` and root-swapping `H₁`,
  and finite-or-infinite-cyclic structure of `H₀`.
- `crossRatioAbs`, `crossRatioAbs_stabH0_mul`, `card_stabSubgroup_lamOfFun_ne_zero_le`,
  `hasProp2_lamOfFun`, `xDependent_main_thm`: cross-ratio contraction, uniform `S_x` bound,
  Property `(2)`, and application of `main_thm`.
- `exampleQ`, `exampleF`, `xDependent_nonconstant`: explicit witness demonstrating that `T(x)`
  need not be constant (`4 ≤ T(0)` and `T(1 / 2) ≤ 2`).

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex`
(`sec:applications`, "An example with coefficients depending on `x`").

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology TauCeti
open scoped MatrixGroups

/-! ### Private Matrix-Entry and `GL₂(ℤ)` Helpers -/

private noncomputable def glE (g : GL (Fin 2) ℤ) (i j : Fin 2) : ℝ :=
  ((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ)
private noncomputable def glNum (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ := glE g 0 0 * x + glE g 0 1
private noncomputable def glDen (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ := glE g 1 0 * x + glE g 1 1

private lemma gl_det_sq'' (g : GL (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
  rcases Int.isUnit_iff.mp (show IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) by simp) with
    h | h <;> rw [Matrix.det_fin_two] at h <;> rw [h] <;> norm_num

private lemma gl_det_sq_real (g : GL (Fin 2) ℤ) :
    (glE g 0 0 * glE g 1 1 - glE g 0 1 * glE g 1 0) ^ 2 = 1 := by
  simp only [glE]; exact_mod_cast gl_det_sq'' g

private lemma glE_scalar_neg (g : GL (Fin 2) ℤ) (i j : Fin 2) :
    glE (g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)) i j = -glE g i j := by
  simp [glE, Matrix.GeneralLinearGroup.coe_scalar]

private lemma glNum_scalar_neg (g : GL (Fin 2) ℤ) (x : ℝ) :
    glNum (g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)) x = -glNum g x := by
  simp only [glNum, glE_scalar_neg]; ring

private lemma glDen_scalar_neg (g : GL (Fin 2) ℤ) (x : ℝ) :
    glDen (g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)) x = -glDen g x := by
  simp only [glDen, glE_scalar_neg]; ring

private lemma glNum_mul (g₁ g₂ : GL (Fin 2) ℤ) (x : ℝ) :
    glNum (g₁ * g₂) x = glE g₁ 0 0 * glNum g₂ x + glE g₁ 0 1 * glDen g₂ x := by
  simp only [glNum, glDen, glE, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Int.cast_add, Int.cast_mul]; ring

private lemma glDen_mul (g₁ g₂ : GL (Fin 2) ℤ) (x : ℝ) :
    glDen (g₁ * g₂) x = glE g₁ 1 0 * glNum g₂ x + glE g₁ 1 1 * glDen g₂ x := by
  simp only [glNum, glDen, glE, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Int.cast_add, Int.cast_mul]; ring

private lemma gl_num_ne_zero_of_den_eq_zero (g : GL (Fin 2) ℤ) {x : ℝ} (hx : glDen g x = 0) :
    glE g 1 0 ≠ 0 ∧ glNum g x ≠ 0 := by
  have hdet := gl_det_sq_real g; have hcx : glE g 1 0 * x + glE g 1 1 = 0 := hx
  have hc0 : glE g 1 0 ≠ 0 := fun hc ↦ by
    simp only [hc, zero_mul, zero_add] at hcx; norm_num [hc, hcx] at hdet
  refine ⟨hc0, fun hnum ↦ ?_⟩
  have hsq : (glE g 1 0 * glNum g x) ^ 2 = 1 := by
    rw [show glE g 1 0 * glNum g x = -(glE g 0 0 * glE g 1 1 - glE g 0 1 * glE g 1 0) by
      simp only [glNum]; linear_combination glE g 0 0 * hcx, neg_sq, hdet]
  norm_num [hnum] at hsq

private lemma glDen_ne_zero_of_irrational (g : GL (Fin 2) ℤ) {x : ℝ} (hx : Irrational x) :
    glDen g x ≠ 0 := fun h0 ↦ by
  set cZ : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set dZ : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hc0 : (cZ : ℝ) ≠ 0 := (gl_num_ne_zero_of_den_eq_zero g h0).1
  have hcd : (cZ : ℝ) * x + (dZ : ℝ) = 0 := h0
  exact hx.ne_rat ((-dZ : ℚ) / (cZ : ℚ)) (by push_cast; field_simp [hc0]; linarith)

private lemma continuous_glNum (g : GL (Fin 2) ℤ) : Continuous (glNum g) :=
  (continuous_const.mul continuous_id).add continuous_const

private lemma continuous_glDen (g : GL (Fin 2) ℤ) : Continuous (glDen g) :=
  (continuous_const.mul continuous_id).add continuous_const

/-! ### Möbius Map `γ(x)` and Weight `λ(γ, x) = f(γ(x))` -/

private noncomputable def glMobius (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ :=
  if glDen g x = 0 then 0 else glNum g x / glDen g x

private lemma glMobius_scalar (g : GL (Fin 2) ℤ) (u : ℤˣ) (x : ℝ) :
    glMobius (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) x = glMobius g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [glMobius, glDen_scalar_neg, glNum_scalar_neg, neg_eq_zero, neg_div_neg_eq]

/-- Möbius transformation `x ↦ (a x + b) / (c x + d)` for `γ ∈ PGL₂(ℤ)` (extended by `0` at
a pole `c x + d = 0`). -/
noncomputable def mobiusMap (γ : PGL2Z) (x : ℝ) : ℝ :=
  Quotient.liftOn γ (fun g ↦ glMobius g x) fun g₁ g₂ h ↦ by
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    exact (glMobius_scalar g₁ u x).symm

theorem mobiusMap_mk_of_ne (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0) :
    mobiusMap (Matrix.ProjGenLinGroup.mk g) x =
      (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)) /
        (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)) := by
  change glMobius g x = _; simp only [glMobius, glNum, glDen, glE, hx, ↓reduceIte]

theorem mobiusMap_mk_of_eq (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) = 0) :
    mobiusMap (Matrix.ProjGenLinGroup.mk g) x = 0 := by
  change glMobius g x = 0; simp only [glMobius, glDen, glE, hx, ↓reduceIte]

@[simp]
theorem mobiusMap_one (x : ℝ) : mobiusMap 1 x = x := by
  rw [← Matrix.ProjGenLinGroup.mk_one, mobiusMap_mk_of_ne (hx := by simp)]; simp

theorem irrational_mobiusMap {γ : PGL2Z} {x : ℝ} (hx : Irrational x) :
    Irrational (mobiusMap γ x) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  have hden := glDen_ne_zero_of_irrational g hx
  rw [mobiusMap_mk_of_ne g hden, irrational_iff_ne_rational]; intro p q hq hpq
  let M : Matrix (Fin 2) (Fin 2) ℤ := g
  set aZ := M 0 0; set bZ := M 0 1; set cZ := M 1 0; set dZ := M 1 1
  have hmul : ((aZ : ℝ) * x + (bZ : ℝ)) * (q : ℝ) = (p : ℝ) * ((cZ : ℝ) * x + (dZ : ℝ)) :=
    (div_eq_div_iff hden (Int.cast_ne_zero.mpr hq)).mp hpq
  have hlin : ((q * aZ - p * cZ : ℤ) : ℝ) * x + ((q * bZ - p * dZ : ℤ) : ℝ) = 0 := by
    push_cast; linarith
  by_cases h0 : q * aZ - p * cZ = 0
  · have h1 : q * bZ - p * dZ = 0 :=
      Int.cast_eq_zero.mp (show ((q * bZ - p * dZ : ℤ) : ℝ) = 0 by simpa [h0] using hlin)
    have hq0 : q * (aZ * dZ - bZ * cZ) = 0 := by
      linear_combination dZ * (sub_eq_zero.mp h0) - cZ * (sub_eq_zero.mp h1)
    rcases mul_eq_zero.mp hq0 with rfl | hdet0
    · exact hq rfl
    · have hdet : (aZ * dZ - bZ * cZ) ^ 2 = 1 := gl_det_sq'' g; norm_num [hdet0] at hdet
  · have hneR : (q : ℝ) * (aZ : ℝ) - (p : ℝ) * (cZ : ℝ) ≠ 0 := by exact_mod_cast h0
    exact hx.ne_rat (-((q * bZ - p * dZ : ℚ)) / (q * aZ - p * cZ)) (by
      push_cast; push_cast at hlin; field_simp [hneR]; linarith)

theorem mobiusMap_mul_of_irrational (γ σ : PGL2Z) {x : ℝ} (hx : Irrational x) :
    mobiusMap (γ * σ) x = mobiusMap γ (mobiusMap σ x) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g₁ =>
  induction σ using Matrix.ProjGenLinGroup.induction_on with | mk g₂ =>
  have h2 := glDen_ne_zero_of_irrational g₂ hx
  have h12 := glDen_ne_zero_of_irrational (g₁ * g₂) hx
  have h1 := glDen_ne_zero_of_irrational g₁
    (irrational_mobiusMap (γ := Matrix.ProjGenLinGroup.mk g₂) hx)
  rw [mobiusMap_mk_of_ne g₂ h2] at h1
  rw [← map_mul, mobiusMap_mk_of_ne (g₁ * g₂) h12, mobiusMap_mk_of_ne g₂ h2,
    mobiusMap_mk_of_ne g₁ h1]
  change glNum (g₁ * g₂) x / glDen (g₁ * g₂) x =
    (glE g₁ 0 0 * (glNum g₂ x / glDen g₂ x) + glE g₁ 0 1) /
      (glE g₁ 1 0 * (glNum g₂ x / glDen g₂ x) + glE g₁ 1 1)
  have hden12 : glE g₁ 1 0 * (glNum g₂ x / glDen g₂ x) + glE g₁ 1 1 ≠ 0 := h1
  rw [glNum_mul, glDen_mul]; field_simp [h2, hden12]

@[simp]
theorem mobiusMap_inv_cancel_of_irrational (γ : PGL2Z) {x : ℝ} (hx : Irrational x) :
    mobiusMap γ⁻¹ (mobiusMap γ x) = x := by
  rw [← mobiusMap_mul_of_irrational γ⁻¹ γ hx, inv_mul_cancel, mobiusMap_one]

@[simp]
theorem mobiusMap_cancel_inv_of_irrational (γ : PGL2Z) {x : ℝ} (hx : Irrational x) :
    mobiusMap γ (mobiusMap γ⁻¹ x) = x := by
  rw [← mobiusMap_mul_of_irrational γ γ⁻¹ hx, mul_inv_cancel, mobiusMap_one]

private noncomputable def glLamOfFun (f : ℝ → ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ :=
  if glDen g x = 0 then 0 else f (glNum g x / glDen g x)

private lemma glLamOfFun_scalar (f : ℝ → ℝ) (g : GL (Fin 2) ℤ) (u : ℤˣ) (x : ℝ) :
    glLamOfFun f (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) x = glLamOfFun f g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [glLamOfFun, glDen_scalar_neg, glNum_scalar_neg, neg_eq_zero, neg_div_neg_eq]

/-- Weight `λ(γ, x) := f(γ(x))` with `f(∞) = 0`. -/
noncomputable def lamOfFun (f : ℝ → ℝ) (γ : PGL2Z) (x : ℝ) : ℝ :=
  Quotient.liftOn γ (fun g ↦ glLamOfFun f g x) fun g₁ g₂ h ↦ by
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    exact (glLamOfFun_scalar f g₁ u x).symm

theorem lamOfFun_mk_of_ne (f : ℝ → ℝ) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0) :
    lamOfFun f (Matrix.ProjGenLinGroup.mk g) x =
      f ((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)) /
        (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ))) := by
  change glLamOfFun f g x = _; simp only [glLamOfFun, glNum, glDen, glE, hx, ↓reduceIte]

theorem lamOfFun_mk_of_eq (f : ℝ → ℝ) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) = 0) :
    lamOfFun f (Matrix.ProjGenLinGroup.mk g) x = 0 := by
  change glLamOfFun f g x = 0; simp only [glLamOfFun, glDen, glE, hx, ↓reduceIte]

@[simp]
theorem lamOfFun_one (f : ℝ → ℝ) (x : ℝ) : lamOfFun f 1 x = f x := by
  rw [← Matrix.ProjGenLinGroup.mk_one, lamOfFun_mk_of_ne (hx := by simp)]; simp

theorem lamOfFun_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (γ : PGL2Z) (x : ℝ) :
    0 ≤ lamOfFun f γ x := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  by_cases hden : glDen g x = 0
  · rw [lamOfFun_mk_of_eq f g hden]
  · rw [lamOfFun_mk_of_ne f g hden]; exact hf _

private lemma glLamOfFun_congr (f : ℝ → ℝ) {g₁ g₂ : GL (Fin 2) ℤ} {x₁ x₂ : ℝ}
    (hn : glNum g₁ x₁ = glNum g₂ x₂) (hd : glDen g₁ x₁ = glDen g₂ x₂) :
    glLamOfFun f g₁ x₁ = glLamOfFun f g₂ x₂ := by simp [glLamOfFun, hn, hd]

theorem isCompatibleWeight_lamOfFun (f : ℝ → ℝ) : IsCompatibleWeight (lamOfFun f) := by
  rw [isCompatibleWeight_def]
  refine ⟨fun γ x ↦ ?_, fun γ x ↦ ?_, fun γ x hx ↦ ?_⟩
  · induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [genT_inv_eq_mk, ← map_mul]
    exact glLamOfFun_congr f (by rw [glNum_mul]; simp [glNum, glDen, glE])
      (by rw [glDen_mul]; simp [glNum, glDen, glE])
  · induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [genV_inv, genV_def, ← map_mul]
    exact glLamOfFun_congr f (by rw [glNum_mul]; simp [glNum, glDen, glE])
      (by rw [glDen_mul]; simp [glNum, glDen, glE])
  · induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    let m := glOfMat 0 1 1 0 (by decide); rw [genU_inv, genU_def, ← map_mul]
    have hn : glNum (g * m) (1 / x) = glNum g x / x := by
      rw [glNum_mul]; simp [m, glNum, glDen, glE]; field_simp [hx]
    have hd : glDen (g * m) (1 / x) = glDen g x / x := by
      rw [glDen_mul]; simp [m, glNum, glDen, glE]; field_simp [hx]
    exact show glLamOfFun f (g * m) (1 / x) = glLamOfFun f g x by
      simp only [glLamOfFun, hn, hd, div_eq_zero_iff, hx, or_false,
        div_div_div_cancel_right₀ hx]

theorem continuous_lamOfFun {f : ℝ → ℝ} (hf_cont : Continuous f) {α₁ β₁ : ℝ}
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) (γ : PGL2Z) :
    Continuous (lamOfFun f γ) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [continuous_iff_continuousAt]; intro x₀; change ContinuousAt (glLamOfFun f g) x₀
  by_cases hden : glDen g x₀ = 0
  · have hnum_ne := (gl_num_ne_zero_of_den_eq_zero g hden).2
    let M : ℝ := max |α₁| |β₁| + 1; have hM_pos : 0 < M := by positivity
    have hsmall : ∀ᶠ x in 𝓝 x₀, |glDen g x / glNum g x| < M⁻¹ := by
      have ht := ((continuous_glDen g).continuousAt.div
        (continuous_glNum g).continuousAt hnum_ne).tendsto
      rw [Pi.div_apply, hden, zero_div] at ht
      simpa only [Pi.div_apply, Real.dist_eq, sub_zero] using
        (Metric.tendsto_nhds.mp ht) M⁻¹ (inv_pos.mpr hM_pos)
    have hzero : ∀ᶠ x in 𝓝 x₀, glLamOfFun f g x = 0 := by
      filter_upwards [hsmall, (continuous_glNum g).continuousAt.eventually_ne hnum_ne] with
        x hs hn
      by_cases hx_den : glDen g x = 0
      · simp [glLamOfFun, hx_den]
      · have hgt : M < |glNum g x / glDen g x| := by
          have := one_div_lt_one_div_of_lt (abs_pos.mpr (div_ne_zero hx_den hn)) hs
          rwa [one_div, inv_inv, abs_div, one_div, inv_div, ← abs_div] at this
        have hnot : glNum g x / glDen g x ∉ Set.Ioo α₁ β₁ := fun hmem ↦ by
          rcases le_total 0 (glNum g x / glDen g x) with h0 | h0
          · linarith [abs_of_nonneg h0, hmem.2, le_abs_self β₁, le_max_right |α₁| |β₁|]
          · linarith [abs_of_nonpos h0, hmem.1, neg_abs_le α₁, le_max_left |α₁| |β₁|]
        simp [glLamOfFun, hx_den, hf_supp _ hnot]
    exact continuousAt_const.congr (hzero.mono fun _ hx ↦ hx.symm)
  · exact (hf_cont.continuousAt.comp ((continuous_glNum g).continuousAt.div
      (continuous_glDen g).continuousAt hden)).congr_of_eventuallyEq
      (((continuous_glDen g).continuousAt.eventually_ne hden).mono fun _ hx ↦ by
        simp [glLamOfFun, hx])

theorem hasProp1_lamOfFun {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {α₁ β₁ : ℝ}
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) : HasProp1 hP (lamOfFun f) := by
  rw [hasProp1_def]
  exact fun γ ↦ (continuous_lamOfFun hf_cont hf_supp γ).mul (continuous_normTransform hP γ)

/-! ### Stabilizer Subgroup Decomposition `H₀`, `H₁`, and Cyclic Structure -/

theorem stab_mobiusMap_mem {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {δ : PGL2Z} (hδ : δ ∈ stabSubgroup hP) :
    (mobiusMap δ hP.alpha = hP.alpha ∨ mobiusMap δ hP.alpha = hP.beta) ∧
      (mobiusMap δ hP.beta = hP.alpha ∨ mobiusMap δ hP.beta = hP.beta) ∧
      mobiusMap δ hP.alpha ≠ mobiusMap δ hP.beta := by
  induction δ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [mem_stabSubgroup_iff] at hδ
  have hzero : ∀ z : ℝ, Irrational z → P z = 0 →
      mobiusMap (Matrix.ProjGenLinGroup.mk g) z = hP.alpha ∨
        mobiusMap (Matrix.ProjGenLinGroup.mk g) z = hP.beta := fun z hzirr hz0 ↦ by
    have hnt : normTransform r P hP.asympLimit (Matrix.ProjGenLinGroup.mk g) z = 0 := by
      rw [hδ, hz0]
    rw [normTransform_def] at hnt
    have hpgl := (mul_eq_zero.mp hnt).resolve_left (epsSign_ne_zero _ _ _ _)
    have hden := glDen_ne_zero_of_irrational g hzirr
    rw [pglAction_mk_of_ne r P hP.asympLimit g hden] at hpgl
    refine (hP.eq_zero_iff _).mp ?_; rw [mobiusMap_mk_of_ne g hden]
    exact (mul_eq_zero.mp hpgl).resolve_left (pow_ne_zero _ hden)
  refine ⟨hzero hP.alpha hP.irrational_alpha hP.zero_alpha,
    hzero hP.beta hP.irrational_beta hP.zero_beta, ?_⟩
  have ha := glDen_ne_zero_of_irrational g hP.irrational_alpha
  have hb := glDen_ne_zero_of_irrational g hP.irrational_beta
  rw [mobiusMap_mk_of_ne g ha, mobiusMap_mk_of_ne g hb]; intro heq
  have hmul : glNum g hP.alpha * glDen g hP.beta = glNum g hP.beta * glDen g hP.alpha :=
    (div_eq_div_iff ha hb).mp heq
  have hdiff : (glE g 0 0 * glE g 1 1 - glE g 0 1 * glE g 1 0) * (hP.alpha - hP.beta) = 0 := by
    have h1 := sub_eq_zero.mpr hmul; simp only [glNum, glDen] at h1; linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · have hdet := gl_det_sq_real g; norm_num [h1] at hdet
  · linarith [hP.alpha_lt_beta]

private lemma mobiusMap_inv_eq {γ : PGL2Z} {x y : ℝ} (hy : Irrational y) (h : mobiusMap γ y = x) :
    mobiusMap γ⁻¹ x = y := by rw [← h, mobiusMap_inv_cancel_of_irrational γ hy]

/-- Root-fixing stabilizer subgroup `H₀ := {δ ∈ Γ_P : δ(α) = α, δ(β) = β}`. -/
def stabH0 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Subgroup (stabSubgroup hP) where
  carrier := {δ | mobiusMap (δ : PGL2Z) hP.alpha = hP.alpha ∧
    mobiusMap (δ : PGL2Z) hP.beta = hP.beta}
  one_mem' := ⟨mobiusMap_one _, mobiusMap_one _⟩
  mul_mem' := fun {δ₁ δ₂} h1 h2 ↦ by
    change mobiusMap ((δ₁ : PGL2Z) * (δ₂ : PGL2Z)) hP.alpha = hP.alpha ∧
      mobiusMap ((δ₁ : PGL2Z) * (δ₂ : PGL2Z)) hP.beta = hP.beta
    rw [mobiusMap_mul_of_irrational _ _ hP.irrational_alpha,
      mobiusMap_mul_of_irrational _ _ hP.irrational_beta, h2.1, h2.2]; exact h1
  inv_mem' := fun {δ} hδ ↦
    ⟨mobiusMap_inv_eq hP.irrational_alpha hδ.1, mobiusMap_inv_eq hP.irrational_beta hδ.2⟩

theorem mem_stabH0_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabSubgroup hP) :
    δ ∈ stabH0 hP ↔
      mobiusMap (δ : PGL2Z) hP.alpha = hP.alpha ∧ mobiusMap (δ : PGL2Z) hP.beta = hP.beta :=
  Iff.rfl

/-- Root-swapping subset `H₁ := {δ ∈ Γ_P : δ(α) = β, δ(β) = α}`. -/
def stabH1 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : Set (stabSubgroup hP) :=
  {δ | mobiusMap (δ : PGL2Z) hP.alpha = hP.beta ∧ mobiusMap (δ : PGL2Z) hP.beta = hP.alpha}

theorem mem_stabH1_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabSubgroup hP) :
    δ ∈ stabH1 hP ↔
      mobiusMap (δ : PGL2Z) hP.alpha = hP.beta ∧ mobiusMap (δ : PGL2Z) hP.beta = hP.alpha :=
  Iff.rfl

theorem stabH0_union_stabH1 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabSubgroup hP) :
    (δ ∈ stabH0 hP ∨ δ ∈ stabH1 hP) ∧ ¬ (δ ∈ stabH0 hP ∧ δ ∈ stabH1 hP) := by
  obtain ⟨ha, hb, hne⟩ := stab_mobiusMap_mem hP δ.2
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ hP.alpha_lt_beta.ne (h0.1.symm.trans h1.1)⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> first
    | exact absurd (ha.trans hb.symm) hne
    | exact Or.inl ((mem_stabH0_iff hP δ).mpr ⟨ha, hb⟩)
    | exact Or.inr ((mem_stabH1_iff hP δ).mpr ⟨ha, hb⟩)

theorem stabH1_eq_coset {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {h₁ : stabSubgroup hP} (hh₁ : h₁ ∈ stabH1 hP) (δ : stabSubgroup hP) :
    δ ∈ stabH1 hP ↔ ∃ δ₀ ∈ stabH0 hP, δ = δ₀ * h₁ := by
  rw [mem_stabH1_iff] at hh₁ ⊢
  refine ⟨fun hδ ↦ ⟨δ * h₁⁻¹, (mem_stabH0_iff hP _).mpr ?_, by simp⟩, ?_⟩
  · change mobiusMap ((δ : PGL2Z) * (h₁ : PGL2Z)⁻¹) hP.alpha = hP.alpha ∧
      mobiusMap ((δ : PGL2Z) * (h₁ : PGL2Z)⁻¹) hP.beta = hP.beta
    rw [mobiusMap_mul_of_irrational _ _ hP.irrational_alpha,
      mobiusMap_mul_of_irrational _ _ hP.irrational_beta,
      mobiusMap_inv_eq hP.irrational_beta hh₁.2, mobiusMap_inv_eq hP.irrational_alpha hh₁.1]
    exact ⟨hδ.2, hδ.1⟩
  · rintro ⟨δ₀, hδ₀, rfl⟩; rw [mem_stabH0_iff] at hδ₀
    change mobiusMap ((δ₀ : PGL2Z) * (h₁ : PGL2Z)) hP.alpha = hP.beta ∧
      mobiusMap ((δ₀ : PGL2Z) * (h₁ : PGL2Z)) hP.beta = hP.alpha
    rw [mobiusMap_mul_of_irrational _ _ hP.irrational_alpha,
      mobiusMap_mul_of_irrational _ _ hP.irrational_beta, hh₁.1, hh₁.2]; exact ⟨hδ₀.2, hδ₀.1⟩

private noncomputable def pglLogDen (α : ℝ) (γ : PGL2Z) : ℝ :=
  Quotient.liftOn γ (fun g ↦ Real.log (glDen g α ^ 2)) fun g₁ g₂ h ↦ by
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [glDen_scalar_neg]

/-- Logarithmic homomorphism `δ ↦ log (u(g)^2)` on `H₀`, where `u(g) = c α + d`. -/
noncomputable def stabLogHom {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabH0 hP) : ℝ :=
  pglLogDen hP.alpha (δ : PGL2Z)

theorem stabLogHom_mk {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabH0 hP) (g : GL (Fin 2) ℤ) (hg : (δ : PGL2Z) = Matrix.ProjGenLinGroup.mk g) :
    stabLogHom hP δ = Real.log ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * hP.alpha +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)) ^ 2) := by
  change pglLogDen hP.alpha (δ : PGL2Z) = _; rw [hg]; rfl

private lemma stabH0_gl_relations {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {δ : stabH0 hP} {g : GL (Fin 2) ℤ} (hg : (δ : PGL2Z) = Matrix.ProjGenLinGroup.mk g) :
    let u := glDen g hP.alpha; let v := glDen g hP.beta
    u ≠ 0 ∧ v ≠ 0 ∧ glNum g hP.alpha = hP.alpha * u ∧ glNum g hP.beta = hP.beta * v ∧
      (u * v) ^ 2 = 1 ∧ u - v = glE g 1 0 * (hP.alpha - hP.beta) ∧
      glE g 0 0 - glE g 1 0 * hP.alpha = v ∧ glE g 0 0 - glE g 1 0 * hP.beta = u := by
  intro u v
  have hu := glDen_ne_zero_of_irrational g hP.irrational_alpha
  have hv := glDen_ne_zero_of_irrational g hP.irrational_beta
  have hmem := (mem_stabH0_iff hP δ.1).mp δ.2
  have hnum_a : glNum g hP.alpha = hP.alpha * u := (div_eq_iff hu).mp <| by
    have ha := hg ▸ hmem.1; rwa [mobiusMap_mk_of_ne g hu] at ha
  have hnum_b : glNum g hP.beta = hP.beta * v := (div_eq_iff hv).mp <| by
    have hb := hg ▸ hmem.2; rwa [mobiusMap_mk_of_ne g hv] at hb
  have hdiff : hP.alpha - hP.beta ≠ 0 := sub_ne_zero.mpr hP.alpha_lt_beta.ne
  have huv_det : u * v = glE g 0 0 * glE g 1 1 - glE g 0 1 * glE g 1 0 :=
    mul_right_cancel₀ hdiff <| by
      have h1 : glNum g hP.alpha * v - glNum g hP.beta * u =
          u * v * (hP.alpha - hP.beta) := by rw [hnum_a, hnum_b]; ring
      simp only [u, v, glNum, glDen] at h1 ⊢; linarith
  have ha_eq' : glE g 0 0 = glE g 1 0 * (hP.alpha + hP.beta) + glE g 1 1 :=
    mul_right_cancel₀ hdiff <| by
      have h1 : glNum g hP.alpha - glNum g hP.beta = hP.alpha * u - hP.beta * v := by
        rw [hnum_a, hnum_b]
      simp only [u, v, glNum, glDen] at h1; linarith
  refine ⟨hu, hv, hnum_a, hnum_b, by rw [huv_det]; exact gl_det_sq_real g,
    by simp only [u, v, glDen]; ring, ?_, ?_⟩ <;> [simp only [v, glDen]; simp only [u, glDen]] <;>
    · rw [ha_eq']; ring

@[simp]
theorem stabLogHom_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    stabLogHom hP 1 = 0 := by rw [stabLogHom_mk hP 1 1 (by simp)]; simp

@[simp]
theorem stabLogHom_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ₁ δ₂ : stabH0 hP) :
    stabLogHom hP (δ₁ * δ₂) = stabLogHom hP δ₁ + stabLogHom hP δ₂ := by
  obtain ⟨g₁, hg₁⟩ := Matrix.ProjGenLinGroup.mk_surjective (δ₁ : PGL2Z)
  obtain ⟨g₂, hg₂⟩ := Matrix.ProjGenLinGroup.mk_surjective (δ₂ : PGL2Z)
  have h12 : ((δ₁ * δ₂ : stabH0 hP) : PGL2Z) = Matrix.ProjGenLinGroup.mk (g₁ * g₂) := by
    change (δ₁ : PGL2Z) * (δ₂ : PGL2Z) = _; rw [← hg₁, ← hg₂, map_mul]
  rw [stabLogHom_mk hP (δ₁ * δ₂) (g₁ * g₂) h12, stabLogHom_mk hP δ₁ g₁ hg₁.symm,
    stabLogHom_mk hP δ₂ g₂ hg₂.symm]
  have hrel₁ := stabH0_gl_relations hP hg₁.symm; have hrel₂ := stabH0_gl_relations hP hg₂.symm
  have hden12 : glDen (g₁ * g₂) hP.alpha = glDen g₁ hP.alpha * glDen g₂ hP.alpha := by
    rw [glDen_mul, hrel₂.2.2.1]; simp only [glDen]; ring
  change Real.log (glDen (g₁ * g₂) hP.alpha ^ 2) =
    Real.log (glDen g₁ hP.alpha ^ 2) + Real.log (glDen g₂ hP.alpha ^ 2)
  rw [hden12, mul_pow, Real.log_mul (pow_ne_zero 2 hrel₁.1) (pow_ne_zero 2 hrel₂.1)]

@[simp]
theorem stabLogHom_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabH0 hP) : stabLogHom hP δ⁻¹ = -stabLogHom hP δ := by
  have h := stabLogHom_mul hP δ⁻¹ δ; rw [inv_mul_cancel, stabLogHom_one] at h; linarith

@[simp]
theorem stabLogHom_zpow {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabH0 hP) (n : ℤ) : stabLogHom hP (δ ^ n) = (n : ℝ) * stabLogHom hP δ := by
  have hnat : ∀ k : ℕ, stabLogHom hP (δ ^ k) = (k : ℝ) * stabLogHom hP δ :=
    Nat.rec (by simp) fun m ih ↦ by rw [pow_succ, stabLogHom_mul, ih, Nat.cast_succ]; ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnat m
  · rw [_root_.zpow_neg, zpow_natCast, stabLogHom_inv, hnat m]; push_cast; ring

theorem irrational_alpha_sub_beta_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) :
    Irrational ((isTwoRoot_quadFun hDpos hDns ha).alpha -
      (isTwoRoot_quadFun hDpos hDns ha).beta) := by
  set hP := isTwoRoot_quadFun hDpos hDns ha
  have ha0 : (Q.a : ℝ) ≠ 0 := by exact_mod_cast ha.ne
  have hza : (Q.a : ℝ) * hP.alpha ^ 2 + (Q.b : ℝ) * hP.alpha + (Q.c : ℝ) = 0 :=
    quadFun_def Q hP.alpha ▸ hP.zero_alpha
  have hzb : (Q.a : ℝ) * hP.beta ^ 2 + (Q.b : ℝ) * hP.beta + (Q.c : ℝ) = 0 :=
    quadFun_def Q hP.beta ▸ hP.zero_beta
  have hsum : (Q.a : ℝ) * (hP.alpha + hP.beta) + (Q.b : ℝ) = 0 :=
    (mul_eq_zero.mp (by linear_combination hza - hzb)).resolve_right
      (sub_ne_zero.mpr hP.alpha_lt_beta.ne)
  have hsq : ((Q.a : ℝ) * (hP.alpha - hP.beta)) ^ 2 = (Q.discrim : ℝ) := by
    rw [show (Q.a : ℝ) * (hP.alpha - hP.beta) = 2 * (Q.a : ℝ) * hP.alpha + (Q.b : ℝ) by linarith,
      BinaryQuadraticForm.discrim_def, discrim]
    push_cast; linear_combination 4 * (Q.a : ℝ) * hza
  have heq_sqrt : (Q.a : ℝ) * (hP.alpha - hP.beta) = Real.sqrt (Q.discrim : ℝ) := by
    rw [← hsq, Real.sqrt_sq (mul_pos_of_neg_of_neg (by exact_mod_cast ha)
      (sub_neg.mpr hP.alpha_lt_beta)).le]
  have hirr := (irrational_sqrt_intCast_iff.mpr ⟨hDns, hDpos.le⟩).ratCast_mul
    (inv_ne_zero (by exact_mod_cast ha.ne : (Q.a : ℚ) ≠ 0))
  rwa [show (((Q.a : ℚ)⁻¹ : ℚ) : ℝ) * Real.sqrt (Q.discrim : ℝ) = hP.alpha - hP.beta by
    rw [← heq_sqrt]; push_cast; field_simp [ha0]] at hirr

theorem stabLogHom_injective {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) : Function.Injective (stabLogHom hP) := by
  intro δ₁ δ₂ h
  suffices hsuff : ∀ δ : stabH0 hP, stabLogHom hP δ = 0 → δ = 1 from
    eq_of_mul_inv_eq_one (hsuff _ (by rw [stabLogHom_mul, stabLogHom_inv, h, add_neg_cancel]))
  intro δ h0
  obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (δ : PGL2Z)
  have hrel := stabH0_gl_relations hP hg.symm
  rw [stabLogHom_mk hP δ g hg.symm] at h0
  change Real.log (glDen g hP.alpha ^ 2) = 0 at h0
  have hu2 : glDen g hP.alpha ^ 2 = 1 :=
    ((Real.log_eq_zero.mp h0).resolve_left (sq_pos_of_ne_zero hrel.1).ne').resolve_right
      (by linarith [sq_nonneg (glDen g hP.alpha)])
  have hv2 : glDen g hP.beta ^ 2 = 1 := by simpa [mul_pow, hu2] using hrel.2.2.2.2.1
  set M : Matrix (Fin 2) (Fin 2) ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ)
  set aZ : ℤ := M 0 0; set bZ : ℤ := M 0 1; set cZ : ℤ := M 1 0; set dZ : ℤ := M 1 1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu2.trans hv2.symm) with heq | heq
  · have hc0 : (cZ : ℝ) = 0 := (mul_eq_zero.mp (by
      have hsub := hrel.2.2.2.2.2.1; rw [heq, sub_self] at hsub; exact hsub.symm)).resolve_right
      (sub_ne_zero.mpr hP.alpha_lt_beta.ne)
    have hcZ : cZ = 0 := Int.cast_eq_zero.mp hc0
    have hden_eq : glDen g hP.alpha = (dZ : ℝ) := by
      change (cZ : ℝ) * hP.alpha + (dZ : ℝ) = (dZ : ℝ); rw [hc0, zero_mul, zero_add]
    have hd_sq : dZ ^ 2 = 1 := by exact_mod_cast (by rwa [← hden_eq] : (dZ : ℝ) ^ 2 = 1)
    have ha_eq : aZ = dZ := (Int.cast_injective (α := ℝ)) <| by
      have h1 := hrel.2.2.2.2.2.2.1; rw [← heq, hden_eq] at h1
      change (aZ : ℝ) - (cZ : ℝ) * hP.alpha = (dZ : ℝ) at h1
      rwa [hc0, zero_mul, sub_zero] at h1
    have hbZ : bZ = 0 := (Int.cast_eq_zero (α := ℝ)).mp <| by
      have hna := hrel.2.2.1; rw [hden_eq] at hna
      change (aZ : ℝ) * hP.alpha + (bZ : ℝ) = hP.alpha * (dZ : ℝ) at hna
      rw [ha_eq] at hna; linarith [mul_comm (dZ : ℝ) hP.alpha]
    let s : ℤˣ := if dZ = 1 then 1 else -1
    have hs_val : (s : ℤ) = dZ := by
      rcases sq_eq_one_iff.mp hd_sq with hd1 | hd1 <;> simp [s, hd1]
    have hg_eq : g = 1 * Matrix.GeneralLinearGroup.scalar (Fin 2) s := Units.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [one_mul, Matrix.GeneralLinearGroup.coe_scalar, eq_intCast]
      · exact show (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (s : ℤ) from ha_eq.trans hs_val.symm
      · exact show (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 from hbZ
      · exact show (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 from hcZ
      · exact show (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (s : ℤ) from hs_val.symm
    refine Subtype.ext <| Subtype.ext <| by
      change (δ : PGL2Z) = 1
      rw [← hg, hg_eq, ← Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨s, rfl⟩,
        Matrix.ProjGenLinGroup.mk_one]
  · have hsub2 : 2 * glDen g hP.alpha = (cZ : ℝ) * (hP.alpha - hP.beta) := by
      have hsub : glDen g hP.alpha - glDen g hP.beta = (cZ : ℝ) * (hP.alpha - hP.beta) :=
        hrel.2.2.2.2.2.1
      linarith
    have hcR : (cZ : ℝ) ≠ 0 := fun hc0 ↦ hrel.1 (by rw [hc0, zero_mul] at hsub2; linarith)
    exfalso; rcases sq_eq_one_iff.mp hu2 with h1 | h1
    · exact hirr.ne_rat ((2 : ℚ) / (cZ : ℚ)) (by push_cast; field_simp [hcR]; linarith)
    · exact hirr.ne_rat ((-2 : ℚ) / (cZ : ℚ)) (by push_cast; field_simp [hcR]; linarith)

theorem stabH0_sublevel_finite {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (B : ℝ) : {δ : stabH0 hP | |stabLogHom hP δ| ≤ B}.Finite := by
  let rep : stabH0 hP → GL (Fin 2) ℤ :=
    fun δ ↦ Function.surjInv Matrix.ProjGenLinGroup.mk_surjective (δ : PGL2Z)
  have hrep : ∀ δ : stabH0 hP, (δ : PGL2Z) = Matrix.ProjGenLinGroup.mk (rep δ) :=
    fun δ ↦ (Function.surjInv_eq Matrix.ProjGenLinGroup.mk_surjective (δ : PGL2Z)).symm
  let toQuad : stabH0 hP → ℤ × ℤ × ℤ × ℤ := fun δ ↦
    let M := (rep δ : Matrix (Fin 2) (Fin 2) ℤ); (M 0 0, M 0 1, M 1 0, M 1 1)
  have hinj : Function.Injective toQuad := fun δ₁ δ₂ h ↦ Subtype.ext <| Subtype.ext <| by
    simp only [toQuad, Prod.mk.injEq] at h
    have hg : rep δ₁ = rep δ₂ :=
      Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h])
    rw [hrep δ₁, hrep δ₂, hg]
  let M : ℝ := 1 + Real.exp B
  have hdiff_pos : 0 < |hP.alpha - hP.beta| := abs_pos.mpr (sub_ne_zero.mpr hP.alpha_lt_beta.ne)
  let Kc : ℝ := 2 * M / |hP.alpha - hP.beta|; let Kd : ℝ := M + Kc * |hP.alpha|
  let Ka : ℝ := M + M + Kd; let Kb : ℝ := |hP.alpha| * M + Ka * |hP.alpha|
  let K : ℤ := ⌈max (max Kc Kd) (max Ka Kb)⌉; let I := Finset.Icc (-K) K
  let box : Finset (ℤ × ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ (I ×ˢ I))
  refine (box.finite_toSet.preimage hinj.injOn).subset fun δ (hδ : |stabLogHom hP δ| ≤ B) ↦ ?_
  have hrel := stabH0_gl_relations hP (hrep δ); rw [stabLogHom_mk hP δ (rep δ) (hrep δ)] at hδ
  set u : ℝ := glDen (rep δ) hP.alpha; set v : ℝ := glDen (rep δ) hP.beta
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hrel.1
  have hu2_le : u ^ 2 ≤ Real.exp B := Real.exp_log hu2_pos ▸ Real.exp_le_exp.mpr (abs_le.mp hδ).2
  have hv2_le : v ^ 2 ≤ Real.exp B := by
    rw [eq_inv_of_mul_eq_one_right (by simpa [mul_pow] using hrel.2.2.2.2.1 : u ^ 2 * v ^ 2 = 1),
      inv_le_iff_one_le_mul₀ hu2_pos, show (1 : ℝ) = Real.exp B * Real.exp (-B) by
        simp [← Real.exp_add]]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_log hu2_pos ▸ Real.exp_le_exp.mpr (abs_le.mp hδ).1) (Real.exp_pos B).le
  have hu_abs : |u| ≤ M := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have hv_abs : |v| ≤ M := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
  set a : ℝ := glE (rep δ) 0 0; set b : ℝ := glE (rep δ) 0 1
  set c : ℝ := glE (rep δ) 1 0; set d : ℝ := glE (rep δ) 1 1
  have hc_abs : |c| ≤ Kc := (le_div_iff₀ hdiff_pos).mpr <| by
    rw [← abs_mul, ← hrel.2.2.2.2.2.1]; exact (abs_sub u v).trans (by linarith)
  have hd_abs : |d| ≤ Kd := by
    rw [show d = u - c * hP.alpha by simp only [u, glDen]; ring]
    exact (abs_sub u _).trans (by rw [abs_mul]; dsimp [Kd]; gcongr)
  have ha_abs : |a| ≤ Ka := by
    have h1 := hrel.2.2.2.2.2.2.1; change a - c * hP.alpha = v at h1
    rw [show a = u + v - d by simp only [u, glDen] at *; linarith]
    exact (abs_sub _ _).trans (by linarith [abs_add_le u v])
  have hb_abs : |b| ≤ Kb := by
    have hna := hrel.2.2.1; change a * hP.alpha + b = hP.alpha * u at hna
    rw [show b = hP.alpha * u - a * hP.alpha by linarith]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]; dsimp [Kb]; gcongr)
  have hKR : max (max Kc Kd) (max Ka Kb) ≤ (K : ℝ) := Int.le_ceil _
  have hK_mem : ∀ {z : ℤ}, |(z : ℝ)| ≤ (K : ℝ) → z ∈ I := fun hz ↦
    Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hz).1, by exact_mod_cast (abs_le.mp hz).2⟩
  simp only [Set.mem_preimage, Finset.mem_coe, box, Finset.mem_product, toQuad]
  exact ⟨hK_mem (ha_abs.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hKR))),
    hK_mem (hb_abs.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKR))),
    hK_mem (hc_abs.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hKR))),
    hK_mem (hd_abs.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hKR)))⟩

theorem stabH0_finite_or_cyclic {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) :
    (Finite (stabH0 hP) ∧ ∀ δ : stabH0 hP, δ = 1) ∨
      ∃ h : stabH0 hP, 0 < stabLogHom hP h ∧ ∀ δ : stabH0 hP, ∃ n : ℤ, δ = h ^ n := by
  have hinj := stabLogHom_injective hP hirr
  by_cases htriv : ∀ δ : stabH0 hP, δ = 1
  · exact Or.inl ⟨@Finite.of_subsingleton _ ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩, htriv⟩
  · right; push Not at htriv; obtain ⟨δ₀, hδ₀⟩ := htriv
    have hne0 : stabLogHom hP δ₀ ≠ 0 := fun h0 ↦ hδ₀ (hinj (h0.trans (stabLogHom_one hP).symm))
    obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : stabH0 hP, 0 < stabLogHom hP δ₁ :=
      lt_or_gt_of_ne hne0 |>.elim (fun hlt ↦ ⟨δ₀⁻¹, by rw [stabLogHom_inv]; linarith⟩) (⟨δ₀, ·⟩)
    set B : ℝ := stabLogHom hP δ₁
    have hfin : {δ : stabH0 hP | 0 < stabLogHom hP δ ∧ stabLogHom hP δ ≤ B}.Finite :=
      (stabH0_sublevel_finite hP B).subset fun δ h ↦
        show |stabLogHom hP δ| ≤ B by rw [abs_of_pos h.1]; exact h.2
    obtain ⟨h, hh_mem, hh_min⟩ := Finset.exists_min_image hfin.toFinset (stabLogHom hP)
      ⟨δ₁, hfin.mem_toFinset.mpr ⟨hδ₁, le_rfl⟩⟩
    have hh_spec : 0 < stabLogHom hP h ∧ stabLogHom hP h ≤ B := hfin.mem_toFinset.mp hh_mem
    refine ⟨h, hh_spec.1, fun δ ↦ ?_⟩
    let n : ℤ := ⌊stabLogHom hP δ / stabLogHom hP h⌋; let rem : stabH0 hP := δ * h ^ (-n)
    have hrem_log : stabLogHom hP rem = stabLogHom hP δ - (n : ℝ) * stabLogHom hP h := by
      dsimp [rem]; rw [stabLogHom_mul, stabLogHom_zpow]; push_cast; ring
    have h1 := (le_div_iff₀ hh_spec.1).mp (Int.floor_le (stabLogHom hP δ / stabLogHom hP h))
    have h2 : stabLogHom hP δ < ((n : ℝ) + 1) * stabLogHom hP h :=
      (div_lt_iff₀ hh_spec.1).mp (Int.lt_floor_add_one _)
    have hrem_zero : stabLogHom hP rem = 0 := by_contra fun hnz ↦
      absurd (hh_min rem (hfin.mem_toFinset.mpr
        ⟨lt_of_le_of_ne (by linarith) (Ne.symm hnz), by linarith⟩)) (by linarith)
    refine ⟨n, ?_⟩
    rw [← one_mul (h ^ n), ← hinj (hrem_zero.trans (stabLogHom_one hP).symm)]
    dsimp [rem]; rw [mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-! ### Cross-Ratio Contraction and Property `(2)` -/

private noncomputable def glCrossRatioAbs (α β : ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ :=
  |glNum g x - α * glDen g x| / |glNum g x - β * glDen g x|

private lemma glCrossRatioAbs_scalar (α β : ℝ) (g : GL (Fin 2) ℤ) (u : ℤˣ) (x : ℝ) :
    glCrossRatioAbs α β (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) x =
      glCrossRatioAbs α β g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [glCrossRatioAbs, glNum_scalar_neg, glDen_scalar_neg]
    rw [show -glNum g x - α * -glDen g x = -(glNum g x - α * glDen g x) by ring,
      show -glNum g x - β * -glDen g x = -(glNum g x - β * glDen g x) by ring, abs_neg, abs_neg]

/-- Absolute cross-ratio `|γ(x) - α| / |γ(x) - β|` extended to poles `c x + d = 0` by `1`. -/
noncomputable def crossRatioAbs (α β : ℝ) (γ : PGL2Z) (x : ℝ) : ℝ :=
  Quotient.liftOn γ (fun g ↦ glCrossRatioAbs α β g x) fun g₁ g₂ h ↦ by
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    exact (glCrossRatioAbs_scalar α β g₁ u x).symm

theorem crossRatioAbs_mk (α β : ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) :
    crossRatioAbs α β (Matrix.ProjGenLinGroup.mk g) x =
      |(((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) -
        α * ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ))| /
      |(((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) -
        β * ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ))| := by rfl

theorem crossRatioAbs_nonneg (α β : ℝ) (γ : PGL2Z) (x : ℝ) : 0 ≤ crossRatioAbs α β γ x := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [crossRatioAbs_mk]; positivity

theorem crossRatioAbs_eq_of_ne (α β : ℝ) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0) :
    crossRatioAbs α β (Matrix.ProjGenLinGroup.mk g) x =
      |mobiusMap (Matrix.ProjGenLinGroup.mk g) x - α| /
        |mobiusMap (Matrix.ProjGenLinGroup.mk g) x - β| := by
  rw [crossRatioAbs_mk, mobiusMap_mk_of_ne g hx]; have hx' : glDen g x ≠ 0 := hx
  change |glNum g x - α * glDen g x| / |glNum g x - β * glDen g x| =
    |glNum g x / glDen g x - α| / |glNum g x / glDen g x - β|
  rw [← div_div_div_cancel_right₀ (abs_ne_zero.mpr hx'), ← abs_div, ← abs_div]
  congr 2 <;> field_simp [hx']

theorem crossRatioAbs_stabH0_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabH0 hP) (γ : PGL2Z) (x : ℝ) :
    crossRatioAbs hP.alpha hP.beta ((δ : PGL2Z) * γ) x =
      Real.exp (-stabLogHom hP δ) * crossRatioAbs hP.alpha hP.beta γ x := by
  obtain ⟨g₀, hg₀⟩ := Matrix.ProjGenLinGroup.mk_surjective (δ : PGL2Z)
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  change crossRatioAbs hP.alpha hP.beta ((δ : PGL2Z) * Matrix.ProjGenLinGroup.mk g) x = _
  rw [← hg₀, ← map_mul, stabLogHom_mk hP δ g₀ hg₀.symm]
  have hrel := stabH0_gl_relations hP hg₀.symm
  set u : ℝ := glDen g₀ hP.alpha; set v : ℝ := glDen g₀ hP.beta
  have hba : glE g₀ 0 1 - glE g₀ 1 1 * hP.alpha = -hP.alpha * v := by
    have hna := hrel.2.2.1; have ha := hrel.2.2.2.2.2.2.1
    simp only [u, v, glNum, glDen] at hna ha ⊢; linear_combination hna - hP.alpha * ha
  have hbb : glE g₀ 0 1 - glE g₀ 1 1 * hP.beta = -hP.beta * u := by
    have hnb := hrel.2.2.2.1; have hb := hrel.2.2.2.2.2.2.2
    simp only [u, v, glNum, glDen] at hnb hb ⊢; linear_combination hnb - hP.beta * hb
  have hnum_eq : glNum (g₀ * g) x - hP.alpha * glDen (g₀ * g) x =
      v * (glNum g x - hP.alpha * glDen g x) := by
    rw [glNum_mul, glDen_mul]
    linear_combination glDen g x * hba + glNum g x * hrel.2.2.2.2.2.2.1
  have hden_eq : glNum (g₀ * g) x - hP.beta * glDen (g₀ * g) x =
      u * (glNum g x - hP.beta * glDen g x) := by
    rw [glNum_mul, glDen_mul]
    linear_combination glDen g x * hbb + glNum g x * hrel.2.2.2.2.2.2.2
  change glCrossRatioAbs hP.alpha hP.beta (g₀ * g) x =
    Real.exp (-Real.log (u ^ 2)) * glCrossRatioAbs hP.alpha hP.beta g x
  rw [glCrossRatioAbs, glCrossRatioAbs, hnum_eq, hden_eq, abs_mul, abs_mul, Real.exp_neg,
    Real.exp_log (sq_pos_of_ne_zero hrel.1)]
  have huv_abs : |u * v| = 1 :=
    (sq_eq_one_iff.mp (by rw [sq_abs]; exact hrel.2.2.2.2.1)).resolve_right
      (by linarith [abs_nonneg (u * v)])
  have huv1 : |v| / |u| = (u ^ 2)⁻¹ := by
    rw [div_eq_iff (abs_ne_zero.mpr hrel.1),
      eq_inv_mul_iff_mul_eq₀ (sq_pos_of_ne_zero hrel.1).ne',
      ← sq_abs u, sq, mul_assoc, ← abs_mul, huv_abs, mul_one]
  rw [← huv1, mul_div_mul_comm]

private lemma gl_roots_ne_zero_of_pglAction_ne_zero {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : pglAction r P hP.asympLimit (Matrix.ProjGenLinGroup.mk g) x ≠ 0) :
    glNum g x - hP.alpha * glDen g x ≠ 0 ∧ glNum g x - hP.beta * glDen g x ≠ 0 := by
  by_cases hden : glDen g x = 0
  · simp [hden, (gl_num_ne_zero_of_den_eq_zero g hden).2]
  · rw [pglAction_mk_of_ne r P hP.asympLimit g hden] at hx
    have hPne := (mul_ne_zero_iff.mp hx).2
    have mk_ne : ∀ z, P z = 0 → glNum g x - z * glDen g x ≠ 0 := fun z hz h0 ↦ hPne <| by
      change P (glNum g x / glDen g x) = 0; rwa [(div_eq_iff hden).mpr (sub_eq_zero.mp h0)]
    exact ⟨mk_ne _ hP.zero_alpha, mk_ne _ hP.zero_beta⟩

theorem crossRatioAbs_pos_of_pglAction_ne_zero {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) {x : ℝ}
    (hx : pglAction r P hP.asympLimit γ x ≠ 0) : 0 < crossRatioAbs hP.alpha hP.beta γ x := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  have hne := gl_roots_ne_zero_of_pglAction_ne_zero hP g hx
  rw [crossRatioAbs_mk]; exact div_pos (abs_pos.mpr hne.1) (abs_pos.mpr hne.2)

theorem continuousAt_crossRatioAbs_of_pglAction_ne_zero {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) {x₀ : ℝ}
    (hx : pglAction r P hP.asympLimit γ x₀ ≠ 0) :
    ContinuousAt (crossRatioAbs hP.alpha hP.beta γ) x₀ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  have hne := gl_roots_ne_zero_of_pglAction_ne_zero hP g hx
  change ContinuousAt (fun x ↦ |glNum g x - hP.alpha * glDen g x| /
    |glNum g x - hP.beta * glDen g x|) x₀
  exact ContinuousAt.div
    ((continuous_glNum g).sub (continuous_const.mul (continuous_glDen g))).abs.continuousAt
    ((continuous_glNum g).sub (continuous_const.mul (continuous_glDen g))).abs.continuousAt
    (abs_ne_zero.mpr hne.2)

private lemma lamOfFun_ne_zero_crossRatioAbs_mem {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {f : ℝ → ℝ} {α₁ β₁ : ℝ}
    (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) (γ : PGL2Z) (x : ℝ)
    (hx : lamOfFun f γ x ≠ 0) :
    pglAction r P hP.asympLimit γ x ≠ 0 ∧ crossRatioAbs hP.alpha hP.beta γ x ∈
      Set.Icc ((α₁ - hP.alpha) / (hP.beta - α₁)) ((β₁ - hP.alpha) / (hP.beta - β₁)) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  have hden : glDen g x ≠ 0 := fun h0 ↦ hx (lamOfFun_mk_of_eq f g h0)
  rw [lamOfFun_mk_of_ne f g hden] at hx
  set t : ℝ := glNum g x / glDen g x
  have hmem : t ∈ Set.Ioo α₁ β₁ := by_contra fun hnot ↦ hx (hf_supp _ hnot)
  have hIoo : t ∈ Set.Ioo hP.alpha hP.beta := ⟨hα₁.trans hmem.1, hmem.2.trans hβ₁⟩
  refine ⟨by rw [pglAction_mk_of_ne r P hP.asympLimit g hden];
              exact mul_ne_zero (pow_ne_zero _ hden) (hP.pos_between t hIoo).ne', ?_⟩
  rw [crossRatioAbs_eq_of_ne hP.alpha hP.beta g hden, mobiusMap_mk_of_ne g hden]
  change |t - hP.alpha| / |t - hP.beta| ∈ _
  rw [abs_of_pos (sub_pos.mpr hIoo.1), abs_of_neg (sub_neg.mpr hIoo.2), neg_sub]
  have hbt : 0 < hP.beta - t := by linarith [hIoo.2]
  exact ⟨(div_le_div_iff₀ (by linarith) hbt).mpr (by nlinarith [hmem.1]),
    (div_le_div_iff₀ hbt (by linarith)).mpr (by nlinarith [hmem.2])⟩

private lemma stabH0_cyclic_mem_Icc {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {f : ℝ → ℝ} {α₁ β₁ : ℝ} (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) {h : stabH0 hP} (hh : 0 < stabLogHom hP h)
    {σ : PGL2Z} {x rmin rmax : ℝ} (hrmin : 0 < rmin)
    (hmin_le : rmin ≤ crossRatioAbs hP.alpha hP.beta σ x)
    (hle_max : crossRatioAbs hP.alpha hP.beta σ x ≤ rmax)
    {n : ℤ} (hne : lamOfFun f (((h ^ n : stabH0 hP) : PGL2Z) * σ) x ≠ 0) :
    n ∈ Finset.Icc
      ⌈(Real.log rmin - Real.log ((β₁ - hP.alpha) / (hP.beta - β₁))) / stabLogHom hP h⌉
      ⌊(Real.log rmax - Real.log ((α₁ - hP.alpha) / (hP.beta - α₁))) / stabLogHom hP h⌋ := by
  have hrx_pos : 0 < crossRatioAbs hP.alpha hP.beta σ x := lt_of_lt_of_le hrmin hmin_le
  have hcr := (lamOfFun_ne_zero_crossRatioAbs_mem hP hα₁ hαβ₁ hβ₁ hf_supp
    (((h ^ n : stabH0 hP) : PGL2Z) * σ) x hne).2
  rw [crossRatioAbs_stabH0_mul, stabLogHom_zpow] at hcr
  have h1 := Real.log_le_log (div_pos (by linarith) (by linarith)) hcr.1
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hrx_pos) hcr.2
  rw [Real.log_mul (Real.exp_pos _).ne' hrx_pos.ne', Real.log_exp] at h1 h2
  have hmin := Real.log_le_log hrmin hmin_le; have hmax := Real.log_le_log hrx_pos hle_max
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr (by linarith)),
    Int.le_floor.mpr ((le_div_iff₀ hh).mpr (by linarith))⟩

private lemma card_stabH0_interval_le {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) {f : ℝ → ℝ} {α₁ β₁ : ℝ}
    (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) :
    ∃ C : ℕ, ∀ (σ : PGL2Z) (x : ℝ), ∃ S : Finset (stabH0 hP), S.card ≤ C ∧
      ∀ δ : stabH0 hP, lamOfFun f ((δ : PGL2Z) * σ) x ≠ 0 → δ ∈ S := by
  classical
  let m : ℝ := (α₁ - hP.alpha) / (hP.beta - α₁); let M : ℝ := (β₁ - hP.alpha) / (hP.beta - β₁)
  have hm_pos : 0 < m := div_pos (by linarith) (by linarith)
  have hm_le_M : m ≤ M := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  rcases stabH0_finite_or_cyclic hP hirr with ⟨_, htriv⟩ | ⟨h, hh_pos, hgen⟩
  · exact ⟨1, fun σ x ↦ ⟨{1}, by simp, fun δ _ ↦ by simp [htriv δ]⟩⟩
  · refine ⟨⌊(Real.log M - Real.log m) / stabLogHom hP h⌋₊ + 1, fun σ x ↦ ?_⟩
    by_cases hpgl : pglAction r P hP.asympLimit σ x = 0
    · refine ⟨∅, by simp, fun δ hne ↦ absurd (abs_eq_zero.mp ?_)
        (lamOfFun_ne_zero_crossRatioAbs_mem hP hα₁ hαβ₁ hβ₁ hf_supp ((δ : PGL2Z) * σ) x hne).1⟩
      rw [← abs_normTransform, normTransform_stab_mul hP δ.1.2, abs_normTransform, hpgl, abs_zero]
    · have hr_pos := crossRatioAbs_pos_of_pglAction_ne_zero hP σ hpgl
      let L : ℝ := stabLogHom hP h; let rval : ℝ := crossRatioAbs hP.alpha hP.beta σ x
      let a0 : ℤ := ⌈(Real.log rval - Real.log M) / L⌉
      let b0 : ℤ := ⌊(Real.log rval - Real.log m) / L⌋
      refine ⟨(Finset.Icc a0 b0).image (fun n : ℤ ↦ h ^ n), ?_, fun δ hne ↦ ?_⟩
      · refine Finset.card_image_le.trans ?_; rw [Int.card_Icc]
        by_cases hle : b0 + 1 - a0 ≤ 0
        · rw [Int.toNat_of_nonpos hle]; exact Nat.zero_le _
        · have hdiff : ((b0 - a0 : ℤ) : ℝ) ≤ (Real.log M - Real.log m) / stabLogHom hP h := by
            push_cast
            linarith [Int.floor_le ((Real.log rval - Real.log m) / L),
              Int.le_ceil ((Real.log rval - Real.log M) / L),
              show (Real.log rval - Real.log m) / L - (Real.log rval - Real.log M) / L =
                (Real.log M - Real.log m) / stabLogHom hP h by dsimp [L]; ring]
          have hfloor := Int.le_floor.mpr hdiff
          rw [← Int.natCast_floor_eq_floor (div_nonneg
            (sub_nonneg.mpr (Real.log_le_log hm_pos hm_le_M)) hh_pos.le)] at hfloor
          omega
      · obtain ⟨n, rfl⟩ := hgen δ
        exact Finset.mem_image.mpr ⟨n, stabH0_cyclic_mem_Icc hP hα₁ hαβ₁ hβ₁ hf_supp hh_pos
          hr_pos le_rfl le_rfl hne, rfl⟩

private lemma stabSubgroup_mem_union_cover {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) [DecidableEq (stabSubgroup hP)] (R : PGL2Z → Prop)
    {S₀ S₁ : Finset (stabH0 hP)} {h₁ : stabSubgroup hP} (hh₁ : h₁ ∈ stabH1 hP)
    (h0 : ∀ δ : stabH0 hP, R δ → δ ∈ S₀)
    (h1 : ∀ δ₀ : stabH0 hP, R ((δ₀ : PGL2Z) * h₁) → δ₀ ∈ S₁) (δ : stabSubgroup hP) (hR : R δ) :
    δ ∈ S₀.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP)) ∪
      S₁.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP) * h₁) := by
  rcases (stabH0_union_stabH1 hP δ).1 with hd0 | hd1
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨δ, hd0⟩, h0 _ hR, rfl⟩)
  · obtain ⟨δ₀, hδ₀, rfl⟩ := (stabH1_eq_coset hP hh₁ δ).mp hd1
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨δ₀, hδ₀⟩, h1 _ (by simpa [mul_assoc] using hR), rfl⟩)

theorem card_stabSubgroup_lamOfFun_ne_zero_le {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (hirr : Irrational (hP.alpha - hP.beta))
    {f : ℝ → ℝ} {α₁ β₁ : ℝ} (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) :
    ∃ C : ℕ, ∀ (γ : PGL2Z) (x : ℝ),
      {δ : stabSubgroup hP | lamOfFun f ((δ : PGL2Z) * γ) x ≠ 0}.Finite ∧
        ∀ F : Finset (stabSubgroup hP),
          (∀ δ ∈ F, lamOfFun f ((δ : PGL2Z) * γ) x ≠ 0) → F.card ≤ C := by
  classical
  obtain ⟨C₀, hC₀⟩ := card_stabH0_interval_le hP hirr hα₁ hαβ₁ hβ₁ hf_supp
  refine ⟨C₀ + C₀, fun γ x ↦ ?_⟩
  obtain ⟨S₀, hS₀_card, hS₀_mem⟩ := hC₀ γ x
  suffices ∃ S : Finset (stabSubgroup hP), S.card ≤ C₀ + C₀ ∧
      ∀ δ : stabSubgroup hP, lamOfFun f ((δ : PGL2Z) * γ) x ≠ 0 → δ ∈ S by
    obtain ⟨S, hS_card, hS_mem⟩ := this
    exact ⟨S.finite_toSet.subset fun _ h ↦ hS_mem _ h,
      fun F hF ↦ (Finset.card_le_card fun δ hδ ↦ hS_mem δ (hF δ hδ)).trans hS_card⟩
  by_cases hh1 : (stabH1 hP).Nonempty
  · obtain ⟨h₁, hh₁⟩ := hh1; obtain ⟨S₁, hS₁_card, hS₁_mem⟩ := hC₀ ((h₁ : PGL2Z) * γ) x
    refine ⟨S₀.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP)) ∪
        S₁.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP) * h₁),
      (Finset.card_union_le _ _).trans (add_le_add
        (Finset.card_image_le.trans hS₀_card) (Finset.card_image_le.trans hS₁_card)),
      stabSubgroup_mem_union_cover hP (fun σ ↦ lamOfFun f (σ * γ) x ≠ 0) hh₁
        (fun δ h ↦ hS₀_mem δ h) (fun δ₀ h ↦ hS₁_mem δ₀ (by simpa [mul_assoc] using h))⟩
  · exact ⟨S₀.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP)),
      Finset.card_image_le.trans (hS₀_card.trans (Nat.le_add_right _ _)), fun δ hδ ↦
      Finset.mem_image.mpr ⟨⟨δ, (stabH0_union_stabH1 hP δ).1.resolve_right fun h ↦ hh1 ⟨δ, h⟩⟩,
        hS₀_mem _ hδ, rfl⟩⟩

private lemma compact_avoidance_stabH0 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) {f : ℝ → ℝ} {α₁ β₁ : ℝ}
    (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0)
    (σ : PGL2Z) {K : Set ℝ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKpgl : ∀ x ∈ K, pglAction r P hP.asympLimit σ x ≠ 0) :
    ∃ F : Finset (stabH0 hP), ∀ δ ∉ F, ∀ x ∈ K, lamOfFun f ((δ : PGL2Z) * σ) x = 0 := by
  classical
  rcases stabH0_finite_or_cyclic hP hirr with ⟨_, _⟩ | ⟨h, hh_pos, hgen⟩
  · let _ := Fintype.ofFinite (stabH0 hP)
    exact ⟨Finset.univ, fun δ hδ ↦ absurd (Finset.mem_univ δ) hδ⟩
  · have hcont : ContinuousOn (crossRatioAbs hP.alpha hP.beta σ) K := fun x hx ↦
      (continuousAt_crossRatioAbs_of_pglAction_ne_zero hP σ (hKpgl x hx)).continuousWithinAt
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := hKc.exists_isMinOn hKne hcont
    obtain ⟨xmax, _, hxmax⟩ := hKc.exists_isMaxOn hKne hcont
    have hrmin_pos := crossRatioAbs_pos_of_pglAction_ne_zero hP σ (hKpgl xmin hxmin_mem)
    let a0 : ℤ := ⌈(Real.log (crossRatioAbs hP.alpha hP.beta σ xmin) -
      Real.log ((β₁ - hP.alpha) / (hP.beta - β₁))) / stabLogHom hP h⌉
    let b0 : ℤ := ⌊(Real.log (crossRatioAbs hP.alpha hP.beta σ xmax) -
      Real.log ((α₁ - hP.alpha) / (hP.beta - α₁))) / stabLogHom hP h⌋
    refine ⟨(Finset.Icc a0 b0).image (fun n : ℤ ↦ h ^ n), fun δ hδ x hx ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hgen δ
    exact hδ (Finset.mem_image.mpr ⟨n, stabH0_cyclic_mem_Icc hP hα₁ hαβ₁ hβ₁ hf_supp hh_pos
      hrmin_pos (hxmin hx) (hxmax hx) hne, rfl⟩)

theorem compact_avoidance_lamOfFun {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) {f : ℝ → ℝ} {α₁ β₁ : ℝ}
    (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0)
    (γ : PGL2Z) {K : Set ℝ} (hKc : IsCompact K)
    (hKpgl : ∀ x ∈ K, pglAction r P hP.asympLimit γ x ≠ 0) :
    ∃ F : Finset (stabSubgroup hP), ∀ δ ∉ F, ∀ x ∈ K, lamOfFun f ((δ : PGL2Z) * γ) x = 0 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨∅, fun _ _ _ h ↦ h.elim⟩
  · obtain ⟨F₀, hF₀⟩ := compact_avoidance_stabH0 hP hirr hα₁ hαβ₁ hβ₁ hf_supp γ hKc hKne hKpgl
    by_cases hh1 : (stabH1 hP).Nonempty
    · obtain ⟨h₁, hh₁⟩ := hh1
      have hKpgl1 : ∀ x ∈ K, pglAction r P hP.asympLimit ((h₁ : PGL2Z) * γ) x ≠ 0 :=
        fun x hx h0 ↦ hKpgl x hx <| abs_eq_zero.mp <| by
          rw [← abs_normTransform, ← normTransform_stab_mul hP h₁.2, abs_normTransform,
            h0, abs_zero]
      obtain ⟨F₁, hF₁⟩ := compact_avoidance_stabH0 hP hirr hα₁ hαβ₁ hβ₁ hf_supp
        ((h₁ : PGL2Z) * γ) hKc hKne hKpgl1
      refine ⟨F₀.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP)) ∪
          F₁.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP) * h₁),
        fun δ hδ x hx ↦ by_contra fun hne ↦ hδ <| stabSubgroup_mem_union_cover hP
          (fun σ ↦ ∃ x ∈ K, lamOfFun f (σ * γ) x ≠ 0) hh₁
          (fun δ₀ ⟨y, hy, hn⟩ ↦ by_contra fun hm ↦ hn (hF₀ δ₀ hm y hy))
          (fun δ₀ ⟨y, hy, hn⟩ ↦ by_contra fun hm ↦
            hn (by simpa [mul_assoc] using hF₁ δ₀ hm y hy)) δ ⟨x, hx, hne⟩⟩
    · refine ⟨F₀.image (fun δ₀ : stabH0 hP ↦ (δ₀ : stabSubgroup hP)), fun δ hδ x hx ↦ ?_⟩
      have hd0 := (stabH0_union_stabH1 hP δ).1.resolve_right fun h ↦ hh1 ⟨δ, h⟩
      exact hF₀ ⟨δ, hd0⟩ (fun hm ↦ hδ (Finset.mem_image.mpr ⟨⟨δ, hd0⟩, hm, rfl⟩)) x hx

theorem hasProp2_lamOfFun {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (hirr : Irrational (hP.alpha - hP.beta)) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) {α₁ β₁ : ℝ}
    (hα₁ : hP.alpha < α₁) (hαβ₁ : α₁ < β₁) (hβ₁ : β₁ < hP.beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) :
    HasProp2 hP (lamOfFun f) := by
  classical
  rw [hasProp2_def]
  obtain ⟨C, hC⟩ := card_stabSubgroup_lamOfFun_ne_zero_le hP hirr hα₁ hαβ₁ hβ₁ hf_supp
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨α₁, Set.left_mem_Icc.mpr hαβ₁.le⟩
    hf_cont.continuousOn
  let Mf : ℝ := max (f tmax) 1
  have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bound : ∀ t : ℝ, f t ≤ Mf := fun t ↦ if ht : t ∈ Set.Ioo α₁ β₁ then
    (hmax ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _) else by rw [hf_supp t ht]; exact hMf_pos.le
  intro γ
  let term : stabSubgroup hP → ℝ → ℝ :=
    fun δ x ↦ lamOfFun f ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|
  refine ⟨fun x ↦ ∑' δ : stabSubgroup hP, term δ x,
    Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x₀ ↦ ?_⟩
  by_cases hpgl : pglAction r P hP.asympLimit γ x₀ = 0
  · let B : ℝ := (C : ℝ) * Mf + 1; have hB_pos : 0 < B := by positivity
    have hU : ∀ᶠ x in 𝓝 x₀, |pglAction r P hP.asympLimit γ x| < ε / B := by
      have ht := ((continuous_pglAction hP γ).continuousAt (x := x₀)).abs.tendsto
      rw [hpgl, abs_zero] at ht
      simpa [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp ht) (ε / B) (div_pos hε hB_pos)
    refine ⟨{x | |pglAction r P hP.asympLimit γ x| < ε / B}, hU,
      eventually_atTop.mpr ⟨∅, fun F _ x (hx : |pglAction r P hP.asympLimit γ x| < ε / B) ↦ ?_⟩⟩
    have hfin := (hC γ x).1; let Sx : Finset (stabSubgroup hP) := hfin.toFinset
    have hzero : ∀ δ ∉ Sx, term δ x = 0 := fun δ hδ ↦ by
      simp [term, by_contra fun hne ↦ hδ (hfin.mem_toFinset.mpr hne)]
    have hterm_nn : ∀ δ, 0 ≤ term δ x :=
      fun δ ↦ mul_nonneg (lamOfFun_nonneg hf_nn _ _) (abs_nonneg _)
    have hF_le : ∑ δ ∈ F, term δ x ≤ ∑' δ : stabSubgroup hP, term δ x :=
      (summable_of_ne_finset_zero hzero).sum_le_tsum F fun δ _ ↦ hterm_nn δ
    have hlam_le : ∀ γ' : PGL2Z, lamOfFun f γ' x ≤ Mf := fun γ' ↦ by
      induction γ' using Matrix.ProjGenLinGroup.induction_on with | mk g' =>
      by_cases hd : glDen g' x = 0
      · rw [lamOfFun_mk_of_eq f g' hd]; exact hMf_pos.le
      · rw [lamOfFun_mk_of_ne f g' hd]; exact hf_bound _
    have hs_lt : ∑' δ : stabSubgroup hP, term δ x < ε := calc
      ∑' δ : stabSubgroup hP, term δ x = ∑ δ ∈ Sx, term δ x := tsum_eq_sum hzero
      _ ≤ ∑ _δ ∈ Sx, Mf * |pglAction r P hP.asympLimit γ x| :=
          Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_right (hlam_le _) (abs_nonneg _)
      _ ≤ B * |pglAction r P hP.asympLimit γ x| := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hSx_card : (Sx.card : ℝ) ≤ C := by
            exact_mod_cast (hC γ x).2 Sx fun δ hδ ↦ hfin.mem_toFinset.mp hδ
          exact mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith [hMf_pos]) (abs_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hx hB_pos
      _ = ε := mul_div_cancel₀ ε hB_pos.ne'
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hF_le)]
    linarith [Finset.sum_nonneg (s := F) fun δ _ ↦ hterm_nn δ]
  · obtain ⟨δrad, hδrad, hball⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_pglAction hP γ).continuousAt.eventually_ne hpgl)
    let K : Set ℝ := Set.Icc (x₀ - δrad / 2) (x₀ + δrad / 2)
    obtain ⟨F₀, hF₀⟩ := compact_avoidance_lamOfFun hP hirr hα₁ hαβ₁ hβ₁ hf_supp γ isCompact_Icc
      fun x (hx : x ∈ K) ↦ hball <| by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδrad]
    refine ⟨K, mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Set.Ioo_subset_Icc_self,
      eventually_atTop.mpr ⟨F₀, fun F hF x hx ↦ ?_⟩⟩
    have hzero : ∀ δ ∉ F₀, term δ x = 0 := fun δ hδ ↦ by simp [term, hF₀ δ hδ x hx]
    change dist (∑' δ : stabSubgroup hP, term δ x) (∑ δ ∈ F, term δ x) < ε
    rwa [tsum_eq_sum hzero, (Finset.sum_subset hF fun δ _ hδ ↦ hzero δ hδ).symm, dist_self]

/-- Application of `main_thm` to `x`-dependent weights `λ(γ, x) = f(γ(x))` on integral binary
quadratic forms `Q` (`sec:applications`, "An example with coefficients depending on `x`"). -/
theorem xDependent_main_thm {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) {α₁ β₁ : ℝ}
    (hα₁ : (isTwoRoot_quadFun hDpos hDns ha).alpha < α₁) (hαβ₁ : α₁ < β₁)
    (hβ₁ : β₁ < (isTwoRoot_quadFun hDpos hDns ha).beta)
    (hf_supp : ∀ t, t ∉ Set.Ioo α₁ β₁ → f t = 0) :
    let hP := isTwoRoot_quadFun hDpos hDns ha
    (∀ x : ℝ, Summable (fun γ : PGL2Z ↦
        lamOfFun f γ x * max (normTransform 1 (quadFun Q) hP.asympLimit γ x) 0)) ∧
      (∃ C : ℝ, ∀ x : ℝ, |Tsum hP (lamOfFun f) x| ≤ C) ∧
      (∀ x : ℝ, Tsum hP (lamOfFun f) (-x) = Tsum hP (lamOfFun f) x) ∧
      (∀ x : ℝ, Tsum hP (lamOfFun f) (x + 1) = Tsum hP (lamOfFun f) x) ∧
      Continuous (Tsum hP (lamOfFun f)) ∧
      (∀ {x : ℝ}, x ≠ 0 →
        x ^ (2 * 1) * Tsum hP (lamOfFun f) (1 / x) - Tsum hP (lamOfFun f) x =
          -Rsum hP (lamOfFun f) x) :=
  main_thm _ (lamOfFun_nonneg hf_nn) (isCompatibleWeight_lamOfFun f)
    (hasProp1_lamOfFun _ hf_cont hf_supp)
    (hasProp2_lamOfFun _ (irrational_alpha_sub_beta_quadFun hDpos hDns ha)
      hf_cont hf_nn hα₁ hαβ₁ hβ₁ hf_supp)
    (hasProp3_quadFun hDpos hDns ha)

/-! ### Explicit Non-Constancy Witness ("Here `T` need not be constant") -/

/-- Integral binary quadratic form `Q₀(x) = -x^2 + 2` of discriminant `8`. -/
def exampleQ : BinaryQuadraticForm ℤ := ⟨-1, 0, 2⟩

theorem exampleQ_def : exampleQ = ⟨-1, 0, 2⟩ := by rfl

theorem exampleQ_discrim_pos : 0 < exampleQ.discrim := by
  rw [exampleQ_def, BinaryQuadraticForm.discrim_def, discrim]; norm_num

theorem exampleQ_not_isSquare : ¬ IsSquare exampleQ.discrim := by
  rw [exampleQ_def, BinaryQuadraticForm.discrim_def, discrim]
  rintro ⟨k, hk⟩; norm_num at hk
  have ⟨hk1, hk2⟩ : -3 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
  interval_cases k <;> norm_num at hk

theorem exampleQ_a_neg : exampleQ.a < 0 := by rw [exampleQ_def]; norm_num

/-- Tent weight `f₀(t) = max(1 - 10 |t|, 0)` supported in `(-1/10, 1/10)`. -/
noncomputable def exampleF (t : ℝ) : ℝ := max (1 - 10 * |t|) 0

theorem exampleF_def (t : ℝ) : exampleF t = max (1 - 10 * |t|) 0 := by rfl

theorem example_main_thm :
    let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
    (∀ x : ℝ, Summable (fun γ : PGL2Z ↦
        lamOfFun exampleF γ x *
          max (normTransform 1 (quadFun exampleQ) hP₀.asympLimit γ x) 0)) ∧
      (∃ C : ℝ, ∀ x : ℝ, |Tsum hP₀ (lamOfFun exampleF) x| ≤ C) ∧
      (∀ x : ℝ, Tsum hP₀ (lamOfFun exampleF) (-x) = Tsum hP₀ (lamOfFun exampleF) x) ∧
      (∀ x : ℝ, Tsum hP₀ (lamOfFun exampleF) (x + 1) = Tsum hP₀ (lamOfFun exampleF) x) ∧
      Continuous (Tsum hP₀ (lamOfFun exampleF)) := by
  have hf_cont : Continuous exampleF := by
    rw [show exampleF = fun t : ℝ ↦ max (1 - 10 * |t|) 0 from funext exampleF_def]
    exact (continuous_const.sub (continuous_const.mul continuous_abs)).max continuous_const
  have hf_supp : ∀ t, t ∉ Set.Ioo (-1 / 10 : ℝ) (1 / 10) → exampleF t = 0 := fun t ht ↦ by
    rw [exampleF_def, max_eq_right_iff]; by_contra hlt
    have habs : |t| < 1 / 10 := by linarith
    exact ht ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hsqrt := (isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare
    exampleQ_a_neg).roots_unique (α' := -Real.sqrt 2) (β' := Real.sqrt 2)
    (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); linarith)
    (by rw [quadFun_def, exampleQ_def]; simp) (by rw [quadFun_def, exampleQ_def]; simp)
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hm := xDependent_main_thm exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
    hf_cont (fun _ ↦ le_max_right _ _) (α₁ := -1 / 10) (β₁ := 1 / 10)
    (by linarith [hsqrt.1, h1lt]) (by norm_num) (by linarith [hsqrt.2, h1lt]) hf_supp
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

private lemma genV_ne_one : genV ≠ 1 := fun h ↦ by
  rw [genV_def, ← Matrix.ProjGenLinGroup.mk_one, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have h00 := congrArg (fun x : GL (Fin 2) ℤ ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hu
  have h11 := congrArg (fun x : GL (Fin 2) ℤ ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 1 1) hu
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp at h00 h11

theorem example_Tsum_zero_ge_four :
    let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
    4 ≤ Tsum hP₀ (lamOfFun exampleF) 0 := by
  classical
  let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
  dsimp only; rw [Tsum_def]
  have hf_nn : ∀ t, 0 ≤ exampleF t := fun t ↦ by rw [exampleF_def]; exact le_max_right _ _
  have hle := (example_main_thm.1 0).sum_le_tsum ({1, genV} : Finset PGL2Z) fun γ _ ↦
    mul_nonneg (lamOfFun_nonneg hf_nn γ 0) (le_max_right _ _)
  have h1 : lamOfFun exampleF 1 0 *
      max (normTransform 1 (quadFun exampleQ) hP₀.asympLimit 1 0) 0 = 2 := by
    rw [lamOfFun_one, exampleF_def, normTransform_one, quadFun_def, exampleQ_def]; norm_num
  have hV : lamOfFun exampleF genV 0 *
      max (normTransform 1 (quadFun exampleQ) hP₀.asympLimit genV 0) 0 = 2 := by
    rw [← one_mul genV, (isCompatibleWeight_lamOfFun exampleF).mul_genV 1 0,
      normTransform_mul_genV hP₀ 1 0, neg_zero, lamOfFun_one, exampleF_def, normTransform_one,
      quadFun_def, exampleQ_def]
    norm_num
  rw [Finset.sum_pair genV_ne_one.symm, h1, hV] at hle; linarith

theorem example_Tsum_half_le_two :
    let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
    Tsum hP₀ (lamOfFun exampleF) (1 / 2) ≤ 2 := by
  classical
  let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
  let term : PGL2Z → ℝ := fun γ ↦ lamOfFun exampleF γ (1 / 2) *
    max (normTransform 1 (quadFun exampleQ) hP₀.asympLimit γ (1 / 2)) 0
  let g₁ := glOfMat (-2) 1 1 0 (by decide); let g₂ := glOfMat (-2) 1 1 (-1) (by decide)
  let g₃ := glOfMat (-2) 1 (-1) 1 (by decide); let g₄ := glOfMat (-2) 1 (-1) 0 (by decide)
  let S₀ : Finset PGL2Z := {Matrix.ProjGenLinGroup.mk g₁, Matrix.ProjGenLinGroup.mk g₂,
    Matrix.ProjGenLinGroup.mk g₃, Matrix.ProjGenLinGroup.mk g₄}
  have hsupp_term : ∀ γ : PGL2Z, term γ ≠ 0 → γ ∈ S₀ ∧ term γ ≤ 1 / 2 := fun γ hne ↦ by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ; dsimp only [term] at hne ⊢
    have ⟨hlam_ne, hmax_ne⟩ := mul_ne_zero_iff.mp hne
    have hden_ne : glDen g (1 / 2) ≠ 0 := fun h0 ↦ hlam_ne (lamOfFun_mk_of_eq exampleF g h0)
    set M : Matrix (Fin 2) (Fin 2) ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ)
    set a : ℤ := M 0 0; set b : ℤ := M 0 1; set c : ℤ := M 1 0; set d : ℤ := M 1 1
    set m : ℤ := a + 2 * b; set n : ℤ := c + 2 * d
    have hn_ne : n ≠ 0 := fun h0 ↦ hden_ne <| by
      have h0R : (n : ℝ) = 0 := by exact_mod_cast h0
      change (c : ℝ) * (1 / 2) + (d : ℝ) = 0; push_cast [n] at h0R; linarith
    have hrat_eq : glNum g (1 / 2) / glDen g (1 / 2) = (m : ℝ) / (n : ℝ) := by
      change ((a : ℝ) * (1 / 2) + (b : ℝ)) / ((c : ℝ) * (1 / 2) + (d : ℝ)) = (m : ℝ) / (n : ℝ)
      push_cast [m, n]; field_simp [hden_ne, Int.cast_ne_zero.mpr hn_ne]
    have hlam_val : lamOfFun exampleF (Matrix.ProjGenLinGroup.mk g) (1 / 2) =
        max (1 - 10 * |(m : ℝ) / (n : ℝ)|) 0 := by
      rw [lamOfFun_mk_of_ne exampleF g hden_ne, ← exampleF_def]; exact congrArg exampleF hrat_eq
    have hm_lt : 10 * |m| < |n| := by
      have hdiv : 10 * |(m : ℝ)| / |(n : ℝ)| < 1 := by
        rw [hlam_val] at hlam_ne; rw [mul_div_assoc, ← abs_div]
        by_contra hle; exact hlam_ne (max_eq_right (by linarith [not_lt.mp hle]))
      have hnR : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn_ne)
      exact_mod_cast (by linarith [(div_lt_iff₀ hnR).mp hdiv] : 10 * |(m : ℝ)| < |(n : ℝ)|)
    have hnt_pos : 0 < normTransform 1 (quadFun exampleQ) hP₀.asympLimit
        (Matrix.ProjGenLinGroup.mk g) (1 / 2) :=
      by_contra fun hle ↦ hmax_ne (max_eq_right (not_lt.mp hle))
    set Q' := pglBQFAction (Matrix.ProjGenLinGroup.mk g) exampleQ
    have hnt_half : normTransform 1 (quadFun exampleQ) hP₀.asympLimit
        (Matrix.ProjGenLinGroup.mk g) (1 / 2) =
        (if Q'.a < 0 then (1 : ℝ) else -1) * quadFun Q' (1 / 2) := by
      rw [normTransform_def, asympLimit_quadFun exampleQ_discrim_pos exampleQ_not_isSquare
        exampleQ_a_neg, epsSign_def, pglAsymp_quadFun, pglAction_quadFun]
      split_ifs with h1 h2 h2 <;> first | rfl |
        exact absurd (by exact_mod_cast h1 : Q'.a < 0) h2 |
        exact absurd (by exact_mod_cast h2 : (Q'.a : ℝ) < 0) h1
    have hQ'_val : quadFun Q' (1 / 2) = (2 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2) / 4 := by
      rw [← pglAction_quadFun, pglAction_mk_of_ne 1 (quadFun exampleQ) _ g hden_ne,
        quadFun_def, exampleQ_def]
      change ((c : ℝ) * (1 / 2) + (d : ℝ)) ^ (2 * 1) * ((-1 : ℤ) * (glNum g (1 / 2) /
        glDen g (1 / 2)) ^ 2 + (0 : ℤ) * _ + (2 : ℤ)) = _
      rw [hrat_eq, show (c : ℝ) * (1 / 2) + (d : ℝ) = (n : ℝ) / 2 by push_cast [n]; ring]
      field_simp [Int.cast_ne_zero.mpr hn_ne]; ring
    have hQ'a_neg : Q'.a < 0 := by_contra fun hge ↦ by
      have h0 : 0 < 2 * n ^ 2 - m ^ 2 := by
        nlinarith [abs_nonneg m, abs_nonneg n, sq_abs m, sq_abs n]
      have hQ'_pos : 0 < quadFun Q' (1 / 2) :=
        hQ'_val ▸ div_pos (by exact_mod_cast h0) (by norm_num)
      simp only [hge, ↓reduceIte] at hnt_half; linarith
    have hdet1 : (a * d - b * c) ^ 2 = 1 := gl_det_sq'' g
    have ha_gt : 2 * c ^ 2 < a ^ 2 := by
      let N : ℝ := |(d : ℝ)| + 1
      have hden_N : ∀ k : ℕ, (c : ℝ) * (N + k) + (d : ℝ) ≠ 0 := fun k h0 ↦ by
        by_cases hc0 : c = 0
        · have hd0 : d = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by simpa [hc0] using h0)
          norm_num [hc0, hd0] at hdet1
        · have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
          have hmul : |(c : ℝ)| * (N + (k : ℝ)) = |(d : ℝ)| := by
            rw [← abs_of_nonneg (by dsimp [N]; positivity : 0 ≤ N + (k : ℝ)), ← abs_mul,
              show (c : ℝ) * (N + (k : ℝ)) = -(d : ℝ) by linarith, abs_neg]
          nlinarith [abs_nonneg (d : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hval : ∀ k : ℕ, quadFun Q' (N + k) =
          2 * ((c : ℝ) * (N + k) + (d : ℝ)) ^ 2 - ((a : ℝ) * (N + k) + (b : ℝ)) ^ 2 := fun k ↦ by
        rw [← pglAction_quadFun, pglAction_mk_of_ne 1 (quadFun exampleQ) _ g (hden_N k),
          quadFun_def, exampleQ_def]
        change ((c : ℝ) * (N + k) + (d : ℝ)) ^ (2 * 1) * ((-1 : ℤ) * (((a : ℝ) * (N + k) +
          (b : ℝ)) / ((c : ℝ) * (N + k) + (d : ℝ))) ^ 2 + (0 : ℤ) * _ + (2 : ℤ)) = _
        rw [mul_one]; field_simp [hden_N k]; ring
      have ha_eq : Q'.a = 2 * c ^ 2 - a ^ 2 := (Int.cast_injective (α := ℝ)) <| by
        have haR : 2 * (Q'.a : ℝ) = 2 * (2 * (c : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
          rw [show 2 * (Q'.a : ℝ) = quadFun Q' (N + (2 : ℕ)) - 2 * quadFun Q' (N + (1 : ℕ)) +
              quadFun Q' (N + (0 : ℕ)) by simp only [quadFun_def]; push_cast; ring,
            hval 2, hval 1, hval 0]; push_cast; ring
        push_cast; linarith
      linarith
    have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0] at ha_gt; nlinarith [sq_nonneg c]
    have hdet_abs : |a * d - b * c| = 1 :=
      (sq_eq_one_iff.mp (by rw [sq_abs]; exact hdet1)).resolve_right
        (by linarith [abs_nonneg (a * d - b * c)])
    have hid_abs : |a * n - m * c| = 2 := by
      rw [show a * n - m * c = 2 * (a * d - b * c) by dsimp [m, n]; ring, abs_mul, hdet_abs]
      norm_num
    have hm0 : m = 0 := by_contra fun hm_ne ↦ by
      have hm1 : 1 ≤ |m| := abs_pos.mpr hm_ne; have ha1 : 1 ≤ |a| := abs_pos.mpr ha_ne
      have hc_lt : |c| < |a| := sq_lt_sq.mp (by nlinarith [sq_nonneg c])
      have han : |a| * (10 * |m| + 1) ≤ |a * n| :=
        abs_mul a n ▸ mul_le_mul_of_nonneg_left (by omega) (abs_nonneg a)
      have hmc : |m * c| ≤ |m| * (|a| - 1) :=
        abs_mul m c ▸ mul_le_mul_of_nonneg_left (by omega) (abs_nonneg m)
      nlinarith [abs_sub_abs_le_abs_sub (a * n) (m * c)]
    have ha_eq2b : a = -2 * b := by dsimp [m] at hm0; omega
    have han_eq : |a| * |n| = 2 := by rwa [hm0, zero_mul, sub_zero, abs_mul] at hid_abs
    have ha2b : |a| = 2 * |b| := by rw [ha_eq2b, abs_mul]; norm_num
    have hb_abs1 : |b| = 1 := by
      have := abs_pos.mpr fun (hb : b = 0) ↦ ha_ne (by omega)
      have := abs_pos.mpr hn_ne; nlinarith
    have ha_abs2 : |a| = 2 := by omega
    have hn_abs1 : |n| = 1 := by nlinarith
    have hc_abs1 : |c| = 1 := by
      have h0 : 0 < |c| := abs_pos.mpr fun hc0 ↦ by
        rw [hc0, mul_zero, sub_zero, abs_mul, ha_abs2] at hdet_abs; omega
      have h1 : |c| < 2 := by
        nlinarith [sq_abs c, show a ^ 2 = 4 by rw [← sq_abs a, ha_abs2]; norm_num]
      omega
    have hterm_val : lamOfFun exampleF (Matrix.ProjGenLinGroup.mk g) (1 / 2) *
        max (normTransform 1 (quadFun exampleQ) hP₀.asympLimit
          (Matrix.ProjGenLinGroup.mk g) (1 / 2)) 0 = 1 / 2 := by
      simp only [hQ'a_neg, ↓reduceIte, one_mul] at hnt_half
      have hn2 : (n : ℝ) ^ 2 = 1 := by
        exact_mod_cast (by rw [← sq_abs n, hn_abs1]; norm_num : n ^ 2 = 1)
      rw [hlam_val, hnt_half, hQ'_val, hm0, Int.cast_zero, zero_div, zero_pow two_ne_zero,
        sub_zero, hn2]; norm_num
    refine ⟨?_, hterm_val.le⟩
    let s : ℤˣ := if b = 1 then 1 else -1
    let g' : GL (Fin 2) ℤ := g * Matrix.GeneralLinearGroup.scalar (Fin 2) s
    have hge : ∀ i j : Fin 2, (g' : Matrix (Fin 2) (Fin 2) ℤ) i j = (s : ℤ) * M i j :=
      fun i j ↦ by dsimp [g', M]; simp [mul_comm]
    have hsb : (s : ℤ) * b = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hb_abs1 with hb1 | hb1 <;> simp [s, hb1]
    have hs_abs : |(s : ℤ)| = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
    have hb'_eq : (g' : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := (hge 0 1).trans hsb
    have ha'_eq : (g' : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -2 := by
      rw [hge]; change (s : ℤ) * a = -2; rw [ha_eq2b]; linarith
    have hc'_abs : |(g' : Matrix (Fin 2) (Fin 2) ℤ) 1 0| = 1 := by
      rw [hge, abs_mul, hs_abs, one_mul]; exact hc_abs1
    have hn'_abs : |(g' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
        2 * (g' : Matrix (Fin 2) (Fin 2) ℤ) 1 1| = 1 := by
      rw [hge, hge, show (s : ℤ) * M 1 0 + 2 * ((s : ℤ) * M 1 1) = (s : ℤ) * n by
        dsimp [n, M]; ring, abs_mul, hs_abs, one_mul, hn_abs1]
    have hmem_of : ∀ g₀ : GL (Fin 2) ℤ, Matrix.ProjGenLinGroup.mk g₀ ∈ S₀ →
        ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -2 ∧ (g₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧
         (g₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (g' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ∧
         (g₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (g' : Matrix (Fin 2) (Fin 2) ℤ) 1 1) →
        Matrix.ProjGenLinGroup.mk g' ∈ S₀ := fun g₀ hS ⟨h00, h01, h10, h11⟩ ↦ by
      rwa [show g' = g₀ from Units.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha'_eq, hb'_eq, h00, h01, h10, h11]]
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨s, rfl⟩]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc'_abs with hc1 | hcm1 <;>
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hn'_abs with hn1 | hnm1
    · exact hmem_of g₁ (by simp [S₀]) (by simp [g₁]; omega)
    · exact hmem_of g₂ (by simp [S₀]) (by simp [g₂]; omega)
    · exact hmem_of g₃ (by simp [S₀]) (by simp [g₃]; omega)
    · exact hmem_of g₄ (by simp [S₀]) (by simp [g₄]; omega)
  dsimp only; rw [Tsum_def]; change ∑' γ : PGL2Z, term γ ≤ 2
  rw [tsum_eq_sum (s := S₀) (fun γ hγ ↦ by_contra fun hne ↦ hγ (hsupp_term γ hne).1)]
  calc ∑ γ ∈ S₀, term γ ≤ ∑ _γ ∈ S₀, (1 / 2 : ℝ) := Finset.sum_le_sum fun γ _ ↦ by
        by_cases h0 : term γ = 0 <;> [rw [h0]; exact (hsupp_term γ h0).2]; norm_num
    _ ≤ 4 * (1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        exact_mod_cast (by
          dsimp [S₀]; repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp : S₀.card ≤ 4)
    _ = 2 := by norm_num

/-- Non-constancy of `T(x)` for `Q₀(x) = -x^2 + 2` and `f₀(t) = max(1 - 10 |t|, 0)`. -/
theorem xDependent_nonconstant :
    let hP₀ := isTwoRoot_quadFun exampleQ_discrim_pos exampleQ_not_isSquare exampleQ_a_neg
    ∃ x y : ℝ, Tsum hP₀ (lamOfFun exampleF) x ≠ Tsum hP₀ (lamOfFun exampleF) y :=
  ⟨0, 1 / 2, fun h ↦ by linarith [example_Tsum_zero_ge_four, example_Tsum_half_le_two]⟩

end Papers.arxiv_2609_24469
