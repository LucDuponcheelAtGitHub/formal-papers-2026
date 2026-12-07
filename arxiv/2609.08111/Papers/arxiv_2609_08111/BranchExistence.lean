module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_08111.BPSSufficiency
public import Papers.arxiv_2609_08111.ConstitutiveMap

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Smooth Constitutive Branch Existence, Potential Positivity, and Asymptotic Helpers

This module formalizes Section 4.3 and Section 5.6 parameter admissibility of
Prasetyo--Ubaydillah--Ramadhan (`arXiv:2609.08111v5`) under standard Lean axioms, together with
nonnegativity and positivity of `bpsPotentialOfY`, branch uniqueness for `0 < σ < 1/2`,
supercritical nonexistence at `σ = 1/2`, and shared smoothness, derivative, polynomial-bound,
and small-`β` asymptotic helper theorems.

## Main declarations

* `higgsSourceG_nonneg`, `higgsSourceG_zero`, `higgsSourceG_one`, `higgsSourceG_range`,
  `strictAntiOn_higgsSourceG`, `strictMonoOn_higgsSourceG`, `contDiff_higgsSourceG`:
  positivity, endpoints, monotonicity, and `C^∞` smoothness of the Higgs source `G(f)`.
* `one_le_of_pos_of_constitutivePhi_nonneg`, `contDiffAt_branch_of_localInverse`,
  `contDiff_branch_of_gt_half`, `exists_smooth_branch_gt_half`,
  `existsUnique_branch_gt_half`, `exists_smooth_branch_lt_half`,
  `existsUnique_branch_lt_half`, `exists_smooth_branch_eq_half`:
  smooth branch existence and uniqueness across `σ > 1/2`, `0 < σ < 1/2`, and `σ = 1/2`.
* `no_branch_sigma_eq_half_boundary`, `no_branch_above_max_eq_half`,
  `critical_point_reached_sigma_lt_half_boundary`, `no_branch_above_max_lt_half`:
  boundary nonexistence, cusp non-differentiability, and supercritical failure.
* `bpsPotentialOfY_one`, `bpsPotentialOfY_strictMonoOn_of_ge_half`,
  `bpsPotentialOfY_nonneg_of_ge_half`, `bpsPotentialOfY_pos_of_ge_half`,
  `bpsPotentialOfY_strictMonoOn_of_lt_half`, `bpsPotentialOfY_nonneg_of_lt_half`,
  `bpsPotentialOfY_pos_of_lt_half`, `smooth_bogomolnyi_rhs_and_potential_of_branch`,
  `sec5_6_numerical_params_admissible`:
  nonnegativity of `bpsPotentialOfY`, induced `C^∞` Bogomol'nyi equations, and Section 5.6
  numerical parameter admissibility.
* `hasDerivAt_of_bpsPotentialOfY`, `continuousAt_deriv_of_ratio`, `abs_div_le_of_one_le`,
  `abs_mul_pow_le_abs`, `abs_poly2_le`, `abs_poly3_le`, `abs_poly4_le`,
  `isBigO_nhdsGT_zero_of_bound`, `tendsto_of_isBigO_cube`, `tendsto_of_sub_isBigO`:
  shared derivative, continuity, polynomial-bound, and `β → 0⁺` asymptotic helpers.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 4.3 (`\label{sec4}`): existence and uniqueness of admissible constitutive branches,
    threshold counterexamples (`main.tex:505, 511, 535`), and induced smooth RHS/potential.
  - Section 5.6 (`main.tex:800-803`, `profil_vortex.pdf`): numerical parameter admissibility.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Asymptotics Filter
open scoped ContDiff Topology

/-! ### Section 4.3: Smooth Branch Existence, Uniqueness, and Boundary Counterexamples -/

/-- For `β > 0` and `σ > 0`, `G(f) ≥ 0` everywhere. -/
theorem higgsSourceG_nonneg {β σ e f : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 ≤ higgsSourceG β σ e f := by
  rw [higgsSourceG_apply]
  positivity

/-- At `f = 0` and `σ ≠ 0`, `G(0) = β e^2 / (2σ)`. -/
theorem higgsSourceG_zero {β σ e : ℝ} (hσ : σ ≠ 0) :
    higgsSourceG β σ e 0 = β * e ^ 2 / (2 * σ) := by
  rw [higgsSourceG_apply]
  field_simp [hσ]
  ring

/-- At `f = 1` and `σ ≠ 0`, `G(1) = 0`. -/
theorem higgsSourceG_one {β σ e : ℝ} (hσ : σ ≠ 0) :
    higgsSourceG β σ e 1 = 0 := by
  rw [higgsSourceG_apply]
  field_simp [hσ]
  ring

/-- For `β > 0`, `σ > 0`, and `f ∈ [0, 1]`, `0 ≤ G(f) ≤ β e^2 / (2σ)`. -/
theorem higgsSourceG_range {β σ e f : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ higgsSourceG β σ e f ∧ higgsSourceG β σ e f ≤ β * e ^ 2 / (2 * σ) := by
  refine ⟨higgsSourceG_nonneg hβ hσ, ?_⟩
  rw [higgsSourceG_apply]
  have hsq : f ^ 2 ≤ 1 := by nlinarith [hf.1, hf.2]
  have h0 : 0 ≤ f ^ 2 := sq_nonneg f
  have hbound : (f ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
  have hcoeff : 0 ≤ β * e ^ 2 / (2 * σ) := by positivity
  nlinarith

private lemma sq_sub_one_sq_lt_of_Icc {f₁ f₂ : ℝ} (hf₁ : f₁ ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : f₂ ∈ Set.Icc (0 : ℝ) 1) (h12 : f₁ < f₂) :
    (f₂ ^ 2 - 1) ^ 2 < (f₁ ^ 2 - 1) ^ 2 := by
  have hsq : f₁ ^ 2 < f₂ ^ 2 := by nlinarith [hf₁.1, h12]
  have hle : f₂ ^ 2 ≤ 1 := by nlinarith [hf₂.1, hf₂.2]
  have hpos1 : 0 < f₂ ^ 2 - f₁ ^ 2 := sub_pos.mpr hsq
  have hpos2 : 0 < 2 - f₁ ^ 2 - f₂ ^ 2 := by linarith
  have hdiff : (f₁ ^ 2 - 1) ^ 2 - (f₂ ^ 2 - 1) ^ 2 =
      (f₂ ^ 2 - f₁ ^ 2) * (2 - f₁ ^ 2 - f₂ ^ 2) := by ring
  linarith [mul_pos hpos1 hpos2]

/-- For `β * σ > 0` and `e ≠ 0`, `G` is strictly decreasing on `[0, 1]` (`main.tex:446`). -/
theorem strictAntiOn_higgsSourceG {β σ e : ℝ} (hβσ : 0 < β * σ) (he : e ≠ 0) :
    StrictAntiOn (higgsSourceG β σ e) (Set.Icc (0 : ℝ) 1) := by
  have hσ : σ ≠ 0 := by intro h; simp [h] at hβσ
  have hcoeff : 0 < β * e ^ 2 / (2 * σ) := by
    have heq : β * e ^ 2 / (2 * σ) = (β * σ) * (e ^ 2 / (2 * σ ^ 2)) := by
      field_simp [hσ]
    rw [heq]
    exact mul_pos hβσ (div_pos (sq_pos_of_ne_zero he) (by positivity))
  intro f₁ hf₁ f₂ hf₂ h12
  rw [higgsSourceG_apply, higgsSourceG_apply]
  exact mul_lt_mul_of_pos_left (sq_sub_one_sq_lt_of_Icc hf₁ hf₂ h12) hcoeff

/-- For `β * σ < 0` and `e ≠ 0`, `G` is strictly increasing on `[0, 1]` (`main.tex:446`). -/
theorem strictMonoOn_higgsSourceG {β σ e : ℝ} (hβσ : β * σ < 0) (he : e ≠ 0) :
    StrictMonoOn (higgsSourceG β σ e) (Set.Icc (0 : ℝ) 1) := by
  have hσ : σ ≠ 0 := by intro h; simp [h] at hβσ
  have hcoeff : β * e ^ 2 / (2 * σ) < 0 := by
    have heq : β * e ^ 2 / (2 * σ) = (β * σ) * (e ^ 2 / (2 * σ ^ 2)) := by
      field_simp [hσ]
    rw [heq]
    exact mul_neg_of_neg_of_pos hβσ (div_pos (sq_pos_of_ne_zero he) (by positivity))
  intro f₁ hf₁ f₂ hf₂ h12
  rw [higgsSourceG_apply, higgsSourceG_apply]
  exact mul_lt_mul_of_neg_left (sq_sub_one_sq_lt_of_Icc hf₁ hf₂ h12) hcoeff

/-- Global `C^∞` smoothness of the Higgs source `higgsSourceG β σ e`. -/
theorem contDiff_higgsSourceG (β σ e : ℝ) :
    ContDiff ℝ ∞ (higgsSourceG β σ e) := by
  have hfn : higgsSourceG β σ e = fun f : ℝ ↦ (β * e ^ 2 / (2 * σ)) * (f ^ 2 - 1) ^ 2 := by
    funext f
    simp [higgsSourceG_apply]
  rw [hfn]
  exact contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 2)

/-- Any `y > 0` satisfying `Φ(y; σ) ≥ 0` satisfies `1 ≤ y`. -/
theorem one_le_of_pos_of_constitutivePhi_nonneg {σ y : ℝ} (hy : 0 < y)
    (hPhi : 0 ≤ constitutivePhi σ y) : 1 ≤ y := by
  rw [constitutivePhi_apply] at hPhi
  have hpow : 0 < y ^ (2 * σ - 2) := Real.rpow_pos_of_pos hy _
  have hsub : 0 ≤ y - 1 := nonneg_of_mul_nonneg_left hPhi hpow
  linarith

/-- Inverse Function Theorem smoothness criterion for a locally unique branch `Y` solving
`Φ(Y(f); σ) = G(f)`. -/
theorem contDiffAt_branch_of_localInverse {σ β e f₀ Y₀ : ℝ} {Y : ℝ → ℝ}
    (hY0_pos : 0 < Y₀) (hd_ne : constitutivePhiDeriv σ Y₀ ≠ 0)
    (hY0_eq : constitutivePhi σ Y₀ = higgsSourceG β σ e f₀)
    (hG_nonneg : ∀ᶠ f in 𝓝 f₀, 0 ≤ higgsSourceG β σ e f)
    (huniq : ∃ U ∈ 𝓝 Y₀, ∀ᶠ f in 𝓝 f₀, ∀ y ∈ U,
      1 ≤ y → constitutivePhi σ y = higgsSourceG β σ e f → y = Y f) :
    ContDiffAt ℝ ∞ Y f₀ := by
  let d := constitutivePhiDeriv σ Y₀
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ d * t
      map_add' := fun x y ↦ mul_add d x y
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun t ↦ d⁻¹ * t
      left_inv := fun t ↦ inv_mul_cancel_left₀ hd_ne t
      right_inv := fun t ↦ mul_inv_cancel_left₀ hd_ne t
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hC : ContDiffAt ℝ ∞ (constitutivePhi σ) Y₀ := constitutivePhi_contDiffAt hY0_pos
  have hderiv : HasDerivAt (constitutivePhi σ) d Y₀ := hasDerivAt_constitutivePhi hY0_pos
  have hfderiv : HasFDerivAt (constitutivePhi σ) (L : ℝ →L[ℝ] ℝ) Y₀ :=
    hasFDerivAt_iff_hasDerivAt.mpr (by simpa [L] using hderiv)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let φ := hC.localInverse hfderiv hn
  have hφ_smooth : ContDiffAt ℝ ∞ φ (higgsSourceG β σ e f₀) := by
    rw [← hY0_eq]
    exact hC.to_localInverse hfderiv hn
  have hφ_val : φ (higgsSourceG β σ e f₀) = Y₀ := by
    rw [← hY0_eq]
    exact hC.localInverse_apply_image hfderiv hn
  have hφ_right : ∀ᶠ g in 𝓝 (higgsSourceG β σ e f₀), constitutivePhi σ (φ g) = g := by
    rw [← hY0_eq]
    exact (hC.hasStrictFDerivAt hfderiv hn).eventually_right_inverse
  have hG_smooth : ContDiffAt ℝ ∞ (higgsSourceG β σ e) f₀ :=
    (contDiff_higgsSourceG β σ e).contDiffAt
  have hG_tend : Tendsto (higgsSourceG β σ e) (𝓝 f₀) (𝓝 (higgsSourceG β σ e f₀)) :=
    hG_smooth.continuousAt.tendsto
  have hφG_tend : Tendsto (fun f ↦ φ (higgsSourceG β σ e f)) (𝓝 f₀) (𝓝 Y₀) := by
    simpa only [Function.comp_def, hφ_val] using hφ_smooth.continuousAt.tendsto.comp hG_tend
  rcases huniq with ⟨U, hU_nhds, hU_uniq⟩
  have hmemU : ∀ᶠ f in 𝓝 f₀, φ (higgsSourceG β σ e f) ∈ U := hφG_tend.eventually hU_nhds
  have hpos : ∀ᶠ f in 𝓝 f₀, 0 < φ (higgsSourceG β σ e f) :=
    hφG_tend.eventually (Ioi_mem_nhds hY0_pos)
  have hright : ∀ᶠ f in 𝓝 f₀,
      constitutivePhi σ (φ (higgsSourceG β σ e f)) = higgsSourceG β σ e f :=
    hG_tend.eventually hφ_right
  have heq : Y =ᶠ[𝓝 f₀] fun f ↦ φ (higgsSourceG β σ e f) := by
    filter_upwards [hG_nonneg, hU_uniq, hmemU, hpos, hright] with f hGf hUf hfU hfpos hfeq
    have hge1 : 1 ≤ φ (higgsSourceG β σ e f) :=
      one_le_of_pos_of_constitutivePhi_nonneg hfpos (hfeq.symm ▸ hGf)
    exact (hUf (φ (higgsSourceG β σ e f)) hfU hge1 hfeq).symm
  exact (hφ_smooth.comp f₀ hG_smooth).congr_of_eventuallyEq heq

/-- Global `C^∞` smoothness on `ℝ` of any branch `Y` satisfying `1 ≤ Y f` and
`Φ(Y(f); σ) = G(f)` everywhere when `σ > 1/2`. -/
theorem contDiff_branch_of_gt_half {σ β e : ℝ} {Y : ℝ → ℝ} (hσ : 1 / 2 < σ)
    (hY_ge : ∀ f : ℝ, 1 ≤ Y f)
    (hY_eq : ∀ f : ℝ, constitutivePhi σ (Y f) = higgsSourceG β σ e f) :
    ContDiff ℝ ∞ Y := by
  rw [contDiff_iff_contDiffAt]
  intro f₀
  have hY0_ge1 : 1 ≤ Y f₀ := hY_ge f₀
  have hY0_pos : 0 < Y f₀ := lt_of_lt_of_le one_pos hY0_ge1
  have hd_ne : constitutivePhiDeriv σ (Y f₀) ≠ 0 :=
    (constitutivePhiDeriv_pos_of_gt_half hσ hY0_ge1).ne'
  have hG_nonneg : ∀ f : ℝ, 0 ≤ higgsSourceG β σ e f := fun f ↦ by
    rw [← hY_eq f, constitutivePhi_apply]
    exact mul_nonneg (sub_nonneg.mpr (hY_ge f))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hY_ge f)) _).le
  have hstrict := strictMonoOn_constitutivePhi_of_gt_half hσ
  exact contDiffAt_branch_of_localInverse hY0_pos hd_ne (hY_eq f₀)
    (Eventually.of_forall hG_nonneg)
    ⟨Set.univ, univ_mem, Eventually.of_forall fun f y _ hy1 hyEq ↦
      hstrict.injOn hy1 (hY_ge f) (hyEq.trans (hY_eq f).symm)⟩

/-- For `σ > 1/2`, `β > 0`, and any `e`, there exists a `C^∞` branch `Y : ℝ → ℝ` (smooth on all of
`ℝ`, and hence on `[0, 1]`) with `1 ≤ Y f` and `Φ(Y(f); σ) = G(f)` for `f ∈ [0, 1]`. -/
theorem exists_smooth_branch_gt_half {σ β e : ℝ} (hσ : 1 / 2 < σ) (hβ : 0 < β) :
    ∃ Y : ℝ → ℝ,
      (∀ f ∈ Set.Icc (0 : ℝ) 1, 1 ≤ Y f ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) ∧
        ContDiff ℝ ∞ Y ∧ ContDiffOn ℝ ∞ Y (Set.Icc 0 1) := by
  have hσpos : 0 < σ := by linarith
  have hex : ∀ f : ℝ, ∃! y ∈ Set.Ici (1 : ℝ),
      constitutivePhi σ y = higgsSourceG β σ e f :=
    fun f ↦ existsUnique_constitutivePhi_of_gt_half hσ (higgsSourceG_nonneg hβ hσpos)
  let Y : ℝ → ℝ := fun f ↦ Classical.choose (hex f)
  have hY_spec : ∀ f : ℝ, 1 ≤ Y f ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f := by
    intro f
    exact (Classical.choose_spec (hex f)).1
  have hY_smooth : ContDiff ℝ ∞ Y :=
    contDiff_branch_of_gt_half hσ (fun f ↦ (hY_spec f).1) (fun f ↦ (hY_spec f).2)
  exact ⟨Y, fun f _ ↦ hY_spec f, hY_smooth, hY_smooth.contDiffOn⟩

/-- Uniqueness on `[0, 1]` for the `σ > 1/2` constitutive branch: any branch `Y'` on `[0, 1]`
satisfying `1 ≤ Y' f` and `Φ(Y'(f); σ) = G(f)` agrees on `[0, 1]` with the global `C^∞` branch
`Y`. -/
theorem existsUnique_branch_gt_half {σ β e : ℝ} (hσ : 1 / 2 < σ) (hβ : 0 < β) :
    ∃ Y : ℝ → ℝ,
      ((∀ f ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Y f ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) ∧
        ContDiff ℝ ∞ Y ∧ ContDiffOn ℝ ∞ Y (Set.Icc 0 1)) ∧
      ∀ Y' : ℝ → ℝ,
        (∀ f ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Y' f ∧ constitutivePhi σ (Y' f) = higgsSourceG β σ e f) →
        Set.EqOn Y' Y (Set.Icc 0 1) := by
  obtain ⟨Y, hY, hYsmooth, hYon⟩ := exists_smooth_branch_gt_half hσ hβ
  refine ⟨Y, ⟨hY, hYsmooth, hYon⟩, fun Y' hY' f hf ↦ ?_⟩
  exact (strictMonoOn_constitutivePhi_of_gt_half hσ).injOn
    (hY' f hf).1 (hY f hf).1 ((hY' f hf).2.trans (hY f hf).2.symm)

/-- For `0 < σ < 1/2`, `β > 0`, `e ≠ 0`, and `β < (2σ / e^2) * Φ_max(σ)`, there exists a `C^∞`
branch `Y` on `[0, 1]` satisfying `1 ≤ Y f < Y_c` and `Φ(Y(f); σ) = G(f)`. -/
theorem exists_smooth_branch_lt_half {σ β e : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hβ0 : 0 < β) (he : e ≠ 0) (hβ1 : β < (2 * σ / e ^ 2) * phiMax σ) :
    ∃ Y : ℝ → ℝ,
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        1 ≤ Y f ∧ Y f < criticalY σ ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) ∧
        ContDiffOn ℝ ∞ Y (Set.Icc 0 1) := by
  have hGmax : β * e ^ 2 / (2 * σ) < phiMax σ := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hmul := mul_lt_mul_of_pos_right hβ1 (div_pos he2 (by positivity : 0 < 2 * σ))
    have hsimp : (2 * σ / e ^ 2 * phiMax σ) * (e ^ 2 / (2 * σ)) = phiMax σ := by
      field_simp [he2.ne', hσ0.ne']
    have hsimp2 : β * (e ^ 2 / (2 * σ)) = β * e ^ 2 / (2 * σ) := by ring
    linarith
  let P (f : ℝ) : Prop := higgsSourceG β σ e f < phiMax σ
  have hex : ∀ f : ℝ, P f → ∃! y ∈ Set.Ico 1 (criticalY σ),
      constitutivePhi σ y = higgsSourceG β σ e f :=
    fun f hf ↦ existsUnique_constitutivePhi_lower_of_lt_half hσ1
      (higgsSourceG_nonneg hβ0 hσ0) hf
  let Y : ℝ → ℝ := fun f ↦ if hf : P f then Classical.choose (hex f hf) else 1
  have hY_mem : ∀ f ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ Y f ∧ Y f < criticalY σ ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f := by
    intro f hf
    have hPf : P f := lt_of_le_of_lt (higgsSourceG_range hβ0 hσ0 hf).2 hGmax
    have hYf : Y f = Classical.choose (hex f hPf) := by
      dsimp only [Y]; split_ifs; rfl
    rcases Classical.choose_spec (hex f hPf) with ⟨⟨h1, hlt⟩, _⟩
    exact ⟨hYf ▸ h1.1, hYf ▸ h1.2, hYf ▸ hlt⟩
  refine ⟨Y, hY_mem, ?_⟩
  intro f₀ hf₀
  have hPf0 : P f₀ := lt_of_le_of_lt (higgsSourceG_range hβ0 hσ0 hf₀).2 hGmax
  rcases hY_mem f₀ hf₀ with ⟨hY0_ge1, hY0_lt, hY0_eq⟩
  have hY0_pos : 0 < Y f₀ := lt_of_lt_of_le one_pos hY0_ge1
  have hd_ne : constitutivePhiDeriv σ (Y f₀) ≠ 0 :=
    (constitutivePhiDeriv_pos_on_Ioo_of_lt_half hσ1 hY0_pos hY0_lt).ne'
  have hG_cont : ContinuousAt (higgsSourceG β σ e) f₀ :=
    (contDiff_higgsSourceG β σ e).contDiffAt.continuousAt
  have hP_ev : ∀ᶠ f in 𝓝 f₀, P f := hG_cont.tendsto.eventually (Iio_mem_nhds hPf0)
  have huniq : ∃ U ∈ 𝓝 (Y f₀), ∀ᶠ f in 𝓝 f₀, ∀ y ∈ U,
      1 ≤ y → constitutivePhi σ y = higgsSourceG β σ e f → y = Y f := by
    refine ⟨Set.Iio (criticalY σ), Iio_mem_nhds hY0_lt, ?_⟩
    filter_upwards [hP_ev] with f hPf y hyLt hy1 hyEq
    have hYf : Y f = Classical.choose (hex f hPf) := by
      dsimp only [Y]; split_ifs; rfl
    rw [hYf]
    exact (Classical.choose_spec (hex f hPf)).2 y ⟨⟨hy1, hyLt⟩, hyEq⟩
  have hsmooth : ContDiffAt ℝ ∞ Y f₀ :=
    contDiffAt_branch_of_localInverse hY0_pos hd_ne hY0_eq
      (Eventually.of_forall fun _ ↦ higgsSourceG_nonneg hβ0 hσ0) huniq
  exact hsmooth.contDiffWithinAt

/-- Uniqueness on `[0, 1]` for the `0 < σ < 1/2` lower constitutive branch: any branch `Y'` on
`[0, 1]` satisfying `1 ≤ Y' f < Y_c` and `Φ(Y'(f); σ) = G(f)` agrees on `[0, 1]` with the `C^∞`
lower branch `Y`. -/
theorem existsUnique_branch_lt_half {σ β e : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hβ0 : 0 < β) (he : e ≠ 0) (hβ1 : β < (2 * σ / e ^ 2) * phiMax σ) :
    ∃ Y : ℝ → ℝ,
      ((∀ f ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Y f ∧ Y f < criticalY σ ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) ∧
        ContDiffOn ℝ ∞ Y (Set.Icc 0 1)) ∧
      ∀ Y' : ℝ → ℝ,
        (∀ f ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Y' f ∧ Y' f < criticalY σ ∧ constitutivePhi σ (Y' f) = higgsSourceG β σ e f) →
        Set.EqOn Y' Y (Set.Icc 0 1) := by
  obtain ⟨Y, hY, hYon⟩ := exists_smooth_branch_lt_half hσ0 hσ1 hβ0 he hβ1
  refine ⟨Y, ⟨hY, hYon⟩, fun Y' hY' f hf ↦ ?_⟩
  exact (strictMonoOn_constitutivePhi_left_of_lt_half hσ1).injOn
    ⟨(hY' f hf).1, (hY' f hf).2.1.le⟩ ⟨(hY f hf).1, (hY f hf).2.1.le⟩
    ((hY' f hf).2.2.trans (hY f hf).2.2.symm)

/-- For `σ = 1/2`, `β > 0`, `e ≠ 0`, and `β < 1 / e^2`, the explicit function
`Y(f) = (1 - β e^2 (f^2 - 1)^2)⁻¹` satisfies `1 ≤ Y f`, `Φ(Y(f); 1/2) = G(f)`, and is `C^∞`
on `[0, 1]`. -/
theorem exists_smooth_branch_eq_half {β e : ℝ} (hβ0 : 0 < β) (he : e ≠ 0)
    (hβ1 : β < 1 / e ^ 2) :
    let Y : ℝ → ℝ := fun f ↦ (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)⁻¹
    (∀ f ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ Y f ∧ constitutivePhi (1 / 2) (Y f) = higgsSourceG β (1 / 2) e f) ∧
      ContDiffOn ℝ ∞ Y (Set.Icc 0 1) := by
  intro Y
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hbe2 : β * e ^ 2 < 1 := by
    have h := (lt_div_iff₀ he2).mp hβ1
    simpa [one_div] using h
  have hden : ∀ f ∈ Set.Icc (0 : ℝ) 1,
      0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 ∧ 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1 := by
    intro f hf
    have hsq : f ^ 2 ≤ 1 := by nlinarith [hf.1, hf.2]
    have h0 : 0 ≤ f ^ 2 := sq_nonneg f
    have hbound : (f ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
    have hnonneg : 0 ≤ β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
    have hle : β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ β * e ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have hlt1 : β * e ^ 2 * (f ^ 2 - 1) ^ 2 < 1 := by linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases hden f hf with ⟨hpos, hle1⟩
    have hY1 : 1 ≤ Y f := (one_le_inv₀ hpos).mpr hle1
    have hYne : Y f ≠ 0 := (inv_pos.mpr hpos).ne'
    refine ⟨hY1, ?_⟩
    rw [constitutivePhi_half hYne]
    simp only [Y, inv_inv, higgsSourceG_apply]
    ring
  · intro f₀ hf₀
    have hne : 1 - β * e ^ 2 * (f₀ ^ 2 - 1) ^ 2 ≠ 0 := (hden f₀ hf₀).1.ne'
    have hpoly : ContDiffAt ℝ ∞ (fun f : ℝ ↦ 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) f₀ :=
      (contDiff_const.sub (contDiff_const.mul (((contDiff_id.pow 2).sub
        contDiff_const).pow 2))).contDiffAt
    exact (hpoly.inv hne).contDiffWithinAt

/-- Boundary and supercritical nonexistence for `σ = 1/2`: when `e ≠ 0` and `1 / e^2 ≤ β`,
`1 ≤ G(0)` and `Φ(Y; 1/2) = G(0)` has no solution `Y > 0`. -/
theorem no_branch_above_max_eq_half {β e : ℝ} (he : e ≠ 0) (hβ : 1 / e ^ 2 ≤ β) :
    1 ≤ higgsSourceG β (1 / 2) e 0 ∧
      ¬ ∃ Y : ℝ, 0 < Y ∧ constitutivePhi (1 / 2) Y = higgsSourceG β (1 / 2) e 0 := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hG : higgsSourceG β (1 / 2) e 0 = β * e ^ 2 := by
    rw [higgsSourceG_zero (by norm_num)]
    ring
  have h1 : 1 ≤ higgsSourceG β (1 / 2) e 0 := by
    rw [hG]
    have hmul := mul_le_mul_of_nonneg_right hβ he2.le
    have hsimp : (1 / e ^ 2) * e ^ 2 = 1 := by field_simp [he2.ne']
    linarith
  refine ⟨h1, ?_⟩
  rintro ⟨Y, hY0, hYeq⟩
  have hlt := constitutivePhi_half_lt_one hY0
  linarith

/-- Disproof of the `≤` boundary in `main.tex:535`: when `σ = 1/2`, `e ≠ 0`, and `β = 1 / e^2`,
`β ≤ 1 / e^2` holds, yet `Φ(Y; 1/2) = G(0)` has no solution `Y > 0`. -/
theorem no_branch_sigma_eq_half_boundary {β e : ℝ} (he : e ≠ 0) (hβ : β = 1 / e ^ 2) :
    β ≤ 1 / e ^ 2 ∧
      ¬ ∃ Y : ℝ, 0 < Y ∧ constitutivePhi (1 / 2) Y = higgsSourceG β (1 / 2) e 0 :=
  ⟨hβ.le, (no_branch_above_max_eq_half he hβ.ge).2⟩

/-- Mean-value quadratic bound near `Y_c`: for `0 < σ < 1/2` and `1 ≤ y ≤ Y_c`,
`Φ_max(σ) - Φ(y; σ) ≤ (1 - 2σ) * (Y_c - y)^2`. -/
theorem phiMax_sub_constitutivePhi_le {σ y : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hy1 : 1 ≤ y) (hyc : y ≤ criticalY σ) :
    phiMax σ - constitutivePhi σ y ≤ (1 - 2 * σ) * (criticalY σ - y) ^ 2 := by
  rcases eq_or_lt_of_le hyc with rfl | hlt
  · rw [constitutivePhi_criticalY_eq_phiMax hσ1, sub_self, sub_self, sq, mul_zero, mul_zero]
  · have hcont : ContinuousOn (constitutivePhi σ) (Set.Icc y (criticalY σ)) :=
      continuousOn_constitutivePhi_of_pos fun t ht ↦
        lt_of_lt_of_le (lt_of_lt_of_le one_pos hy1) ht.1
    have hderiv : ∀ t ∈ Set.Ioo y (criticalY σ),
        HasDerivAt (constitutivePhi σ) (constitutivePhiDeriv σ t) t :=
      fun t ht ↦ hasDerivAt_constitutivePhi (lt_trans (lt_of_lt_of_le one_pos hy1) ht.1)
    rcases exists_hasDerivAt_eq_slope (constitutivePhi σ) (constitutivePhiDeriv σ) hlt hcont
      hderiv with ⟨ξ, hξ, hslope⟩
    rw [constitutivePhi_criticalY_eq_phiMax hσ1, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    have hξ1 : 1 ≤ ξ := le_trans hy1 hξ.1.le
    have hexpNeg : 2 * σ - 3 ≤ 0 := by linarith
    have hpowLe : ξ ^ (2 * σ - 3) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos one_pos hξ1 hexpNeg
      simpa using h
    have hdξ : constitutivePhiDeriv σ ξ ≤ (1 - 2 * σ) * (criticalY σ - y) := by
      have h2σ : 2 * σ - 1 ≠ 0 := by intro h; linarith
      have hfac : constitutivePhiDeriv σ ξ =
          (1 - 2 * σ) * ξ ^ (2 * σ - 3) * (criticalY σ - ξ) := by
        rw [constitutivePhiDeriv_apply, criticalY_apply]
        field_simp [h2σ]
        ring
      rw [hfac]
      have hnonneg1 : 0 ≤ 1 - 2 * σ := by linarith
      have hnonneg2 : 0 ≤ criticalY σ - ξ := by linarith [hξ.2]
      have h1 : (1 - 2 * σ) * ξ ^ (2 * σ - 3) ≤ 1 - 2 * σ := by nlinarith
      have h2 : (1 - 2 * σ) * ξ ^ (2 * σ - 3) * (criticalY σ - ξ) ≤
          (1 - 2 * σ) * (criticalY σ - ξ) := mul_le_mul_of_nonneg_right h1 hnonneg2
      have h3 : (1 - 2 * σ) * (criticalY σ - ξ) ≤ (1 - 2 * σ) * (criticalY σ - y) :=
        mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hnonneg1
      exact h2.trans h3
    have hmul : constitutivePhiDeriv σ ξ * (criticalY σ - y) ≤
        (1 - 2 * σ) * (criticalY σ - y) ^ 2 := by
      have hnonneg : 0 ≤ criticalY σ - y := by linarith
      nlinarith
    linarith [hslope]

/-- Disproof of `main.tex:505,511`: at the equality boundary `β = (2σ / e^2) * Φ_max(σ)` for
`0 < σ < 1/2`, `β e^2 / (2σ) ≤ Φ_max(σ)` holds, yet any `Y ≥ 1` solving `Φ(Y; σ) = G(0)` must
equal `Y_c` (so `Φ'(Y; σ) = 0`), and any branch `Y(f) ∈ [1, Y_c]` near `0` solving
`Φ(Y(f); σ) = G(f)` is not differentiable at `0`. -/
theorem critical_point_reached_sigma_lt_half_boundary {σ β e : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (he : e ≠ 0) (hβ : β = (2 * σ / e ^ 2) * phiMax σ) :
    β * e ^ 2 / (2 * σ) ≤ phiMax σ ∧
      (∀ Y : ℝ, 1 ≤ Y → constitutivePhi σ Y = higgsSourceG β σ e 0 →
        Y = criticalY σ ∧ constitutivePhiDeriv σ Y = 0) ∧
      (∀ Y : ℝ → ℝ, (∀ᶠ f in 𝓝 (0 : ℝ),
        1 ≤ Y f ∧ Y f ≤ criticalY σ ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) →
        ¬ DifferentiableAt ℝ Y 0) := by
  have hcoeff : β * e ^ 2 / (2 * σ) = phiMax σ := by
    rw [hβ]
    field_simp [he, hσ0.ne']
  refine ⟨hcoeff.le, ?_, ?_⟩
  · intro Y hY1 hYeq
    have hG0 : higgsSourceG β σ e 0 = phiMax σ := by rw [higgsSourceG_zero hσ0.ne', hcoeff]
    have hYc : Y = criticalY σ := by
      by_contra hne
      have hlt := (constitutivePhi_range_of_lt_half hσ1 hY1).2.2 hne
      linarith
    have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
    exact ⟨hYc, (constitutivePhiDeriv_eq_zero_iff hσ1.ne hYpos).mpr hYc⟩
  · intro Y hYev hdiff
    have hY0 := hYev.self_of_nhds
    have hG0 : higgsSourceG β σ e 0 = phiMax σ := by rw [higgsSourceG_zero hσ0.ne', hcoeff]
    have hY0_eq : Y 0 = criticalY σ := by
      by_contra hne
      have hlt := (constitutivePhi_range_of_lt_half hσ1 hY0.1).2.2 hne
      linarith [hY0.2.2]
    have hd : HasDerivAt Y (deriv Y 0) 0 := hdiff.hasDerivAt
    have hslopeTend : Tendsto (fun f : ℝ ↦ f⁻¹ * (Y f - Y 0)) (𝓝[≠] 0)
        (𝓝 (deriv Y 0)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun f ↦ ?_
      rw [slope_def_field, sub_zero, div_eq_inv_mul]
    have hle0 : deriv Y 0 ≤ 0 := by
      have ht : Tendsto (fun f : ℝ ↦ f⁻¹ * (Y f - Y 0)) (𝓝[>] 0) (𝓝 (deriv Y 0)) :=
        hslopeTend.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
      have hev : ∀ᶠ f : ℝ in 𝓝[>] 0, f⁻¹ * (Y f - Y 0) ≤ 0 := by
        filter_upwards [hYev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with f hf hpos
        rw [hY0_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by linarith [hf.2.1])
      exact le_of_tendsto ht hev
    have hge0 : 0 ≤ deriv Y 0 := by
      have ht : Tendsto (fun f : ℝ ↦ f⁻¹ * (Y f - Y 0)) (𝓝[<] 0) (𝓝 (deriv Y 0)) :=
        hslopeTend.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
      have hev : ∀ᶠ f : ℝ in 𝓝[<] 0, 0 ≤ f⁻¹ * (Y f - Y 0) := by
        filter_upwards [hYev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with f hf hneg
        rw [hY0_eq]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (by linarith [hf.2.1])
      exact ge_of_tendsto ht hev
    have hd0 : deriv Y 0 = 0 := le_antisymm hle0 hge0
    have hslopeSq : Tendsto (fun f : ℝ ↦ (1 - 2 * σ) * (f⁻¹ * (Y f - Y 0)) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun f : ℝ ↦ (1 - 2 * σ) * (f⁻¹ * (Y f - Y 0)) ^ 2)
          (𝓝[≠] 0) (𝓝 ((1 - 2 * σ) * (deriv Y 0) ^ 2)) :=
        Tendsto.const_mul _ (hslopeTend.pow 2)
      simpa [hd0] using h0
    have hG_tend : Tendsto (fun f : ℝ ↦ phiMax σ * (2 - f ^ 2))
        (𝓝[≠] 0) (𝓝 (2 * phiMax σ)) := by
      have hc : Continuous (fun f : ℝ ↦ phiMax σ * (2 - f ^ 2)) := by fun_prop
      have h0 : Tendsto (fun f : ℝ ↦ phiMax σ * (2 - f ^ 2))
          (𝓝[≠] 0) (𝓝 (phiMax σ * (2 - (0 : ℝ) ^ 2))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [mul_comm] using h0
    have hle_ev : ∀ᶠ f : ℝ in 𝓝[≠] 0,
        phiMax σ * (2 - f ^ 2) ≤ (1 - 2 * σ) * (f⁻¹ * (Y f - Y 0)) ^ 2 := by
      filter_upwards [hYev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with f hf hne
      have hne' : f ≠ 0 := hne
      have hG_diff : (phiMax σ - higgsSourceG β σ e f) / f ^ 2 = phiMax σ * (2 - f ^ 2) := by
        rw [higgsSourceG_apply, ← hcoeff]
        field_simp [hne']
        ring
      have hPhi_le := phiMax_sub_constitutivePhi_le hσ0 hσ1 hf.1 hf.2.1
      rw [hf.2.2] at hPhi_le
      have hsqPos : 0 < f ^ 2 := sq_pos_of_ne_zero hne'
      have hdiv := div_le_div_of_nonneg_right hPhi_le hsqPos.le
      rw [hG_diff] at hdiv
      have hrhs : (1 - 2 * σ) * (criticalY σ - Y f) ^ 2 / f ^ 2 =
          (1 - 2 * σ) * (f⁻¹ * (Y f - Y 0)) ^ 2 := by
        rw [hY0_eq]
        field_simp [hne']
        ring
      linarith
    have hcontra : 2 * phiMax σ ≤ 0 := le_of_tendsto_of_tendsto hG_tend hslopeSq hle_ev
    linarith [phiMax_pos_of_lt_half hσ1]

/-- Supercritical nonexistence for `0 < σ < 1/2`: when `(2σ / e^2) * Φ_max(σ) < β`,
`Φ(Y; σ) = G(0)` has no solution `Y ≥ 1`. -/
theorem no_branch_above_max_lt_half {σ β e : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (he : e ≠ 0) (hβ : (2 * σ / e ^ 2) * phiMax σ < β) :
    ¬ ∃ Y : ℝ, 1 ≤ Y ∧ constitutivePhi σ Y = higgsSourceG β σ e 0 := by
  rintro ⟨Y, hY1, hYeq⟩
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hGmax : phiMax σ < higgsSourceG β σ e 0 := by
    rw [higgsSourceG_zero hσ0.ne']
    have hmul := mul_lt_mul_of_pos_right hβ (div_pos he2 (by positivity : 0 < 2 * σ))
    have hsimp : (2 * σ / e ^ 2 * phiMax σ) * (e ^ 2 / (2 * σ)) = phiMax σ := by
      field_simp [he2.ne', hσ0.ne']
    have hsimp2 : β * (e ^ 2 / (2 * σ)) = β * e ^ 2 / (2 * σ) := by ring
    linarith
  have hle := (constitutivePhi_range_of_lt_half hσ1 hY1).2.1
  linarith

/-! ### Potential Positivity and Induced Smooth Bogomol'nyi Equations -/

/-- Vacuum normalization `bpsPotentialOfY β σ 1 = 0`. -/
theorem bpsPotentialOfY_one (β σ : ℝ) : bpsPotentialOfY β σ 1 = 0 := by
  rw [bpsPotentialOfY_def, Real.one_rpow, Real.one_rpow]
  ring

private lemma hasDerivAt_bpsPotentialOfY_factored {β σ Y : ℝ} (hβ : β ≠ 0) (hY : 0 < Y) :
    HasDerivAt (bpsPotentialOfY β σ)
      ((σ / β) * Y ^ (σ - 2) * ((2 * σ - 1) * Y - (2 * σ - 2))) Y := by
  refine (hasDerivAt_bpsPotentialOfY hβ hY).congr_deriv ?_
  have hexp : Y ^ (σ - 1) = Y ^ (σ - 2) * Y := by
    have hsplit : σ - 1 = (σ - 2) + 1 := by ring
    rw [hsplit, Real.rpow_add hY, Real.rpow_one]
  rw [hexp]
  field_simp [hβ]

/-- For `β > 0` and `σ ≥ 1/2`, `bpsPotentialOfY β σ` is strictly increasing on `[1, ∞)`. -/
theorem bpsPotentialOfY_strictMonoOn_of_ge_half {β σ : ℝ} (hβ : 0 < β) (hσ : 1 / 2 ≤ σ) :
    StrictMonoOn (bpsPotentialOfY β σ) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro Y hY
    exact (hasDerivAt_bpsPotentialOfY hβ.ne'
      (lt_of_lt_of_le one_pos hY)).continuousAt.continuousWithinAt
  · intro Y hY
    rw [interior_Ici] at hY
    have hYpos : 0 < Y := lt_trans zero_lt_one hY
    rw [(hasDerivAt_bpsPotentialOfY_factored hβ.ne' hYpos).deriv]
    have hσpos : 0 < σ := by linarith
    have hcoeff : 0 < (σ / β) * Y ^ (σ - 2) :=
      mul_pos (div_pos hσpos hβ) (Real.rpow_pos_of_pos hYpos _)
    have hlin : 0 < (2 * σ - 1) * Y - (2 * σ - 2) := by
      have h1 : 0 ≤ (2 * σ - 1) * (Y - 1) :=
        mul_nonneg (by linarith) (by linarith [Set.mem_Ioi.mp hY])
      linarith
    exact mul_pos hcoeff hlin

/-- For `β > 0`, `σ ≥ 1/2`, and `Y ≥ 1`, `bpsPotentialOfY β σ Y ≥ 0`. -/
theorem bpsPotentialOfY_nonneg_of_ge_half {β σ Y : ℝ} (hβ : 0 < β) (hσ : 1 / 2 ≤ σ)
    (hY : 1 ≤ Y) : 0 ≤ bpsPotentialOfY β σ Y := by
  rw [← bpsPotentialOfY_one β σ]
  exact (bpsPotentialOfY_strictMonoOn_of_ge_half hβ hσ).monotoneOn
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hY) hY

/-- For `β > 0`, `σ ≥ 1/2`, and `Y > 1`, `bpsPotentialOfY β σ Y > 0`. -/
theorem bpsPotentialOfY_pos_of_ge_half {β σ Y : ℝ} (hβ : 0 < β) (hσ : 1 / 2 ≤ σ)
    (hY : 1 < Y) : 0 < bpsPotentialOfY β σ Y := by
  rw [← bpsPotentialOfY_one β σ]
  exact bpsPotentialOfY_strictMonoOn_of_ge_half hβ hσ
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hY.le) hY

/-- For `β > 0` and `0 < σ < 1/2`, `bpsPotentialOfY β σ` is strictly increasing on `[1, Y_c]`. -/
theorem bpsPotentialOfY_strictMonoOn_of_lt_half {β σ : ℝ} (hβ : 0 < β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    StrictMonoOn (bpsPotentialOfY β σ) (Set.Icc 1 (criticalY σ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (criticalY σ)) ?_ ?_
  · intro Y hY
    exact (hasDerivAt_bpsPotentialOfY hβ.ne'
      (lt_of_lt_of_le one_pos hY.1)).continuousAt.continuousWithinAt
  · intro Y hY
    rw [interior_Icc] at hY
    have hYpos : 0 < Y := lt_trans zero_lt_one hY.1
    rw [(hasDerivAt_bpsPotentialOfY_factored hβ.ne' hYpos).deriv]
    have hcoeff : 0 < (σ / β) * Y ^ (σ - 2) :=
      mul_pos (div_pos hσ0 hβ) (Real.rpow_pos_of_pos hYpos _)
    have hfac : (2 * σ - 1) * Y - (2 * σ - 2) = (1 - 2 * σ) * (criticalY σ - Y) := by
      have h2σ : 2 * σ - 1 ≠ 0 := by intro h; linarith
      rw [criticalY_apply]
      field_simp [h2σ]
      ring
    rw [hfac]
    exact mul_pos hcoeff (mul_pos (by linarith) (by linarith [hY.2]))

/-- For `β > 0`, `0 < σ < 1/2`, and `1 ≤ Y ≤ Y_c`, `bpsPotentialOfY β σ Y ≥ 0`. -/
theorem bpsPotentialOfY_nonneg_of_lt_half {β σ Y : ℝ} (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ < 1 / 2) (hY1 : 1 ≤ Y) (hYc : Y ≤ criticalY σ) :
    0 ≤ bpsPotentialOfY β σ Y := by
  have h1c : (1 : ℝ) ∈ Set.Icc 1 (criticalY σ) :=
    ⟨le_rfl, (one_lt_criticalY_of_lt_half hσ1).le⟩
  rw [← bpsPotentialOfY_one β σ]
  exact (bpsPotentialOfY_strictMonoOn_of_lt_half hβ hσ0 hσ1).monotoneOn
    h1c ⟨hY1, hYc⟩ hY1

/-- For `β > 0`, `0 < σ < 1/2`, and `1 < Y ≤ Y_c`, `bpsPotentialOfY β σ Y > 0`. -/
theorem bpsPotentialOfY_pos_of_lt_half {β σ Y : ℝ} (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ < 1 / 2) (hY1 : 1 < Y) (hYc : Y ≤ criticalY σ) :
    0 < bpsPotentialOfY β σ Y := by
  have h1c : (1 : ℝ) ∈ Set.Icc 1 (criticalY σ) :=
    ⟨le_rfl, (one_lt_criticalY_of_lt_half hσ1).le⟩
  rw [← bpsPotentialOfY_one β σ]
  exact bpsPotentialOfY_strictMonoOn_of_lt_half hβ hσ0 hσ1 h1c ⟨hY1.le, hYc⟩ hY1

/-- Derivative compatibility for a potential `V` locally agreeing with `bpsPotentialOfY β σ ∘ Y`
along a branch `Y` solving `Φ(Y(x); σ) = G(x)` near `f`. -/
theorem hasDerivAt_of_bpsPotentialOfY {β σ e f : ℝ} {Y V : ℝ → ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hY_pos : 0 < Y f) (hY_diff : DifferentiableAt ℝ Y f)
    (hrel : ∀ᶠ x in 𝓝 f, constitutivePhi σ (Y x) = higgsSourceG β σ e x)
    (hVeq : ∀ᶠ x in 𝓝 f, V x = bpsPotentialOfY β σ (Y x)) :
    HasDerivAt V (2 * f * (e ^ 2 * (f ^ 2 - 1) * Y f ^ (1 - σ))) f := by
  have hrel' : (fun x ↦ (Y x - 1) * Y x ^ (2 * σ - 2)) =ᶠ[𝓝 f]
      fun x ↦ (β * e ^ 2 / (2 * σ)) * (x ^ 2 - 1) ^ 2 := by
    filter_upwards [hrel] with x hx
    simpa [constitutivePhi_apply, higgsSourceG_apply] using hx
  exact (hasDerivAt_bpsPotential_of_constitutive hβ hσ hY_pos hY_diff hrel').congr_of_eventuallyEq
    hVeq

/-- Induced Bogomol'nyi gauge right-hand side and Higgs potential along any `C^∞` admissible
branch `Y` on `[0, 1]` (`main.tex:330, 539`): both `gaugeRHS(f) = e^2 (f^2 - 1) Y(f)^(1 - σ)`
and `V(f) = bpsPotentialOfY β σ (Y f)` are `C^∞` on `[0, 1]`, satisfy the vacuum normalization
`V(1) = 0`, and satisfy the Euler--Lagrange compatibility relation `V'(f) = 2 f * gaugeRHS(f)` on
`(0, 1)`. -/
theorem smooth_bogomolnyi_rhs_and_potential_of_branch {β σ e : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    {Y : ℝ → ℝ} (hY_ge : ∀ f ∈ Set.Icc (0 : ℝ) 1, 1 ≤ Y f)
    (hY_eq : ∀ f ∈ Set.Icc (0 : ℝ) 1, constitutivePhi σ (Y f) = higgsSourceG β σ e f)
    (hY_smooth : ContDiffOn ℝ ∞ Y (Set.Icc 0 1)) :
    let gaugeRHS : ℝ → ℝ := fun f ↦ e ^ 2 * (f ^ 2 - 1) * Y f ^ (1 - σ)
    let V : ℝ → ℝ := fun f ↦ bpsPotentialOfY β σ (Y f)
    ContDiffOn ℝ ∞ gaugeRHS (Set.Icc 0 1) ∧
      ContDiffOn ℝ ∞ V (Set.Icc 0 1) ∧
      V 1 = 0 ∧
      ∀ f ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (2 * f * gaugeRHS f) f := by
  intro gaugeRHS V
  have hY_rpow_smooth : ∀ p : ℝ, ContDiffOn ℝ ∞ (fun f ↦ Y f ^ p) (Set.Icc 0 1) := by
    intro p f hf
    have hY_ne : Y f ≠ 0 := (lt_of_lt_of_le one_pos (hY_ge f hf)).ne'
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) hY_ne).comp_contDiffWithinAt f
      (hY_smooth f hf)
  have hgauge_smooth : ContDiffOn ℝ ∞ gaugeRHS (Set.Icc 0 1) := by
    have hpoly : ContDiffOn ℝ ∞ (fun f : ℝ ↦ e ^ 2 * (f ^ 2 - 1)) (Set.Icc 0 1) :=
      (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).contDiffOn
    exact hpoly.mul (hY_rpow_smooth (1 - σ))
  have hV_smooth : ContDiffOn ℝ ∞ V (Set.Icc 0 1) := by
    have hV_eq : V = fun f ↦
        ((2 * σ - 1) * Y f ^ σ - 2 * σ * Y f ^ (σ - 1) + 1) / β := by
      ext f
      exact bpsPotentialOfY_def β σ (Y f)
    rw [hV_eq]
    exact (((contDiffOn_const.mul (hY_rpow_smooth σ)).sub
      (contDiffOn_const.mul (hY_rpow_smooth (σ - 1)))).add contDiffOn_const).div_const β
  have hV1 : V 1 = 0 := by
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hY1_pos : 0 < Y 1 := lt_of_lt_of_le one_pos (hY_ge 1 h1_mem)
    have hphi1 : constitutivePhi σ (Y 1) = 0 := by
      rw [hY_eq 1 h1_mem, higgsSourceG_one hσ.ne']
    rw [constitutivePhi_apply] at hphi1
    have hpow_ne : Y 1 ^ (2 * σ - 2) ≠ 0 := (Real.rpow_pos_of_pos hY1_pos _).ne'
    have hY1_eq : Y 1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hphi1).resolve_right hpow_ne)
    dsimp only [V]
    rw [hY1_eq, bpsPotentialOfY_one]
  refine ⟨hgauge_smooth, hV_smooth, hV1, ?_⟩
  intro f hf
  have hf_mem : f ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hf
  have hY_pos : 0 < Y f := lt_of_lt_of_le one_pos (hY_ge f hf_mem)
  have hY_diff : DifferentiableAt ℝ Y f :=
    (hY_smooth.differentiableOn (by decide : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
      (Icc_mem_nhds hf.1 hf.2)
  have hrel : ∀ᶠ x in 𝓝 f, constitutivePhi σ (Y x) = higgsSourceG β σ e x := by
    filter_upwards [Icc_mem_nhds hf.1 hf.2] with x hx
    exact hY_eq x hx
  simpa [V, gaugeRHS] using hasDerivAt_of_bpsPotentialOfY hβ.ne' hσ.ne' hY_pos hY_diff hrel
    (Eventually.of_forall fun _ ↦ rfl)

/-! ### Section 5.6: Admissibility of Numerical Simulation Parameters -/

/-- Section 5.6 numerical-simulation admissibility (`main.tex:800-803` and `profil_vortex.pdf`):
for `e = 1` and `β = 9/10`, the parameters satisfy the regime bounds for all five plotted values
`σ ∈ {1/2, 3/4, 1, 5/4, 3/2}`, so each choice admits a `C^∞` constitutive branch `Y` on
`[0, 1]`. -/
theorem sec5_6_numerical_params_admissible :
    let β : ℝ := 9 / 10
    let e : ℝ := 1
    (0 < β ∧ e ≠ 0 ∧ β < 1 / e ^ 2 ∧
      1 / 2 < (3 / 4 : ℝ) ∧ 1 / 2 < (1 : ℝ) ∧
      1 / 2 < (5 / 4 : ℝ) ∧ 1 / 2 < (3 / 2 : ℝ)) ∧
      ∀ σ ∈ ({1 / 2, 3 / 4, 1, 5 / 4, 3 / 2} : Set ℝ), ∃ Y : ℝ → ℝ,
        (∀ f ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Y f ∧ constitutivePhi σ (Y f) = higgsSourceG β σ e f) ∧
        ContDiffOn ℝ ∞ Y (Set.Icc 0 1) := by
  intro β e
  have hβ0 : 0 < β := by norm_num [β]
  have he0 : e ≠ 0 := by norm_num [e]
  have hβ1 : β < 1 / e ^ 2 := by norm_num [β, e]
  have h34 : 1 / 2 < (3 / 4 : ℝ) := by norm_num
  have h1 : 1 / 2 < (1 : ℝ) := by norm_num
  have h54 : 1 / 2 < (5 / 4 : ℝ) := by norm_num
  have h32 : 1 / 2 < (3 / 2 : ℝ) := by norm_num
  refine ⟨⟨hβ0, he0, hβ1, h34, h1, h54, h32⟩, ?_⟩
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, exists_smooth_branch_eq_half hβ0 he0 hβ1⟩
  · obtain ⟨Y, hY, _, hYon⟩ := exists_smooth_branch_gt_half h34 hβ0
    exact ⟨Y, hY, hYon⟩
  · obtain ⟨Y, hY, _, hYon⟩ := exists_smooth_branch_gt_half h1 hβ0
    exact ⟨Y, hY, hYon⟩
  · obtain ⟨Y, hY, _, hYon⟩ := exists_smooth_branch_gt_half h54 hβ0
    exact ⟨Y, hY, hYon⟩
  · obtain ⟨Y, hY, _, hYon⟩ := exists_smooth_branch_gt_half h32 hβ0
    exact ⟨Y, hY, hYon⟩

/-! ### Shared Continuity, Polynomial-Bound, and Small-`β` Asymptotic Helpers -/

/-- Continuity of `deriv a` at `r > 0` from `deriv a s / s = G (f s)` on `(0, ∞)`. -/
theorem continuousAt_deriv_of_ratio {a f G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = G (f s))
    (hG : ContinuousAt G (f r)) (hf : ContinuousAt f r) :
    ContinuousAt (deriv a) r := by
  have hev : deriv a =ᶠ[𝓝 r] fun s ↦ s * G (f s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have h1 := ha_bps s hs
    rw [div_eq_iff hs.ne'] at h1
    linarith
  exact (continuousAt_id.mul (hG.comp hf)).congr_of_eventuallyEq hev

/-- Quotient absolute-value bound when the denominator is at least `1`. -/
theorem abs_div_le_of_one_le {a b M : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ M) :
    |a / b| ≤ M := by
  rw [abs_div, abs_of_pos (show 0 < b by linarith)]
  have h1 : |a| / b ≤ |a| / 1 := div_le_div_of_nonneg_left (abs_nonneg a) zero_lt_one hb
  linarith [div_one |a|]

/-- Monomial absolute-value bound on `[0, 1]`. -/
theorem abs_mul_pow_le_abs (a : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    |a * x ^ k| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
  exact mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ hx0 hx1)

/-- Degree-2 polynomial absolute-value bound on `[0, 1]`. -/
theorem abs_poly2_le {x a0 a1 a2 M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |a0| + |a1| + |a2| ≤ M) :
    |a0 + a1 * x + a2 * x ^ 2| ≤ M := by
  have h1 : |a1 * x| ≤ |a1| := by simpa using abs_mul_pow_le_abs a1 hx0 hx1 1
  linarith [abs_mul_pow_le_abs a2 hx0 hx1 2, abs_add_le (a0 + a1 * x) (a2 * x ^ 2),
    abs_add_le a0 (a1 * x)]

/-- Degree-3 polynomial absolute-value bound on `[0, 1]`. -/
theorem abs_poly3_le {x a0 a1 a2 a3 M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |a0| + |a1| + |a2| + |a3| ≤ M) :
    |a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3| ≤ M := by
  have h1 : |a1 * x| ≤ |a1| := by simpa using abs_mul_pow_le_abs a1 hx0 hx1 1
  linarith [abs_mul_pow_le_abs a2 hx0 hx1 2, abs_mul_pow_le_abs a3 hx0 hx1 3,
    abs_add_le (a0 + a1 * x + a2 * x ^ 2) (a3 * x ^ 3), abs_add_le (a0 + a1 * x) (a2 * x ^ 2),
    abs_add_le a0 (a1 * x)]

/-- Degree-4 polynomial absolute-value bound on `[0, 1]`. -/
theorem abs_poly4_le {x a0 a1 a2 a3 a4 M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |a0| + |a1| + |a2| + |a3| + |a4| ≤ M) :
    |a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4| ≤ M := by
  have h1 : |a1 * x| ≤ |a1| := by simpa using abs_mul_pow_le_abs a1 hx0 hx1 1
  linarith [abs_mul_pow_le_abs a2 hx0 hx1 2, abs_mul_pow_le_abs a3 hx0 hx1 3,
    abs_mul_pow_le_abs a4 hx0 hx1 4,
    abs_add_le (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) (a4 * x ^ 4),
    abs_add_le (a0 + a1 * x + a2 * x ^ 2) (a3 * x ^ 3), abs_add_le (a0 + a1 * x) (a2 * x ^ 2),
    abs_add_le a0 (a1 * x)]

/-- Convert a cubic bound on `0 < β` with `β * c ≤ 1` into `=O[𝓝[>] 0] (fun β ↦ β ^ 3)`. -/
theorem isBigO_nhdsGT_zero_of_bound {g : ℝ → ℝ} (c C : ℝ)
    (hg : ∀ β : ℝ, 0 < β → β * c ≤ 1 → |g β| ≤ C * β ^ 3) :
    g =O[𝓝[>] (0 : ℝ)] fun β ↦ β ^ 3 := by
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hcont : Continuous (fun β : ℝ ↦ β * c) := by fun_prop
  have ht : Tendsto (fun β : ℝ ↦ β * c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (Iio_mem_nhds one_pos)] with β hβ0 hβ1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hβ0 3)]
  exact hg β hβ0 hβ1.le

/-- Extract the `β → 0⁺` limit `a` from a quadratic Taylor expansion with `O(β^3)` remainder. -/
theorem tendsto_of_isBigO_cube {g : ℝ → ℝ} {a b₁ b₂ : ℝ}
    (hO : (fun β ↦ g β - (a + b₁ * β + b₂ * β ^ 2)) =O[𝓝[>] (0 : ℝ)] fun β ↦ β ^ 3) :
    Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have hpow : Continuous (fun β : ℝ ↦ β ^ 3) := by fun_prop
  have hcubes : Tendsto (fun β : ℝ ↦ β ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun β ↦ g β - (a + b₁ * β + b₂ * β ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hO.trans_tendsto hcubes
  have hcont : Continuous (fun β ↦ a + b₁ * β + b₂ * β ^ 2) := by fun_prop
  have hpoly : Tendsto (fun β ↦ a + b₁ * β + b₂ * β ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hdiff.add hpoly

/-- Extract the `β → 0⁺` limit `A` from `F β - g β = O(β^2)` and `g β → A`. -/
theorem tendsto_of_sub_isBigO {F g : ℝ → ℝ} {A : ℝ}
    (hO : (fun β ↦ F β - g β) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2))
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  have hsq : Tendsto (fun β : ℝ ↦ β ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun β : ℝ ↦ β ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (hO.trans_tendsto hsq).add hg

end Papers.arxiv_2609_08111
end
