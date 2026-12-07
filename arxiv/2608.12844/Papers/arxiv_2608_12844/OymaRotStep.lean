module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaStep

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2608_12844.OymaCircleLift
import TauCeti.Topology.Circle.Metric
import Papers.arxiv_2608_12844.OymaWave

/-!
# Rotated Mushroom Conformal Steps and Boundary Expansion

This module formalizes the Cayley transform `oymaPhi0 : Circle \ {1} → ℝ` and rotated conformal
mushroom pairs `(oymaRotG ζ₀ θ a, oymaRotPsi ζ₀ θ a, oymaRotCurve ζ₀ θ a)` anchored at any
point `ζ₀ : Circle`, together with their $C^1$ stability, cut-arc tracking, boundary expansion
(`‖deriv (oymaRotG ζ₀ θ a) ξ‖ ≥ 1`), and trimmed curve arc-length estimates.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaPhi0`: Cayley map from `ℂ \ {1}` onto `ℂ \ {-I}` sending
  `Circle \ {1}` to `ℝ`.
* `Papers.«arxiv-2608.12844».oymaRotArc`, `Papers.«arxiv-2608.12844».oymaRotNewArc`: rotated
  source and target unimodular boundary arcs.
* `Papers.«arxiv-2608.12844».oymaRotG`, `Papers.«arxiv-2608.12844».oymaRotPsi`,
  `Papers.«arxiv-2608.12844».oymaRotCurve`: rotated mushroom conformal pair and interior curve.
* `Papers.«arxiv-2608.12844».oymaRotG_norm_deriv_ge_one` and
  `Papers.«arxiv-2608.12844».circleExp_image_Ioo_expand_of_norm_deriv_ge_one`: boundary arc-length
  non-contraction on `oymaRotArc`.
* `Papers.«arxiv-2608.12844».oymaRotG_cut_bounds` and
  `Papers.«arxiv-2608.12844».oymaRotG_near_cut_dist_le`: rotated cut-arc endpoint and near-cut
  bounds.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

private lemma circle_conj_mul_self (ζ₀ : Circle) : starRingEnd ℂ (ζ₀ : ℂ) * (ζ₀ : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp

private lemma circle_self_mul_conj (ζ₀ : Circle) : (ζ₀ : ℂ) * starRingEnd ℂ (ζ₀ : ℂ) = 1 := by
  rw [mul_comm, circle_conj_mul_self]

private lemma norm_neg_circle (ζ₀ : Circle) : ‖-(ζ₀ : ℂ)‖ = 1 := by
  rw [norm_neg, Circle.norm_coe]

private lemma norm_neg_conj_circle (ζ₀ : Circle) : ‖-(starRingEnd ℂ (ζ₀ : ℂ))‖ = 1 := by
  rw [norm_neg, Complex.norm_conj, Circle.norm_coe]

private lemma oymaRotG_conj_rel (ζ₀ : Circle) (w : ℂ) :
    -(ζ₀ : ℂ) * (-(starRingEnd ℂ (ζ₀ : ℂ)) * w) = w := by
  linear_combination w * circle_self_mul_conj ζ₀

private lemma oymaRotG_conj_rel' (ζ₀ : Circle) (w : ℂ) :
    -(starRingEnd ℂ (ζ₀ : ℂ)) * (-(ζ₀ : ℂ) * w) = w := by
  linear_combination w * circle_conj_mul_self ζ₀

/-! ### Section 1: Cayley map and rotated mushroom definitions -/

/-- Cayley map `w ↦ i * (1 + w) / (1 - w)` sending `ball 0 1` to `ℍ`, omitting `-i`, and
mapping `Circle \ {1}` onto `ℝ`. -/
def oymaPhi0 (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

/-- Definitional formula for `oymaPhi0`. -/
theorem oymaPhi0_def (w : ℂ) : oymaPhi0 w = I * (1 + w) / (1 - w) := by rfl

/-- Holomorphicity, injectivity, omission of `-I`, and real-axis boundary mapping of `oymaPhi0`. -/
theorem oymaPhi0_properties :
    DifferentiableOn ℂ oymaPhi0 {(1 : ℂ)}ᶜ ∧
      InjOn oymaPhi0 {(1 : ℂ)}ᶜ ∧
      (∀ w ∈ ({(1 : ℂ)}ᶜ : Set ℂ), oymaPhi0 w ≠ -I) ∧
      (∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → oymaPhi0 w ∈ Set.range Complex.ofReal) := by
  have hdiff : DifferentiableOn ℂ oymaPhi0 {(1 : ℂ)}ᶜ := fun w hw ↦ by
    have hne : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hw))
    exact (((differentiableAt_id.const_add (1 : ℂ)).const_mul I).div
      (differentiableAt_id.const_sub (1 : ℂ)) hne).differentiableWithinAt
  have hinj : InjOn oymaPhi0 {(1 : ℂ)}ᶜ := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 : 1 - w₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hw₁))
    have h2 : 1 - w₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hw₂))
    dsimp [oymaPhi0] at heq; rw [div_eq_div_iff h1 h2] at heq
    have hmul : (2 * I) * (w₁ - w₂) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  have homit : ∀ w ∈ ({(1 : ℂ)}ᶜ : Set ℂ), oymaPhi0 w ≠ -I := fun w hw heq ↦ by
    have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hw))
    dsimp [oymaPhi0] at heq; rw [div_eq_iff h1] at heq
    have hI2 : 2 * I = 0 := by linear_combination heq
    exact mul_ne_zero two_ne_zero I_ne_zero hI2
  have hreal : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → oymaPhi0 w ∈ Set.range Complex.ofReal :=
    fun w hw1 hwne ↦ by
      have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hwne.symm
      have hconj_ne : starRingEnd ℂ (1 - w) ≠ 0 := fun h ↦
        h1w_ne ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have h : ‖w‖ ^ 2 = 1 := by rw [hw1, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
      have hnum : I * (1 + w) * starRingEnd ℂ (1 - w) = ((-2 * w.im : ℝ) : ℂ) := by
        refine Complex.ext ?_ ?_ <;> simp <;> nlinarith
      have hden : (1 - w) * starRingEnd ℂ (1 - w) = ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine ⟨-2 * w.im / ‖1 - w‖ ^ 2, ?_⟩
      rw [oymaPhi0, ← mul_div_mul_right _ (1 - w) hconj_ne, hnum, hden, Complex.ofReal_div]
  exact ⟨hdiff, hinj, homit, hreal⟩

/-- Unimodular source arc outside the removed cap of half-angle `2 * arctan a` around `ζ₀`. -/
def oymaRotArc (ζ₀ : Circle) (a : ℝ) : Set Circle :=
  {ξ : Circle | 2 * Real.sin (Real.arctan a) < ‖(ζ₀ : ℂ) - (ξ : ℂ)‖}

/-- Definitional formula for `oymaRotArc`. -/
theorem oymaRotArc_def (ζ₀ : Circle) (a : ℝ) :
    oymaRotArc ζ₀ a = {ξ : Circle | 2 * Real.sin (Real.arctan a) < ‖(ζ₀ : ℂ) - (ξ : ℂ)‖} := by
  rfl

/-- Unimodular target arc outside the mushroom gap of half-angle `oymaDelta θ a` around `ζ₀`. -/
def oymaRotNewArc (ζ₀ : Circle) (θ a : ℝ) : Set Circle :=
  {ξ : Circle | 2 * Real.sin (oymaDelta θ a / 2) < ‖(ζ₀ : ℂ) - (ξ : ℂ)‖}

/-- Definitional formula for `oymaRotNewArc`. -/
theorem oymaRotNewArc_def (ζ₀ : Circle) (θ a : ℝ) :
    oymaRotNewArc ζ₀ θ a =
      {ξ : Circle | 2 * Real.sin (oymaDelta θ a / 2) < ‖(ζ₀ : ℂ) - (ξ : ℂ)‖} := by rfl

/-- Rotated forward mushroom map anchored at `ζ₀ : Circle`. -/
def oymaRotG (ζ₀ : Circle) (θ a : ℝ) (w : ℂ) : ℂ :=
  -(ζ₀ : ℂ) * oymaBaseG θ a (-(starRingEnd ℂ (ζ₀ : ℂ)) * w)

/-- Definitional formula for `oymaRotG`. -/
theorem oymaRotG_def (ζ₀ : Circle) (θ a : ℝ) (w : ℂ) :
    oymaRotG ζ₀ θ a w = -(ζ₀ : ℂ) * oymaBaseG θ a (-(starRingEnd ℂ (ζ₀ : ℂ)) * w) := by rfl

/-- Rotated inverse mushroom map anchored at `ζ₀ : Circle`. -/
def oymaRotPsi (ζ₀ : Circle) (θ a : ℝ) (z : ℂ) : ℂ :=
  -(ζ₀ : ℂ) * oymaBasePsi θ a (-(starRingEnd ℂ (ζ₀ : ℂ)) * z)

/-- Definitional formula for `oymaRotPsi`. -/
theorem oymaRotPsi_def (ζ₀ : Circle) (θ a : ℝ) (z : ℂ) :
    oymaRotPsi ζ₀ θ a z = -(ζ₀ : ℂ) * oymaBasePsi θ a (-(starRingEnd ℂ (ζ₀ : ℂ)) * z) := by rfl

/-- Rotated interior curve inside `ball 0 1` anchored at `ζ₀ : Circle`. -/
def oymaRotCurve (ζ₀ : Circle) (θ a : ℝ) (r : ℝ) : ℂ :=
  -(ζ₀ : ℂ) * oymaBaseCurve θ a r

/-- Definitional formula for `oymaRotCurve`. -/
theorem oymaRotCurve_def (ζ₀ : Circle) (θ a : ℝ) (r : ℝ) :
    oymaRotCurve ζ₀ θ a r = -(ζ₀ : ℂ) * oymaBaseCurve θ a r := by rfl

private lemma oymaRot_norm_one_add_mul (ζ₀ : Circle) (w : ℂ) :
    ‖1 + (-(starRingEnd ℂ (ζ₀ : ℂ)) * w)‖ = ‖(ζ₀ : ℂ) - w‖ := by
  calc ‖1 + (-(starRingEnd ℂ (ζ₀ : ℂ)) * w)‖
      = ‖-(ζ₀ : ℂ)‖ * ‖1 + (-(starRingEnd ℂ (ζ₀ : ℂ)) * w)‖ := by rw [norm_neg_circle, one_mul]
    _ = ‖-(ζ₀ : ℂ) * (1 + (-(starRingEnd ℂ (ζ₀ : ℂ)) * w))‖ := (norm_mul _ _).symm
    _ = ‖w - (ζ₀ : ℂ)‖ := by congr 1; linear_combination w * circle_self_mul_conj ζ₀
    _ = ‖(ζ₀ : ℂ) - w‖ := norm_sub_rev _ _

private lemma oymaRot_arc_mem_iff (ζ₀ : Circle) (a : ℝ) (ξ : Circle) :
    ξ ∈ oymaRotArc ζ₀ a ↔ ((-1 : Circle) * ζ₀⁻¹ * ξ) ∈ oymaBaseArc a := by
  have hcoe : ((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ) =
      -(starRingEnd ℂ (ζ₀ : ℂ)) * (ξ : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp
  rw [oymaRotArc, mem_ofPred_eq, oymaBaseArc_def, mem_ofPred_eq, hcoe, oymaRot_norm_one_add_mul]

private lemma oymaRot_newArc_mem_iff (ζ₀ : Circle) (θ a : ℝ) (ξ : Circle) :
    ξ ∈ oymaRotNewArc ζ₀ θ a ↔ ((-1 : Circle) * ζ₀⁻¹ * ξ) ∈ oymaBaseNewArc θ a := by
  have hcoe : ((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ) =
      -(starRingEnd ℂ (ζ₀ : ℂ)) * (ξ : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp
  rw [oymaRotNewArc, mem_ofPred_eq, oymaBaseNewArc_def, mem_ofPred_eq, hcoe,
    oymaRot_norm_one_add_mul]

private lemma oymaRot_coe_image_arc (ζ₀ : Circle) (a : ℝ) :
    (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) =
      (fun w : ℂ ↦ -(ζ₀ : ℂ) * w) '' (((↑) : Circle → ℂ) '' oymaBaseArc a) := by
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨(ξ : Circle), hξ, rfl⟩
    refine ⟨((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ),
      ⟨(-1 : Circle) * ζ₀⁻¹ * ξ, (oymaRot_arc_mem_iff ζ₀ a ξ).mp hξ, rfl⟩, ?_⟩
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp
    linear_combination (ξ : ℂ) * circle_self_mul_conj ζ₀
  · rintro ⟨w, ⟨(η : Circle), hη, rfl⟩, rfl⟩
    refine ⟨(-1 : Circle) * ζ₀ * η, (oymaRot_arc_mem_iff ζ₀ a ((-1 : Circle) * ζ₀ * η)).mpr ?_,
      by rw [Circle.coe_mul, Circle.coe_mul]; simp⟩
    have hη_eq : (-1 : Circle) * ζ₀⁻¹ * ((-1 : Circle) * ζ₀ * η) = η := by
      apply Subtype.ext
      rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
      simp; linear_combination (η : ℂ) * circle_conj_mul_self ζ₀
    rwa [hη_eq]

private lemma oymaRot_coe_image_newArc (ζ₀ : Circle) (θ a : ℝ) :
    (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) =
      (fun z : ℂ ↦ -(ζ₀ : ℂ) * z) '' (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) := by
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨(ξ : Circle), hξ, rfl⟩
    refine ⟨((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ),
      ⟨(-1 : Circle) * ζ₀⁻¹ * ξ, (oymaRot_newArc_mem_iff ζ₀ θ a ξ).mp hξ, rfl⟩, ?_⟩
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp
    linear_combination (ξ : ℂ) * circle_self_mul_conj ζ₀
  · rintro ⟨w, ⟨(η : Circle), hη, rfl⟩, rfl⟩
    refine ⟨(-1 : Circle) * ζ₀ * η,
      (oymaRot_newArc_mem_iff ζ₀ θ a ((-1 : Circle) * ζ₀ * η)).mpr ?_,
      by rw [Circle.coe_mul, Circle.coe_mul]; simp⟩
    have hη_eq : (-1 : Circle) * ζ₀⁻¹ * ((-1 : Circle) * ζ₀ * η) = η := by
      apply Subtype.ext
      rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
      simp; linear_combination (η : ℂ) * circle_conj_mul_self ζ₀
    rwa [hη_eq]

/-! ### Section 2: Mapping, $C^1$ stability, and curve arc-length properties -/

/-- Holomorphic domain, disc self-mapping, derivative normalization, and boundary unimodularity for
`oymaRotG ζ₀ θ a`. -/
theorem oymaRotG_properties (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    IsOpen (oymaRotArc ζ₀ a) ∧
      (∃ W : Set ℂ, IsOpen W ∧
        ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) ⊆ W ∧
        DifferentiableOn ℂ (oymaRotG ζ₀ θ a) W) ∧
      MapsTo (oymaRotG ζ₀ θ a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      oymaRotG ζ₀ θ a 0 = 0 ∧
      0 < (deriv (oymaRotG ζ₀ θ a) 0).re ∧
      (deriv (oymaRotG ζ₀ θ a) 0).im = 0 ∧
      -Real.log (deriv (oymaRotG ζ₀ θ a) 0).re ≤ a ^ 2 ∧
      (∀ ξ ∈ oymaRotArc ζ₀ a, ‖oymaRotG ζ₀ θ a (ξ : ℂ)‖ = 1) := by
  obtain ⟨_, ⟨W₀, hW₀_open, hUW₀, hg₀_diff⟩, hmaps₀, hg₀_zero, hg₀_hd, hre₀, him₀, hmass₀,
    hunimod₀⟩ := oymaBaseG_properties hθ ha
  let u : ℂ := -(ζ₀ : ℂ)
  let ubar : ℂ := -(starRingEnd ℂ (ζ₀ : ℂ))
  have hU_open : IsOpen (oymaRotArc ζ₀ a) :=
    isOpen_lt continuous_const ((continuous_const.sub continuous_subtype_val).norm)
  let W : Set ℂ := (fun w : ℂ ↦ ubar * w) ⁻¹' W₀
  have hW_open : IsOpen W := hW₀_open.preimage (continuous_const.mul continuous_id)
  have hball_pre : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 ↔ ubar * w ∈ ball (0 : ℂ) 1 := fun w ↦ by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_neg_conj_circle, one_mul]
  have hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) ⊆ W := by
    rintro w (hw | hw)
    · exact hUW₀ (Or.inl ((hball_pre w).mp hw))
    · rw [oymaRot_coe_image_arc] at hw; obtain ⟨w₀, hw₀, rfl⟩ := hw
      change ubar * (u * w₀) ∈ W₀; rw [oymaRotG_conj_rel']; exact hUW₀ (Or.inr hw₀)
  have hg_diff : DifferentiableOn ℂ (oymaRotG ζ₀ θ a) W := fun w hw ↦
    ((hg₀_diff _ hw).comp w ((differentiableAt_id.const_mul ubar).differentiableWithinAt)
      fun _ h ↦ h).const_mul u
  have hmaps : MapsTo (oymaRotG ζ₀ θ a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, oymaRotG, norm_mul, norm_neg_circle, one_mul]
    exact mem_ball_zero_iff.mp (hmaps₀ ((hball_pre w).mp hw))
  have hg_zero : oymaRotG ζ₀ θ a 0 = 0 := by simp [oymaRotG, hg₀_zero]
  have hg_hd : HasDerivAt (oymaRotG ζ₀ θ a) (deriv (oymaBaseG θ a) 0) 0 := by
    have hmul0 : HasDerivAt (fun w : ℂ ↦ ubar * w) ubar 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul ubar
    have hg0_at : HasDerivAt (oymaBaseG θ a) (deriv (oymaBaseG θ a) 0) (ubar * 0) := by
      rw [mul_zero, hg₀_hd.deriv]; exact hg₀_hd
    have hcomp := (hg0_at.comp (0 : ℂ) hmul0).const_mul u
    refine hcomp.congr_deriv ?_
    change u * (deriv (oymaBaseG θ a) 0 * ubar) = deriv (oymaBaseG θ a) 0
    calc u * (deriv (oymaBaseG θ a) 0 * ubar)
        = (u * ubar) * deriv (oymaBaseG θ a) 0 := by ring
      _ = deriv (oymaBaseG θ a) 0 := by
          rw [show u * ubar = 1 from by linear_combination circle_self_mul_conj ζ₀, one_mul]
  have hd_eq : deriv (oymaRotG ζ₀ θ a) 0 = deriv (oymaBaseG θ a) 0 := hg_hd.deriv
  refine ⟨hU_open, ⟨W, hW_open, hUW, hg_diff⟩, hmaps, hg_zero, hd_eq ▸ hre₀, hd_eq ▸ him₀,
    hd_eq ▸ hmass₀, fun ξ hξ ↦ ?_⟩
  rw [oymaRotG, norm_mul, norm_neg_circle, one_mul]
  have hη : (-1 : Circle) * ζ₀⁻¹ * ξ ∈ oymaBaseArc a := (oymaRot_arc_mem_iff ζ₀ a ξ).mp hξ
  have hcoe : -(starRingEnd ℂ (ζ₀ : ℂ)) * (ξ : ℂ) =
      ((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp
  rw [hcoe]; exact hunimod₀ _ hη

/-- Domain, injectivity, localization, and inverse properties for `(oymaRotG, oymaRotPsi)`. -/
theorem oymaRotPsi_properties (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) ⊆ Ω ∧
      DifferentiableOn ℂ (oymaRotPsi ζ₀ θ a) Ω ∧ InjOn (oymaRotPsi ζ₀ θ a) Ω ∧
      oymaRotPsi ζ₀ θ a '' ball (0 : ℂ) 1 ⊆
        ball (0 : ℂ) 1 ∪ closedBall (ζ₀ : ℂ) (4 * a / Real.tan (θ / 2)) ∧
      LeftInvOn (oymaRotPsi ζ₀ θ a) (oymaRotG ζ₀ θ a)
        (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a)) ∧
      InjOn (oymaRotG ζ₀ θ a) (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a)) ∧
      oymaRotG ζ₀ θ a '' (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) =
        (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) ∧
      MapsTo (oymaRotPsi ζ₀ θ a) (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a)
        (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) ∧
      RightInvOn (oymaRotPsi ζ₀ θ a) (oymaRotG ζ₀ θ a)
        (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) := by
  obtain ⟨Ω₀, hΩ₀_open, hsub₀, hpsi₀_diff, hpsi₀_inj, hloc₀, hleft₀, _, _, _⟩ :=
    oymaBasePsi_properties hθ ha ha_le
  have himg₀ := oymaBaseG_image_baseArc hθ ha
  let u : ℂ := -(ζ₀ : ℂ)
  let ubar : ℂ := -(starRingEnd ℂ (ζ₀ : ℂ))
  let Ω : Set ℂ := (fun z : ℂ ↦ ubar * z) ⁻¹' Ω₀
  have hΩ_open : IsOpen Ω := hΩ₀_open.preimage (continuous_const.mul continuous_id)
  have hball_pre : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ ubar * z ∈ ball (0 : ℂ) 1 := fun z ↦ by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_neg_conj_circle, one_mul]
  have hsub : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) ⊆ Ω := by
    rintro z (hz | hz)
    · exact hsub₀ (Or.inl ((hball_pre z).mp hz))
    · rw [oymaRot_coe_image_newArc] at hz; obtain ⟨z₀, hz₀, rfl⟩ := hz
      change ubar * (u * z₀) ∈ Ω₀; rw [oymaRotG_conj_rel']; exact hsub₀ (Or.inr hz₀)
  have hpsi_diff : DifferentiableOn ℂ (oymaRotPsi ζ₀ θ a) Ω := fun z hz ↦
    ((hpsi₀_diff _ hz).comp z ((differentiableAt_id.const_mul ubar).differentiableWithinAt)
      fun _ h ↦ h).const_mul u
  have hpsi_inj : InjOn (oymaRotPsi ζ₀ θ a) Ω := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 := congrArg (fun x ↦ ubar * x) heq
    change ubar * (u * oymaBasePsi θ a (ubar * z₁)) =
      ubar * (u * oymaBasePsi θ a (ubar * z₂)) at h1
    rw [oymaRotG_conj_rel', oymaRotG_conj_rel'] at h1
    have hz_eq := hpsi₀_inj hz₁ hz₂ h1
    have h3 := congrArg (fun x ↦ u * x) hz_eq
    change u * (ubar * z₁) = u * (ubar * z₂) at h3
    rwa [oymaRotG_conj_rel, oymaRotG_conj_rel] at h3
  have hloc : oymaRotPsi ζ₀ θ a '' ball (0 : ℂ) 1 ⊆
      ball (0 : ℂ) 1 ∪ closedBall (ζ₀ : ℂ) (4 * a / Real.tan (θ / 2)) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hloc₀ ⟨ubar * z, (hball_pre z).mp hz, rfl⟩ with hb | hcb
    · left; rw [mem_ball_zero_iff, oymaRotPsi, norm_mul, norm_neg_circle, one_mul]
      exact mem_ball_zero_iff.mp hb
    · right; rw [Metric.mem_closedBall, Complex.dist_eq, oymaRotPsi]
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_neg_eq_add] at hcb
      calc ‖u * oymaBasePsi θ a (ubar * z) - (ζ₀ : ℂ)‖
          = ‖u‖ * ‖oymaBasePsi θ a (ubar * z) + 1‖ := by
              rw [← norm_mul]; congr 1; dsimp [u]; ring
        _ ≤ 4 * a / Real.tan (θ / 2) := by rw [norm_neg_circle, one_mul]; exact hcb
  have hleft : LeftInvOn (oymaRotPsi ζ₀ θ a) (oymaRotG ζ₀ θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a)) := fun w hw ↦ by
    have hw₀ : ubar * w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a) := by
      rcases hw with hb | ha_mem
      · exact Or.inl ((hball_pre w).mp hb)
      · rw [oymaRot_coe_image_arc] at ha_mem; obtain ⟨w₀, hw₀, rfl⟩ := ha_mem
        rw [oymaRotG_conj_rel']; exact Or.inr hw₀
    change u * oymaBasePsi θ a (ubar * (u * oymaBaseG θ a (ubar * w))) = w
    rw [oymaRotG_conj_rel', hleft₀ hw₀, oymaRotG_conj_rel]
  have himg : oymaRotG ζ₀ θ a '' (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) =
      (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) := by
    rw [oymaRot_coe_image_arc, oymaRot_coe_image_newArc, ← himg₀]
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
      refine ⟨oymaBaseG θ a w₀, ⟨w₀, hw₀, rfl⟩, ?_⟩
      dsimp only [oymaRotG]; rw [oymaRotG_conj_rel']
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
      refine ⟨u * w₀, ⟨w₀, hw₀, rfl⟩, ?_⟩
      dsimp only [oymaRotG]; rw [oymaRotG_conj_rel']
  have hmaps : MapsTo (oymaRotPsi ζ₀ θ a) (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a)
      (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) := by
    rw [← himg]; rintro _ ⟨w, hw, rfl⟩; rwa [hleft (Or.inr hw)]
  have hright : RightInvOn (oymaRotPsi ζ₀ θ a) (oymaRotG ζ₀ θ a)
      (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) := by
    rw [← himg]; rintro _ ⟨w, hw, rfl⟩; rw [hleft (Or.inr hw)]
  exact ⟨Ω, hΩ_open, hsub, hpsi_diff, hpsi_inj, hloc, hleft, hleft.injOn, himg, hmaps, hright⟩

/-- Interior curve mapping, boundary image, and exact `μH[1]` arc-length formula for
`oymaRotCurve ζ₀ θ a`. -/
theorem oymaRotCurve_properties (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) :
    let φ := oymaBeta θ * (θ / 2)
    let δ := oymaDelta θ a
    0 < φ + δ ∧ φ + δ < π / 2 ∧
      DifferentiableOn ℝ (oymaRotCurve ζ₀ θ a) (Ioi 0) ∧
      ContinuousOn (deriv (oymaRotCurve ζ₀ θ a)) (Ioi 0) ∧
      InjOn (oymaRotCurve ζ₀ θ a) (Ioi 0) ∧
      (∀ r > 0, oymaRotCurve ζ₀ θ a r ∈ ball (0 : ℂ) 1 ∧
        ‖oymaRotCurve ζ₀ θ a r - (ζ₀ : ℂ)‖ < 2 * δ) ∧
      (∀ r > 0, ‖oymaRotPsi ζ₀ θ a (oymaRotCurve ζ₀ θ a r)‖ = 1 ∧
        ‖(ζ₀ : ℂ) - oymaRotPsi ζ₀ θ a (oymaRotCurve ζ₀ θ a r)‖ < 2 * Real.sin (Real.arctan a)) ∧
      (∀ ⦃s₁ s₂ : ℝ⦄, 0 < s₁ → s₁ < s₂ →
        μH[1] (oymaRotCurve ζ₀ θ a '' Icc s₁ s₂) =
          ENNReal.ofReal ((2 * Real.sin δ / Real.cos (φ + δ)) *
            (Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) -
              Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ))))) := by
  intro φ δ
  obtain ⟨h1, h2, hdiff, hcont, hinj, hloc, hbdry, hlen⟩ :=
    oymaBaseCurve_properties hθ ha ha_le
  let u : ℂ := -(ζ₀ : ℂ)
  have hu_ne : u ≠ 0 := by rw [← norm_ne_zero_iff, norm_neg_circle]; exact one_ne_zero
  have hcdiff : DifferentiableOn ℝ (oymaRotCurve ζ₀ θ a) (Ioi 0) :=
    fun r hr ↦ (hdiff r hr).const_mul u
  have hderiv : EqOn (deriv (oymaRotCurve ζ₀ θ a)) (fun r ↦ u * deriv (oymaBaseCurve θ a) r)
      (Ioi 0) := fun r hr ↦ by
    have hd := (hdiff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    exact (hd.const_mul u).deriv
  have hccont : ContinuousOn (deriv (oymaRotCurve ζ₀ θ a)) (Ioi 0) :=
    (continuousOn_const.mul hcont).congr hderiv
  have hcinj : InjOn (oymaRotCurve ζ₀ θ a) (Ioi 0) := fun r₁ hr₁ r₂ hr₂ heq ↦
    hinj hr₁ hr₂ (mul_left_cancel₀ hu_ne heq)
  refine ⟨h1, h2, hcdiff, hccont, hcinj, fun r hr ↦ ?_, fun r hr ↦ ?_, fun s₁ s₂ hs₁ hs₁₂ ↦ ?_⟩
  · obtain ⟨hb, hdist⟩ := hloc r hr
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, oymaRotCurve, norm_mul, norm_neg_circle, one_mul]
      exact mem_ball_zero_iff.mp hb
    · rw [oymaRotCurve, show -(ζ₀ : ℂ) * oymaBaseCurve θ a r - (ζ₀ : ℂ) =
        -(ζ₀ : ℂ) * (oymaBaseCurve θ a r + 1) by ring, norm_mul, norm_neg_circle, one_mul]
      exact hdist
  · obtain ⟨hn, hdist⟩ := hbdry r hr
    have hpsi : oymaRotPsi ζ₀ θ a (oymaRotCurve ζ₀ θ a r) =
        -(ζ₀ : ℂ) * oymaBasePsi θ a (oymaBaseCurve θ a r) := by
      dsimp [oymaRotPsi, oymaRotCurve]; rw [oymaRotG_conj_rel']
    rw [hpsi]
    refine ⟨by rw [norm_mul, norm_neg_circle, one_mul, hn], ?_⟩
    rw [show (ζ₀ : ℂ) - -(ζ₀ : ℂ) * oymaBasePsi θ a (oymaBaseCurve θ a r) =
      -(ζ₀ : ℂ) * (-1 - oymaBasePsi θ a (oymaBaseCurve θ a r)) by ring,
      norm_mul, norm_neg_circle, one_mul, show -1 - oymaBasePsi θ a (oymaBaseCurve θ a r) =
      -(1 + oymaBasePsi θ a (oymaBaseCurve θ a r)) by ring, norm_neg]
    exact hdist
  · have hsub : Ioo s₁ s₂ ⊆ Ioi 0 := fun t ht ↦ hs₁.trans ht.1
    rw [MeasureTheory.hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo
      (hcdiff.mono hsub) (hccont.mono hsub) (hcinj.mono hsub)]
    have hcongr : ∫⁻ t in Icc s₁ s₂, ‖deriv (oymaRotCurve ζ₀ θ a) t‖ₑ =
        ∫⁻ t in Icc s₁ s₂, ‖deriv (oymaBaseCurve θ a) t‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [hderiv (hs₁.trans_le ht.1), eNorm_mul, ← ofReal_norm, norm_neg_circle,
        ENNReal.ofReal_one, one_mul]
    rw [hcongr, ← MeasureTheory.hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo
      (hdiff.mono hsub) (hcont.mono hsub) (hinj.mono hsub)]
    exact hlen hs₁ hs₁₂

/-- Quantitative $C^1$ stability for `oymaRotG ζ₀ θ a` on `closedBall 0 1` away from `ζ₀`. -/
theorem oymaRotG_c1_stability (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) (ha_half : a ≤ 1 / 2) {d : ℝ} (hd : 0 < d)
    (had : 4 * a ≤ d) {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hdw : d ≤ ‖(ζ₀ : ℂ) - w‖) :
    ‖oymaRotG ζ₀ θ a w - w‖ ≤ 8 * a ^ 2 / d ∧
      ‖deriv (oymaRotG ζ₀ θ a) w - 1‖ ≤ 8 * a ^ 2 / d + 16 * a ^ 2 / d ^ 2 := by
  let u : ℂ := -(ζ₀ : ℂ); let ubar : ℂ := -(starRingEnd ℂ (ζ₀ : ℂ))
  have hw1' : ‖ubar * w‖ ≤ 1 := by
    rw [norm_mul, norm_neg_conj_circle, one_mul]; exact hw1
  have hdw' : d ≤ ‖1 + ubar * w‖ := by
    dsimp [ubar]; rw [oymaRot_norm_one_add_mul]; exact hdw
  obtain ⟨hval, hder⟩ := oymaBaseG_c1_stability hθ ha ha_le ha_half hd had hw1' hdw'
  have hsub : oymaRotG ζ₀ θ a w - w = u * (oymaBaseG θ a (ubar * w) - (ubar * w)) := by
    dsimp [oymaRotG, u, ubar]; rw [mul_sub, oymaRotG_conj_rel]
  have hd_eq : deriv (oymaRotG ζ₀ θ a) w = deriv (oymaBaseG θ a) (ubar * w) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ ubar * z) ubar w := by
      simpa using (hasDerivAt_id w).const_mul ubar
    obtain ⟨_, ⟨W₀, hW₀, hUW₀, hg₀⟩, _⟩ := oymaBaseG_properties hθ ha
    have hw₀ : ubar * w ∈ W₀ := by
      rcases lt_or_eq_of_le hw1' with hlt | heq
      · exact hUW₀ (Or.inl (mem_ball_zero_iff.mpr hlt))
      · let ξ₀ : Circle := ⟨ubar * w, mem_sphere_zero_iff_norm.mpr heq⟩
        refine hUW₀ (Or.inr ⟨ξ₀, ?_, rfl⟩)
        rw [oymaBaseArc_def]; change 2 * Real.sin (Real.arctan a) < ‖1 + ubar * w‖
        have hsin : Real.sin (Real.arctan a) ≤ a :=
          (Real.sin_le (Real.arctan_nonneg.mpr ha.le)).trans (Real.arctan_le_self ha.le)
        linarith
    have hcomp := (((hg₀.differentiableAt (hW₀.mem_nhds hw₀)).hasDerivAt).comp w hmul).const_mul u
    refine hcomp.deriv.trans ?_
    change u * (deriv (oymaBaseG θ a) (ubar * w) * ubar) = _
    rw [show u * (deriv (oymaBaseG θ a) (ubar * w) * ubar) =
      (u * ubar) * deriv (oymaBaseG θ a) (ubar * w) by ring,
      show u * ubar = 1 from by linear_combination circle_self_mul_conj ζ₀, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hsub, norm_mul, norm_neg_circle, one_mul]; exact hval
  · rw [hd_eq]; exact hder

/-- Schwarz contraction `‖oymaRotG ζ₀ θ a w‖ ≤ ‖w‖` on `ball 0 1`. -/
theorem oymaRotG_norm_le_in_ball (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖oymaRotG ζ₀ θ a w‖ ≤ ‖w‖ := by
  have hw' : -(starRingEnd ℂ (ζ₀ : ℂ)) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg_conj_circle, one_mul]
    exact mem_ball_zero_iff.mp hw
  have h := oymaBaseG_norm_le_in_ball hθ ha ha_le hw'
  rw [oymaRotG, norm_mul, norm_neg_circle, one_mul]
  rw [norm_mul, norm_neg_conj_circle, one_mul] at h
  exact h

/-- Explicit off-cap domain and quantitative $C^1$ stability for `oymaRotPsi ζ₀ θ a`. -/
theorem oymaRotPsi_explicit_domain_and_c1 (ζ₀ : Circle) {θ a : ℝ}
    (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a) (ha_two : a ≤ (θ / 1024) * 2) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) ⊆ Ω ∧
      DifferentiableOn ℂ (oymaRotPsi ζ₀ θ a) Ω ∧ InjOn (oymaRotPsi ζ₀ θ a) Ω ∧
      ∀ {d : ℝ} {ξ : Circle}, 0 < d → d ≤ 2 → a ≤ (θ / 1024) * d → d ≤ ‖(ζ₀ : ℂ) - (ξ : ℂ)‖ →
        closedBall (ξ : ℂ) ((θ / 1024) * d) ⊆ Ω ∧
        ∀ w ∈ closedBall (ξ : ℂ) ((θ / 1024) * d),
          ‖oymaRotPsi ζ₀ θ a w - w‖ ≤ 64 * a ^ 2 / d ∧
            ‖deriv (oymaRotPsi ζ₀ θ a) w - 1‖ ≤ 64 * a ^ 2 / ((θ / 1024) * d ^ 2) := by
  obtain ⟨Ω₀, hΩ₀_open, hsub₀, hpsi₀_diff, hpsi₀_inj, hball⟩ :=
    oymaBasePsi_explicit_domain_and_c1 hθ ha ha_two
  let u : ℂ := -(ζ₀ : ℂ); let ubar : ℂ := -(starRingEnd ℂ (ζ₀ : ℂ))
  let Ω : Set ℂ := (fun z : ℂ ↦ ubar * z) ⁻¹' Ω₀
  have hΩ_open : IsOpen Ω := hΩ₀_open.preimage (continuous_const.mul continuous_id)
  have hsub : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotNewArc ζ₀ θ a) ⊆ Ω := by
    rintro z (hz | hz)
    · exact hsub₀ (Or.inl (by
        rw [mem_ball_zero_iff, norm_mul, norm_neg_conj_circle, one_mul]
        exact mem_ball_zero_iff.mp hz))
    · rw [oymaRot_coe_image_newArc] at hz; obtain ⟨z₀, hz₀, rfl⟩ := hz
      change ubar * (u * z₀) ∈ Ω₀; rw [oymaRotG_conj_rel']; exact hsub₀ (Or.inr hz₀)
  have hpsi_diff : DifferentiableOn ℂ (oymaRotPsi ζ₀ θ a) Ω := fun z hz ↦
    ((hpsi₀_diff _ hz).comp z ((differentiableAt_id.const_mul ubar).differentiableWithinAt)
      fun _ h ↦ h).const_mul u
  have hpsi_inj : InjOn (oymaRotPsi ζ₀ θ a) Ω := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 := congrArg (fun x ↦ ubar * x) heq
    change ubar * (u * oymaBasePsi θ a (ubar * z₁)) =
      ubar * (u * oymaBasePsi θ a (ubar * z₂)) at h1
    rw [oymaRotG_conj_rel', oymaRotG_conj_rel'] at h1
    have hz_eq := hpsi₀_inj hz₁ hz₂ h1
    have h3 := congrArg (fun x ↦ u * x) hz_eq
    change u * (ubar * z₁) = u * (ubar * z₂) at h3
    rwa [oymaRotG_conj_rel, oymaRotG_conj_rel] at h3
  refine ⟨Ω, hΩ_open, hsub, hpsi_diff, hpsi_inj, fun {d} {ξ} hd0 hd2 ha_le hdξ ↦ ?_⟩
  let ξ' : Circle := (-1 : Circle) * ζ₀⁻¹ * ξ
  have hξ'_coe : (ξ' : ℂ) = ubar * (ξ : ℂ) := by
    change ((((-1 : Circle) * ζ₀⁻¹ * ξ) : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]; simp [ubar]
  have hdξ' : d ≤ ‖1 + (ξ' : ℂ)‖ := by
    rw [hξ'_coe]; dsimp [ubar]; rw [oymaRot_norm_one_add_mul]; exact hdξ
  obtain ⟨hcb', hc1'⟩ := hball hd0 hd2 ha_le hdξ'
  have hcb : closedBall (ξ : ℂ) ((θ / 1024) * d) ⊆ Ω := fun w hw ↦ hcb' (by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw ⊢
    rw [hξ'_coe, show ubar * w - ubar * (ξ : ℂ) = ubar * (w - (ξ : ℂ)) by ring, norm_mul,
      norm_neg_conj_circle, one_mul]; exact hw)
  refine ⟨hcb, fun w hw ↦ ?_⟩
  have hw' : ubar * w ∈ closedBall (ξ' : ℂ) ((θ / 1024) * d) := by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw ⊢
    rw [hξ'_coe, show ubar * w - ubar * (ξ : ℂ) = ubar * (w - (ξ : ℂ)) by ring, norm_mul,
      norm_neg_conj_circle, one_mul]; exact hw
  obtain ⟨hval, hder⟩ := hc1' (ubar * w) hw'
  refine ⟨?_, ?_⟩
  · have hsubw : oymaRotPsi ζ₀ θ a w - w = u * (oymaBasePsi θ a (ubar * w) - (ubar * w)) := by
      dsimp [oymaRotPsi, u, ubar]; rw [mul_sub, oymaRotG_conj_rel]
    rw [hsubw, norm_mul, norm_neg_circle, one_mul]; exact hval
  · have hmul : HasDerivAt (fun z : ℂ ↦ ubar * z) ubar w := by
      simpa using (hasDerivAt_id w).const_mul ubar
    have hcomp := (((hpsi₀_diff.differentiableAt (hΩ₀_open.mem_nhds (hcb hw))).hasDerivAt).comp
      w hmul).const_mul u
    have hd_eq : deriv (oymaRotPsi ζ₀ θ a) w = deriv (oymaBasePsi θ a) (ubar * w) := by
      refine hcomp.deriv.trans ?_
      change u * (deriv (oymaBasePsi θ a) (ubar * w) * ubar) = _
      rw [show u * (deriv (oymaBasePsi θ a) (ubar * w) * ubar) =
        (u * ubar) * deriv (oymaBasePsi θ a) (ubar * w) by ring,
        show u * ubar = 1 from by linear_combination circle_self_mul_conj ζ₀, one_mul]
    rw [hd_eq]; exact hder

/-- Trimmed compact segment of `oymaRotCurve ζ₀ θ a` capturing fraction `1 - ε_trim` of the full
curve arc length. -/
theorem oymaRotCurve_trim_length (ζ₀ : Circle) {θ a ε_trim : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) (hε : ε_trim ∈ Ioo 0 1) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧
      ENNReal.ofReal ((1 - ε_trim) *
        ((2 * Real.sin (oymaDelta θ a) / Real.cos (oymaBeta θ * (θ / 2) + oymaDelta θ a)) *
          (π / 2 - (oymaBeta θ * (θ / 2) + oymaDelta θ a)))) ≤
        μH[1] (oymaRotCurve ζ₀ θ a '' Icc s₁ s₂) := by
  obtain ⟨hφδ_pos, hφδ_lt, _, _, _, _, _, hlen⟩ := oymaRotCurve_properties ζ₀ hθ ha ha_le
  set φ := oymaBeta θ * (θ / 2); set δ := oymaDelta θ a
  have hcos_pos : 0 < Real.cos (φ + δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφδ_lt⟩
  have hgap_pos : 0 < π / 2 - (φ + δ) := sub_pos.mpr hφδ_lt
  let η : ℝ := ε_trim * (π / 2 - (φ + δ)) / 2
  have hη_pos : 0 < η := div_pos (mul_pos hε.1 hgap_pos) two_pos
  let s₁ : ℝ := Real.cos (φ + δ) * η
  let s₂ : ℝ := Real.cos (φ + δ) / η + 1
  have hs₁_pos : 0 < s₁ := mul_pos hcos_pos hη_pos
  have h1 : Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ)) ≤ (φ + δ) + η := by
    have hle_diff : Real.tan (φ + δ) ≤ (s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_le_div_of_nonneg_right (by linarith [hs₁_pos]) hcos_pos.le
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
      (s := Icc (Real.tan (φ + δ)) ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ)))
      (C := 1) (fun t _ ↦ Real.differentiableAt_arctan t)
      (fun t _ ↦ by
        rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith) (by positivity))
      (convex_Icc _ _) (left_mem_Icc.mpr hle_diff) (right_mem_Icc.mpr hle_diff)
    have htan_sub : (s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ) - Real.tan (φ + δ) = η := by
      rw [Real.tan_eq_sin_div_cos]; dsimp [s₁]; field_simp [hcos_pos.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono hle_diff)),
      abs_of_nonneg (sub_nonneg.mpr hle_diff),
      Real.arctan_tan (by linarith [Real.pi_pos]) hφδ_lt, htan_sub] at hmv
    linarith
  have h2 : π / 2 - η < Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) := by
    set X : ℝ := (s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)
    have hsin_nn : 0 ≤ Real.sin (φ + δ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφδ_pos.le (by linarith [Real.pi_pos])
    have hX_gt : η⁻¹ < X := by
      dsimp [X, s₂]
      rw [lt_div_iff₀ hcos_pos, inv_mul_eq_div, div_lt_iff₀ hη_pos]
      have hdiv : Real.cos (φ + δ) / η * η = Real.cos (φ + δ) := div_mul_cancel₀ _ hη_pos.ne'
      have hmul : (Real.cos (φ + δ) / η + 1 + Real.sin (φ + δ)) * η =
          Real.cos (φ + δ) + (1 + Real.sin (φ + δ)) * η := by
        calc (Real.cos (φ + δ) / η + 1 + Real.sin (φ + δ)) * η
            = Real.cos (φ + δ) / η * η + (1 + Real.sin (φ + δ)) * η := by ring
          _ = Real.cos (φ + δ) + (1 + Real.sin (φ + δ)) * η := by rw [hdiv]
      nlinarith [mul_pos hcos_pos hη_pos]
    have hX_pos : 0 < X := (inv_pos.mpr hη_pos).trans hX_gt
    have hinv := Real.arctan_inv_of_pos hX_pos
    have hXinv := Real.arctan_lt_self (inv_pos.mpr hX_pos)
    have hlt_inv : X⁻¹ < η := inv_lt_of_inv_lt₀ hη_pos hX_gt
    linarith
  have hs₁₂ : s₁ < s₂ := by
    have h2η : 2 * η = ε_trim * (π / 2 - (φ + δ)) := by dsimp [η]; ring
    have hmid : (φ + δ) + η < π / 2 - η := by nlinarith [hε.2, hgap_pos]
    have harc_lt : Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ)) <
        Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) := by linarith
    by_contra hle; have hnot : s₂ ≤ s₁ := not_lt.mp hle
    have hle_arc := Real.arctan_mono
      (div_le_div_of_nonneg_right (add_le_add_right hnot (Real.sin (φ + δ))) hcos_pos.le)
    rw [add_comm (Real.sin (φ + δ)) s₂, add_comm (Real.sin (φ + δ)) s₁] at hle_arc
    linarith
  refine ⟨s₁, s₂, hs₁_pos, hs₁₂, ?_⟩
  rw [hlen hs₁_pos hs₁₂]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiff_ge : (1 - ε_trim) * (π / 2 - (φ + δ)) ≤
      Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) -
        Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ)) := by
    have hη_eq : 2 * η = ε_trim * (π / 2 - (φ + δ)) := by dsimp [η]; ring
    linarith
  have hφ_pos : 0 < φ := by
    dsimp [φ]; rw [oymaBeta_def]
    exact mul_pos (div_pos Real.pi_pos (by linarith [hθ.2, Real.pi_pos])) (half_pos hθ.1)
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [oymaDelta_def, oymaBeta_def]
    exact mul_pos (mul_pos two_pos (div_pos Real.pi_pos (by linarith [hθ.2, Real.pi_pos])))
      (Real.arctan_pos.mpr ha)
  have hcoeff_nn : 0 ≤ 2 * Real.sin δ / Real.cos (φ + δ) :=
    div_nonneg (mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le (by linarith [hφδ_lt, Real.pi_pos])))
      hcos_pos.le
  calc (1 - ε_trim) * ((2 * Real.sin δ / Real.cos (φ + δ)) * (π / 2 - (φ + δ)))
      = (2 * Real.sin δ / Real.cos (φ + δ)) * ((1 - ε_trim) * (π / 2 - (φ + δ))) := by ring
    _ ≤ (2 * Real.sin δ / Real.cos (φ + δ)) *
          (Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) -
            Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ))) :=
        mul_le_mul_of_nonneg_left hdiff_ge hcoeff_nn

/-! ### Section 3: Rotated cut-arc bounds and boundary expansion (`‖deriv‖ ≥ 1`) -/

private lemma oymaRotG_apply_exp {t₀ θ a u : ℝ} :
    oymaRotG (Circle.exp t₀) θ a (Circle.exp (t₀ + u) : ℂ) =
      -(Circle.exp t₀ : ℂ) * oymaBaseG θ a (Circle.exp (π + u) : ℂ) := by
  rw [oymaRotG]; congr 2
  have h1 : starRingEnd ℂ (Circle.exp t₀ : ℂ) = Complex.exp (-((t₀ : ℂ) * I)) := by
    rw [Circle.coe_exp, ← Complex.exp_conj]; congr 1; simp
  rw [h1, Circle.coe_exp, Circle.coe_exp]
  calc -(Complex.exp (-((t₀ : ℂ) * I))) * Complex.exp (((t₀ + u : ℝ) : ℂ) * I)
      = (Complex.exp ((π : ℂ) * I) * Complex.exp (-((t₀ : ℂ) * I))) *
          Complex.exp (((t₀ + u : ℝ) : ℂ) * I) := by
          rw [Complex.exp_pi_mul_I, neg_one_mul]
    _ = Complex.exp ((π : ℂ) * I + -((t₀ : ℂ) * I) + ((t₀ + u : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
    _ = Complex.exp (((π + u : ℝ) : ℂ) * I) := by congr 1; push_cast; ring

private lemma neg_circleExp_mul_circleExp_pi_add (t₀ s : ℝ) :
    -(Circle.exp t₀ : ℂ) * (Circle.exp (π + s) : ℂ) = (Circle.exp (t₀ + s) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp, Circle.coe_exp]
  calc -(Complex.exp ((t₀ : ℂ) * I)) * Complex.exp (((π + s : ℝ) : ℂ) * I)
      = Complex.exp ((π : ℂ) * I) * Complex.exp ((t₀ : ℂ) * I) *
          Complex.exp (((π + s : ℝ) : ℂ) * I) := by
          rw [Complex.exp_pi_mul_I, neg_one_mul]
    _ = Complex.exp ((2 * π : ℂ) * I + ((t₀ + s : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    _ = Complex.exp (((t₀ + s : ℝ) : ℂ) * I) := by
          rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- Cut-arc boundary mapping for `oymaRotG (Circle.exp t₀) θ a`: the circle points
`exp (t₀ ± cut)` map into `oymaRotNewArc (Circle.exp t₀) θ a` at angles `t₀ - α` and `t₀ + β`
with `δ < α, β ≤ (1 + ε_c) * δ`. -/
theorem oymaRotG_cut_bounds (t₀ : ℝ) {θ a c_cut ε_c : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (hc_cut : c_cut ∈ Ioo 0 (1 / 16)) (hca : (1 + c_cut) * a ≤ 1 / 2)
    (hε_c : ε_c ∈ Ioo 0 (1 / 4)) (hcc_eps : 4 * Real.sqrt (c_cut / 2) ≤ ε_c / 4)
    (hδ_eps : oymaDelta θ a ≤ ε_c / 8) :
    let cut := 2 * Real.arctan ((1 + c_cut) * a); let δ := oymaDelta θ a
    2 * Real.arctan a < cut ∧ cut ≤ 2 * (1 + c_cut) * a ∧
      ∃ α β : ℝ, δ < α ∧ α ≤ (1 + ε_c) * δ ∧ δ < β ∧ β ≤ (1 + ε_c) * δ ∧
        oymaRotG (Circle.exp t₀) θ a (Circle.exp (t₀ - cut) : ℂ) =
          (Circle.exp (t₀ - α) : ℂ) ∧
        oymaRotG (Circle.exp t₀) θ a (Circle.exp (t₀ + cut) : ℂ) =
          (Circle.exp (t₀ + β) : ℂ) := by
  intro cut δ
  obtain ⟨hcut_gt, hcut_le, α, β, hδα, hαub, hδβ, hβub, hα_eq, hβ_eq⟩ :=
    oymaBaseG_cut_bounds hθ ha hc_cut hca hε_c hcc_eps hδ_eps
  refine ⟨hcut_gt, hcut_le, α, β, hδα, hαub, hδβ, hβub, ?_, ?_⟩
  · rw [sub_eq_add_neg t₀ cut, oymaRotG_apply_exp, ← sub_eq_add_neg π cut, hα_eq,
      sub_eq_add_neg π α, neg_circleExp_mul_circleExp_pi_add, ← sub_eq_add_neg t₀ α]
  · rw [oymaRotG_apply_exp, hβ_eq, neg_circleExp_mul_circleExp_pi_add]

/-- Uniform near-cut boundary displacement bound for `oymaRotG (Circle.exp t₀) θ a`:
for `2 * arctan a < |u| ≤ π / 2`,
`‖oymaRotG (Circle.exp t₀) θ a (Circle.exp (t₀ + u)) - Circle.exp t₀‖ ≤ 5 * |u|`. -/
theorem oymaRotG_near_cut_dist_le (t₀ : ℝ) {θ a u : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (hcut : 2 * Real.arctan a < |u|) (hu : |u| ≤ π / 2) :
    ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp (t₀ + u) : ℂ) - (Circle.exp t₀ : ℂ)‖ ≤
      5 * |u| := by
  rw [oymaRotG_apply_exp,
    show -(Circle.exp t₀ : ℂ) * oymaBaseG θ a (Circle.exp (π + u) : ℂ) - (Circle.exp t₀ : ℂ) =
      -(Circle.exp t₀ : ℂ) * (1 + oymaBaseG θ a (Circle.exp (π + u) : ℂ)) by ring,
    norm_mul, norm_neg_circle, one_mul]
  exact oymaBaseG_near_cut_dist_le hθ ha hcut hu

private lemma circleExp_dist_gt_of_abs_sub {t₀ t δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π)
    (h1 : δ < |t - t₀|) (h2 : |t - t₀| < 2 * π - δ) :
    2 * Real.sin (δ / 2) < ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ := by
  have hs := TauCeti.dist_circleExp_eq_two_mul_abs_sin t₀ t
  have hsd : dist (Circle.exp t₀) (Circle.exp t) =
      ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ :=
    (Subtype.dist_eq (Circle.exp t₀) (Circle.exp t)).trans (Complex.dist_eq _ _)
  rw [hsd] at hs; rw [hs]
  have hsin_abs : |Real.sin ((t₀ - t) / 2)| = Real.sin (|t - t₀| / 2) := by
    have hnn : 0 ≤ Real.sin (|t - t₀| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rcases le_or_gt 0 (t₀ - t) with h | h
    · have habs : |t - t₀| = t₀ - t := by rw [abs_sub_comm]; exact abs_of_nonneg h
      rw [habs] at hnn ⊢; exact abs_of_nonneg hnn
    · have habs : |t - t₀| = -(t₀ - t) := by rw [abs_sub_comm]; exact abs_of_neg h
      have hsin_eq : Real.sin ((t₀ - t) / 2) = -Real.sin (|t - t₀| / 2) := by
        rw [habs, neg_div, Real.sin_neg, neg_neg]
      rw [hsin_eq, abs_neg, abs_of_nonneg hnn]
  rw [hsin_abs]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  rcases le_or_gt (|t - t₀| / 2) (π / 2) with hx | hx
  · exact Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · conv_rhs => rw [← Real.sin_pi_sub]
    exact Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Angular separation criterion for membership in `oymaRotArc (Circle.exp t₀) a`. -/
theorem oymaRot_mem_rotArc_of_abs_sub {t₀ t a : ℝ} (ha : 0 < a)
    (h1 : 2 * Real.arctan a < |t - t₀|) (h2 : |t - t₀| < 2 * π - 2 * Real.arctan a) :
    Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a := by
  rw [oymaRotArc_def, mem_ofPred_eq,
    show Real.arctan a = (2 * Real.arctan a) / 2 by ring]
  exact circleExp_dist_gt_of_abs_sub (mul_pos two_pos (Real.arctan_pos.mpr ha))
    (by linarith [Real.arctan_lt_pi_div_two a]) h1 h2

/-- Angular separation criterion for membership in `oymaRotNewArc (Circle.exp t₀) θ a`. -/
theorem oymaRot_mem_rotNewArc_of_abs_sub {t₀ t θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (hδπ : oymaDelta θ a < π)
    (h1 : oymaDelta θ a < |t - t₀|) (h2 : |t - t₀| < 2 * π - oymaDelta θ a) :
    Circle.exp t ∈ oymaRotNewArc (Circle.exp t₀) θ a := by
  rw [oymaRotNewArc_def, mem_ofPred_eq]
  have hδpos : 0 < oymaDelta θ a := by
    rw [oymaDelta_def, oymaBeta_def]
    exact mul_pos (mul_pos two_pos (div_pos Real.pi_pos (by linarith [hθ.2, Real.pi_pos])))
      (Real.arctan_pos.mpr ha)
  exact circleExp_dist_gt_of_abs_sub hδpos hδπ h1 h2

/-- Boundary expansion: `1 ≤ ‖deriv (oymaRotG ζ₀ θ a) ξ‖` for every `ξ ∈ oymaRotArc ζ₀ a`. -/
theorem oymaRotG_norm_deriv_ge_one (ζ₀ : Circle) {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) {ξ : Circle}
    (hξ : ξ ∈ oymaRotArc ζ₀ a) :
    1 ≤ ‖deriv (oymaRotG ζ₀ θ a) (ξ : ℂ)‖ := by
  obtain ⟨_, ⟨W, hW_open, hUW, hg_diff⟩, _, _, _, _, _, hunimod⟩ :=
    oymaRotG_properties ζ₀ hθ ha
  have hξ_W : (ξ : ℂ) ∈ W := hUW (Or.inr ⟨ξ, hξ, rfl⟩)
  have hg_has : HasDerivAt (oymaRotG ζ₀ θ a) (deriv (oymaRotG ζ₀ θ a) (ξ : ℂ)) (ξ : ℂ) :=
    (hg_diff.differentiableAt (hW_open.mem_nhds hξ_W)).hasDerivAt
  have htend_norm : Tendsto (fun z : ℂ ↦ ‖slope (oymaRotG ζ₀ θ a) (ξ : ℂ) z‖)
      (𝓝[≠] (ξ : ℂ)) (𝓝 ‖deriv (oymaRotG ζ₀ θ a) (ξ : ℂ)‖) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_has).norm
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * (ξ : ℂ)
  have hγ_tend : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝[≠] (ξ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous γ := Complex.continuous_ofReal.mul continuous_const
      simpa [γ] using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (t : ℂ) * (ξ : ℂ) ≠ (ξ : ℂ)
      intro heq
      have hmul : ((t : ℂ) - 1) * (ξ : ℂ) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hmul with hsub | h0
      · exact absurd (Complex.ofReal_inj.mp (sub_eq_zero.mp hsub)) (ne_of_lt ht)
      · exact Circle.coe_ne_zero ξ h0
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have h_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      1 ≤ ‖slope (oymaRotG ζ₀ θ a) (ξ : ℂ) (γ t)‖ := by
    filter_upwards [hIoo_mem] with t ht
    have ht_ball : γ t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      change ‖(t : ℂ) * (ξ : ℂ)‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Circle.norm_coe, mul_one]
      exact ht.2
    have hnorm_le : ‖oymaRotG ζ₀ θ a (γ t)‖ ≤ t := by
      have h := oymaRotG_norm_le_in_ball ζ₀ hθ ha ha_le ht_ball
      change _ ≤ ‖(t : ℂ) * (ξ : ℂ)‖ at h
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Circle.norm_coe,
        mul_one] at h
    have hdiff_ge : 1 - t ≤ ‖oymaRotG ζ₀ θ a (γ t) - oymaRotG ζ₀ θ a (ξ : ℂ)‖ := by
      have h1 : 1 - t ≤ ‖oymaRotG ζ₀ θ a (ξ : ℂ)‖ - ‖oymaRotG ζ₀ θ a (γ t)‖ := by
        linarith [hunimod ξ hξ]
      have h2 := norm_sub_norm_le (oymaRotG ζ₀ θ a (ξ : ℂ)) (oymaRotG ζ₀ θ a (γ t))
      rw [norm_sub_rev] at h2
      linarith
    have hden_eq : ‖γ t - (ξ : ℂ)‖ = 1 - t := by
      change ‖(t : ℂ) * (ξ : ℂ) - (ξ : ℂ)‖ = 1 - t
      rw [show (t : ℂ) * (ξ : ℂ) - (ξ : ℂ) = ((t - 1 : ℝ) : ℂ) * (ξ : ℂ) by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe,
        mul_one, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    rw [slope_def_field, norm_div, hden_eq, one_le_div (sub_pos.mpr ht.2)]
    exact hdiff_ge
  exact ge_of_tendsto (htend_norm.comp hγ_tend) h_ev

/-- Holomorphic boundary arc expansion: if `f` maps the circle arc `Circle.exp '' Icc a b`
injectively and unimodularly outside `1` with `1 ≤ ‖deriv f‖` on the open arc, then the
lifted image arc length is at least `b - a`. -/
theorem circleExp_image_Ioo_expand_of_norm_deriv_ge_one {f : ℂ → ℂ} {W : Set ℂ} {a b : ℝ}
    (hab : a < b) (ha0 : 0 < a) (hb2 : b < 2 * π)
    (hW_open : IsOpen W) (harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc a b) ⊆ W)
    (hf_diff : DifferentiableOn ℂ f W)
    (hf_inj : InjOn f (((↑) : Circle → ℂ) '' (Circle.exp '' Icc a b)))
    (hf_circle : ∀ t ∈ Icc a b, ‖f (Circle.exp t : ℂ)‖ = 1)
    (hf_ne1 : ∀ t ∈ Icc a b, f (Circle.exp t : ℂ) ≠ 1)
    (hf_deriv : ∀ t ∈ Ioo a b, 1 ≤ ‖deriv f (Circle.exp t : ℂ)‖) :
    let fa : Circle :=
      ⟨f (Circle.exp a : ℂ), mem_sphere_zero_iff_norm.mpr (hf_circle a (left_mem_Icc.mpr hab.le))⟩
    let fb : Circle :=
      ⟨f (Circle.exp b : ℂ), mem_sphere_zero_iff_norm.mpr (hf_circle b (right_mem_Icc.mpr hab.le))⟩
    ∃ a' b' : ℝ, 0 < a' ∧ a' < b' ∧ b' < 2 * π ∧
      f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) =
        (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a' b')) ∧
      ({circleLift fa, circleLift fb} : Set ℝ) = {a', b'} ∧
      b - a ≤ b' - a' := by
  intro fa fb
  classical
  let fc : Circle → Circle := fun ξ ↦
    if h : ‖f (ξ : ℂ)‖ = 1 then ⟨f (ξ : ℂ), mem_sphere_zero_iff_norm.mpr h⟩ else 1
  have hfc_val : ∀ t ∈ Icc a b, (fc (Circle.exp t) : ℂ) = f (Circle.exp t : ℂ) := fun t ht ↦
    congrArg ((↑) : Circle → ℂ) (dite_eq_left (hf_circle t ht))
  have hfc_eq : ∀ ξ ∈ Circle.exp '' Icc a b, (fc ξ : ℂ) = f (ξ : ℂ) := by
    rintro _ ⟨t, ht, rfl⟩; exact hfc_val t ht
  have hfc_cont : ContinuousOn fc (Circle.exp '' Icc a b) := by
    refine (Topology.IsInducing.subtypeVal (Y := ℂ)).continuousOn_iff.mpr ?_
    have hcont_f : ContinuousOn (fun ξ : Circle ↦ f (ξ : ℂ)) (Circle.exp '' Icc a b) :=
      hf_diff.continuousOn.comp continuous_subtype_val.continuousOn
        fun ξ hξ ↦ harc_sub (mem_image_of_mem _ hξ)
    exact hcont_f.congr fun ξ hξ ↦ hfc_eq ξ hξ
  have hfc_inj : InjOn fc (Circle.exp '' Icc a b) := fun ξ₁ hξ₁ ξ₂ hξ₂ heq ↦ by
    have h1 : f (ξ₁ : ℂ) = f (ξ₂ : ℂ) := by
      rw [← hfc_eq ξ₁ hξ₁, ← hfc_eq ξ₂ hξ₂, heq]
    exact Circle.coe_injective (hf_inj (mem_image_of_mem _ hξ₁) (mem_image_of_mem _ hξ₂) h1)
  have hfc_ne1 : ∀ t ∈ Icc a b, fc (Circle.exp t) ≠ 1 := fun t ht h1 ↦ by
    have hcoe := congrArg ((↑) : Circle → ℂ) h1
    rw [hfc_val t ht, Circle.coe_one] at hcoe
    exact hf_ne1 t ht hcoe
  obtain ⟨a', b', ha'0, ha'b', hb'2, himg_c, hset⟩ :=
    circleLift_image_Ioo_eq hab ha0 hb2 hfc_cont hfc_inj hfc_ne1
  have hfa_eq : fc (Circle.exp a) = fa := Subtype.ext (hfc_val a (left_mem_Icc.mpr hab.le))
  have hfb_eq : fc (Circle.exp b) = fb := Subtype.ext (hfc_val b (right_mem_Icc.mpr hab.le))
  rw [hfa_eq, hfb_eq] at hset
  let γ : ℝ → ℂ := fun t ↦ f (circleMap (0 : ℂ) 1 t)
  have hcmap : ∀ t : ℝ, circleMap (0 : ℂ) 1 t = (Circle.exp t : ℂ) := fun t ↦ by
    simp [circleMap, Circle.coe_exp]
  have himg_f : f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) =
      (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a' b')) := by
    have h1 : f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) =
        (((↑) : Circle → ℂ) '' (fc '' (Circle.exp '' Ioo a b))) := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
        exact ⟨fc ξ, ⟨ξ, hξ, rfl⟩, hfc_eq ξ (image_mono Ioo_subset_Icc_self hξ)⟩
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
        exact ⟨(ξ : ℂ), ⟨ξ, hξ, rfl⟩, (hfc_eq ξ (image_mono Ioo_subset_Icc_self hξ)).symm⟩
    exact h1.trans (congrArg (Set.image ((↑) : Circle → ℂ)) himg_c)
  have hγ_img : γ '' Ioo a b = f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) := by
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, ⟨t, ht, rfl⟩, rfl⟩, by simp [γ, hcmap]⟩
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, by simp [γ, hcmap]⟩
  have hγ_hd : ∀ t ∈ Ioo a b,
      HasDerivAt γ ((circleMap (0 : ℂ) 1 t * I) * deriv f (circleMap (0 : ℂ) 1 t)) t := by
    intro t ht
    have ht_W : circleMap (0 : ℂ) 1 t ∈ W := by
      rw [hcmap]; exact harc_sub ⟨Circle.exp t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩
    have hf_at := (hf_diff.differentiableAt (hW_open.mem_nhds ht_W)).hasDerivAt
    exact (hf_at.scomp t (hasDerivAt_circleMap 0 1 t)).congr_deriv (smul_eq_mul _ _)
  have hγ_diff : DifferentiableOn ℝ γ (Ioo a b) := fun t ht ↦
    (hγ_hd t ht).differentiableAt.differentiableWithinAt
  have hγ_deriv : EqOn (deriv γ)
      (fun t ↦ (circleMap (0 : ℂ) 1 t * I) * deriv f (circleMap (0 : ℂ) 1 t)) (Ioo a b) :=
    fun t ht ↦ (hγ_hd t ht).deriv
  have hγ_cont : ContinuousOn (deriv γ) (Ioo a b) := by
    refine ContinuousOn.congr ?_ hγ_deriv
    have hcm_cont : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    have hdf_cont : ContinuousOn (deriv f) W := (hf_diff.deriv hW_open).continuousOn
    exact (hcm_cont.continuousOn.mul continuousOn_const).mul
      (hdf_cont.comp hcm_cont.continuousOn fun t ht ↦ by
        rw [hcmap]; exact harc_sub ⟨Circle.exp t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩)
  have hγ_inj : InjOn γ (Ioo a b) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hinj_c : InjOn (circleMap (0 : ℂ) 1) (Ioo a b) :=
      (injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) one_ne_zero (by linarith)).mono
        Ioo_subset_Ico_self
    have hf_eq := hf_inj
      (by rw [hcmap]; exact ⟨Circle.exp t₁, ⟨t₁, Ioo_subset_Icc_self ht₁, rfl⟩, rfl⟩)
      (by rw [hcmap]; exact ⟨Circle.exp t₂, ⟨t₂, Ioo_subset_Icc_self ht₂, rfl⟩, rfl⟩)
      heq
    exact hinj_c ht₁ ht₂ hf_eq
  have hmeas_ge : ENNReal.ofReal (b - a) ≤ μH[1] (γ '' Ioo a b) := by
    rw [MeasureTheory.hausdorffMeasure_one_image_Ioo hγ_diff hγ_cont hγ_inj]
    calc ENNReal.ofReal (b - a)
        = ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioo, one_mul]
      _ ≤ ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            rw [hγ_deriv ht, eNorm_mul, ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_I,
              mul_one, norm_circleMap_zero, abs_one, ENNReal.ofReal_one, one_mul, hcmap,
              ENNReal.one_le_ofReal]
            exact hf_deriv t ht
  have hmeas_eq : μH[1] (γ '' Ioo a b) = ENNReal.ofReal (b' - a') := by
    rw [hγ_img, himg_f, circleExp_image_Ioo_hausdorffMeasure_one (by linarith)]
  have hofReal : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal (b' - a') := hmeas_eq ▸ hmeas_ge
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hofReal
  exact ⟨a', b', ha'0, ha'b', hb'2, himg_f, hset, hofReal⟩

/-- Order-preserving specialization of `circleExp_image_Ioo_expand_of_norm_deriv_ge_one`. -/
theorem circleExp_image_Ioo_expand_of_lt {f : ℂ → ℂ} {W : Set ℂ} {a b : ℝ}
    (hab : a < b) (ha0 : 0 < a) (hb2 : b < 2 * π)
    (hW_open : IsOpen W) (harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc a b) ⊆ W)
    (hf_diff : DifferentiableOn ℂ f W)
    (hf_inj : InjOn f (((↑) : Circle → ℂ) '' (Circle.exp '' Icc a b)))
    (hf_circle : ∀ t ∈ Icc a b, ‖f (Circle.exp t : ℂ)‖ = 1)
    (hf_ne1 : ∀ t ∈ Icc a b, f (Circle.exp t : ℂ) ≠ 1)
    (hf_deriv : ∀ t ∈ Ioo a b, 1 ≤ ‖deriv f (Circle.exp t : ℂ)‖)
    (hord : circleLift ⟨f (Circle.exp a : ℂ),
        mem_sphere_zero_iff_norm.mpr (hf_circle a (left_mem_Icc.mpr hab.le))⟩ <
      circleLift ⟨f (Circle.exp b : ℂ),
        mem_sphere_zero_iff_norm.mpr (hf_circle b (right_mem_Icc.mpr hab.le))⟩) :
    let fa : Circle :=
      ⟨f (Circle.exp a : ℂ), mem_sphere_zero_iff_norm.mpr (hf_circle a (left_mem_Icc.mpr hab.le))⟩
    let fb : Circle :=
      ⟨f (Circle.exp b : ℂ), mem_sphere_zero_iff_norm.mpr (hf_circle b (right_mem_Icc.mpr hab.le))⟩
    let a' := circleLift fa
    let b' := circleLift fb
    0 < a' ∧ a' < b' ∧ b' < 2 * π ∧
      f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) =
        (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a' b')) ∧
      b - a ≤ b' - a' := by
  intro fa fb a' b'
  obtain ⟨c, d, hc0, hcd, hd2, himg, hset, hexp⟩ :=
    circleExp_image_Ioo_expand_of_norm_deriv_ge_one hab ha0 hb2 hW_open harc_sub hf_diff hf_inj
      hf_circle hf_ne1 hf_deriv
  have hca : c = a' ∨ c = b' := by
    have hc_mem : c ∈ ({c, d} : Set ℝ) := by simp
    rw [← hset] at hc_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc_mem
  have hda : d = a' ∨ d = b' := by
    have hd_mem : d ∈ ({c, d} : Set ℝ) := by simp
    rw [← hset] at hd_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hd_mem
  rcases hca with hc_eq | hc_eq <;> rcases hda with hd_eq | hd_eq
  · exact absurd (hc_eq.trans hd_eq.symm) hcd.ne
  · refine ⟨hc_eq ▸ hc0, hord, hd_eq ▸ hd2, hc_eq ▸ hd_eq ▸ himg, ?_⟩
    rw [← hc_eq, ← hd_eq]; exact hexp
  · exact absurd (by linarith [hord, hcd, hc_eq, hd_eq] : False) id
  · exact absurd (hc_eq.trans hd_eq.symm) hcd.ne

end Papers.arxiv_2608_12844
