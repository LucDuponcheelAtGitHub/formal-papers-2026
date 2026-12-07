module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaStep

import PaperLib.Analysis.Complex.SchwarzFunction
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2608_12844.AnalyticJordan
import Papers.arxiv_2608_12844.OymaLowerBound
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# The Hayman--Wu Constant Is $\pi^2$

This module proves the main theorem (`\label{thm:main}`) of Paata Ivanisvili's paper
*"The Hayman--Wu constant is $\pi^2$"* (`arXiv:2608.12844`), under standard Lean axioms:

1. **Definitions (`\section{Introduction}`)**: `haymanWuLength φ Ω L` is the 1-dimensional
   Hausdorff measure `μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`, and `haymanWuConstant` is its
   supremum over all proper open simply connected domains `Ω ⊂neq ℂ`, conformal maps
   `φ : ball 0 1 → Ω`, and straight lines `L ⊆ ℂ`.
2. **Upper bound (`\eqref{eq:main}`)**: `haymanWu_upper_bound` proves
   `haymanWuLength φ Ω L ≤ ENNReal.ofReal (π ^ 2)` by reducing `L` to `ℝ` via a Euclidean
   motion, exhausting `Ω` by analytic Jordan domains `Ω_r = φ '' ball 0 r` (`0 < r < 1`)
   to apply `analyticJordan_haymanWu_upper_bound`, and taking `r ↑ 1` via
   `Monotone.measure_iUnion`.
3. **Exact constant**: combining `haymanWu_upper_bound` with `oyma_lower_bound` yields
   `haymanWuConstant_eq_pi_sq : haymanWuConstant = ENNReal.ofReal (π ^ 2)` and
   `haymanWuConstant_toReal_eq_pi_sq : haymanWuConstant.toReal = π ^ 2`.

## Main declarations

* `Papers.«arxiv-2608.12844».haymanWuLength`
* `Papers.«arxiv-2608.12844».haymanWuConstant`
* `Papers.«arxiv-2608.12844».haymanWu_upper_bound`
* `Papers.«arxiv-2608.12844».haymanWuConstant_eq_pi_sq`
* `Papers.«arxiv-2608.12844».haymanWuConstant_toReal_eq_pi_sq`

## Source correspondence

Corresponds to Section 1 (`\label{thm:main}`, `\eqref{eq:main}`) and Section 4
(`Completion of the proof`) of `S-V3.tex`.

-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2608_12844

/-- Conformal length `ℒ(φ, L) = ℋ¹(φ⁻¹(L ∩ Ω))` of the preimage of a line `L` inside `Ω`
under a conformal map `φ : ball 0 1 → Ω`. -/
def haymanWuLength (φ : ℂ → ℂ) (Ω L : Set ℂ) : ℝ≥0∞ :=
  μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (L ∩ Ω))

/-- Definitional unfolding of `haymanWuLength`. -/
theorem haymanWuLength_def (φ : ℂ → ℂ) (Ω L : Set ℂ) :
    haymanWuLength φ Ω L = μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (L ∩ Ω)) := by rfl

/-- The Hayman--Wu constant `C_HW`, defined as the supremum of `haymanWuLength φ Ω L` over all
proper open simply connected domains `Ω ⊂neq ℂ`, conformal bijections `φ : ball 0 1 → Ω`, and
straight lines `L ⊆ ℂ`. -/
def haymanWuConstant : ℝ≥0∞ :=
  ⨆ (Ω : Set ℂ) (_ : IsOpen Ω) (_ : Ω ≠ Set.univ) (_ : IsSimplyConnected Ω)
    (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (_ : Set.BijOn φ (ball (0 : ℂ) 1) Ω)
    (L : Set ℂ) (_ : IsAffineLine L),
    haymanWuLength φ Ω L

/-- Definitional unfolding of `haymanWuConstant`. -/
theorem haymanWuConstant_def :
    haymanWuConstant =
      ⨆ (Ω : Set ℂ) (_ : IsOpen Ω) (_ : Ω ≠ Set.univ) (_ : IsSimplyConnected Ω)
        (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
        (_ : Set.BijOn φ (ball (0 : ℂ) 1) Ω)
        (L : Set ℂ) (_ : IsAffineLine L),
        haymanWuLength φ Ω L := by rfl

private lemma haymanWu_inner_ball_bound {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : Set.BijOn φ (ball (0 : ℂ) 1) Ω)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    μH[1] ((ball (0 : ℂ) 1 ∩ φ ⁻¹' (Set.range Complex.ofReal ∩ Ω)) ∩ ball (0 : ℂ) r) ≤
      ENNReal.ofReal (π ^ 2) := by
  let H := hφ_diff.toOpenPartialHomeomorph isOpen_ball hφ_bij.injOn
  let f : ℂ → ℂ := H.symm
  have H_src : H.source = ball (0 : ℂ) 1 :=
    hφ_diff.toOpenPartialHomeomorph_source isOpen_ball hφ_bij.injOn
  have H_tgt : H.target = Ω :=
    (hφ_diff.toOpenPartialHomeomorph_target isOpen_ball hφ_bij.injOn).trans hφ_bij.image_eq
  have H_coe : (H : ℂ → ℂ) = φ :=
    hφ_diff.toOpenPartialHomeomorph_coe isOpen_ball hφ_bij.injOn
  have hf_diff : DifferentiableOn ℂ f Ω := by
    rw [← hφ_bij.image_eq]
    exact hφ_diff.differentiableOn_toOpenPartialHomeomorph_symm isOpen_ball hφ_bij.injOn
  have hf_left : ∀ w ∈ ball (0 : ℂ) 1, f (φ w) = w := fun w hw ↦ by
    have hmem : w ∈ H.source := H_src ▸ hw
    simpa [f, H_coe] using H.left_inv hmem
  have hf_right : ∀ z ∈ Ω, φ (f z) = z := fun z hz ↦ by
    have hmem : z ∈ H.target := H_tgt ▸ hz
    simpa [f, H_coe] using H.right_inv hmem
  have hf_inj : InjOn f Ω := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← hf_right z₁ hz₁, heq, hf_right z₂ hz₂]
  let Ω_r : Set ℂ := φ '' ball (0 : ℂ) r
  have hbr_sub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2
  have hΩr_sub : Ω_r ⊆ Ω := (image_mono hbr_sub).trans hφ_bij.image_eq.subset
  have hΩr_open : IsOpen Ω_r :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (hφ_diff.mono hbr_sub)
      (hφ_bij.injOn.mono hbr_sub)
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) r) := hφ_diff.continuousOn.mono hcb_sub
  have hcl_eq : closure Ω_r = φ '' closedBall (0 : ℂ) r := by
    apply Subset.antisymm
    · have hcomp : IsCompact (φ '' closedBall (0 : ℂ) r) :=
        (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hφ_cont
      exact closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed
    · have hcont' : ContinuousOn φ (closure (ball (0 : ℂ) r)) := by
        rwa [closure_ball (0 : ℂ) hr.1.ne']
      rw [← closure_ball (0 : ℂ) hr.1.ne']
      exact hcont'.image_closure
  have hcl_sub : closure Ω_r ⊆ Ω :=
    hcl_eq ▸ (image_mono hcb_sub).trans hφ_bij.image_eq.subset
  have hΩr_bdd : Bornology.IsBounded Ω_r :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hφ_cont).isBounded.subset
      (hcl_eq ▸ subset_closure)
  have hf_img : f '' Ω_r = ball (0 : ℂ) r := by
    ext w; simp only [Ω_r, mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hf_left u (hbr_sub hu)]
    · intro hw; exact ⟨φ w, ⟨w, hw, rfl⟩, hf_left w (hbr_sub hw)⟩
  have hΩr_jordan : TauCeti.IsJordanDomain Ω_r :=
    TauCeti.isJordanDomain_of_image_eq_ball hΩr_open hΩr_bdd (hf_diff.mono hΩr_sub)
      (hf_diff.continuousOn.mono hcl_sub) (eqOn_refl _ _) (hf_inj.mono hcl_sub) hr.1 hf_img
  let ψ : ℂ → ℂ := fun ζ ↦ φ ((r : ℂ) * ζ)
  let U : Set ℂ := ball (0 : ℂ) r⁻¹
  have hU_open : IsOpen U := isOpen_ball
  have hSU : sphere (0 : ℂ) 1 ⊆ U := fun ζ hζ ↦ by
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, hζ]
    exact one_lt_inv₀ hr.1 |>.mpr hr.2
  have hmaps_U : MapsTo (fun ζ : ℂ ↦ (r : ℂ) * ζ) U (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    calc r * ‖ζ‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hζ hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hψ_diff : DifferentiableOn ℂ ψ U :=
    hφ_diff.comp ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn hmaps_U
  have hr_ne0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hψ_inj : InjOn ψ U := hφ_bij.injOn.comp
    (fun ζ₁ _ ζ₂ _ heq ↦ mul_left_cancel₀ hr_ne0 heq) hmaps_U
  have hψ_deriv : ∀ ζ ∈ sphere (0 : ℂ) 1, deriv ψ ζ ≠ 0 := fun ζ hζ ↦
    TauCeti.deriv_ne_zero_of_injOn hψ_diff hU_open hψ_inj (hSU hζ)
  have hfr_eq : frontier Ω_r = ψ '' sphere (0 : ℂ) 1 := by
    rw [hΩr_open.frontier_eq, hcl_eq]
    have hsdiff : (φ '' closedBall (0 : ℂ) r) \ (φ '' ball (0 : ℂ) r) =
        φ '' (closedBall (0 : ℂ) r \ ball (0 : ℂ) r) := by
      ext z; simp only [Set.mem_sdiff, mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
        exact ⟨w, ⟨hw, fun hwb ↦ hnot ⟨w, hwb, rfl⟩⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hnot⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, fun ⟨u, hu, heq⟩ ↦
          hnot ((hφ_bij.injOn (hcb_sub hw) (hbr_sub hu) heq.symm) ▸ hu)⟩
    have hsph : closedBall (0 : ℂ) r \ ball (0 : ℂ) r = sphere (0 : ℂ) r := by
      ext w; simp [le_antisymm_iff]
    rw [hsdiff, hsph]
    ext z; simp only [mem_image, mem_sphere_zero_iff_norm, ψ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(r : ℂ)⁻¹ * w, ?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw,
          inv_mul_cancel₀ hr.1.ne']
      · rw [← mul_assoc, mul_inv_cancel₀ hr_ne0, one_mul]
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨(r : ℂ) * ζ, ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hζ, mul_one]
  have hΩr_an : Complex.IsRegularAnalyticCurve (frontier Ω_r) := by
    rw [hfr_eq]
    exact Complex.isRegularAnalyticCurve_of_circle_image hU_open hSU hψ_diff hψ_inj hψ_deriv
  let f_r : ℂ → ℂ := fun z ↦ (r : ℂ)⁻¹ * f z
  have hrinv_ne : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hr_ne0
  have hf_r_diff : DifferentiableOn ℂ f_r Ω_r :=
    ((hf_diff.mono hΩr_sub).const_mul ((r : ℂ)⁻¹))
  have hf_r_bij : Set.BijOn f_r Ω_r (ball (0 : ℂ) 1) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
    · have hfz : f z ∈ ball (0 : ℂ) r := hf_img ▸ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff] at hfz ⊢
      dsimp [f_r]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      calc r⁻¹ * ‖f z‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hfz (inv_pos.mpr hr.1)
        _ = 1 := inv_mul_cancel₀ hr.1.ne'
    · exact hf_inj (hΩr_sub hz₁) (hΩr_sub hz₂) (mul_left_cancel₀ hrinv_ne heq)
    · have hrw : (r : ℂ) * w ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        simpa using mul_lt_mul_of_pos_left hw hr.1
      rw [← hf_img] at hrw
      obtain ⟨z, hz, hfz⟩ := hrw
      refine ⟨z, hz, ?_⟩
      dsimp [f_r]; rw [hfz, ← mul_assoc, inv_mul_cancel₀ hr_ne0, one_mul]
  have hAJ := analyticJordan_haymanWu_upper_bound hΩr_jordan hΩr_an hf_r_diff hf_r_bij
  have hsmul_img :
      f_r '' (Ω_r ∩ Set.range Complex.ofReal) =
        (r : ℂ)⁻¹ • (f '' (Ω_r ∩ Set.range Complex.ofReal)) := by
    ext w; simp [f_r, Set.mem_smul_set, smul_eq_mul]
  let r_nn : ℝ≥0 := ⟨r, hr.1.le⟩
  have hr_nn_ne : r_nn ≠ 0 := fun h ↦ hr.1.ne' (congrArg Subtype.val h)
  have hsmul_meas :
      μH[1] (f_r '' (Ω_r ∩ Set.range Complex.ofReal)) =
        (r_nn : ℝ≥0∞)⁻¹ * μH[1] (f '' (Ω_r ∩ Set.range Complex.ofReal)) := by
    rw [hsmul_img, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one hrinv_ne]
    simp only [NNReal.rpow_one, ENNReal.smul_def, smul_eq_mul, nnNorm_inv, Complex.nnNorm_real,
      Real.nnNorm_of_nonneg hr.1.le]
    change ((r_nn⁻¹ : ℝ≥0) : ℝ≥0∞) * μH[1] (f '' (Ω_r ∩ Set.range Complex.ofReal)) = _
    rw [ENNReal.coe_inv hr_nn_ne]
  have hpre_eq :
      f '' (Ω_r ∩ Set.range Complex.ofReal) =
        (ball (0 : ℂ) 1 ∩ φ ⁻¹' (Set.range Complex.ofReal ∩ Ω)) ∩ ball (0 : ℂ) r := by
    ext w; simp only [Ω_r, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨z, ⟨⟨u, hu, rfl⟩, hreal⟩, rfl⟩
      rw [hf_left u (hbr_sub hu)]
      exact ⟨⟨hbr_sub hu, hreal, hφ_bij.mapsTo (hbr_sub hu)⟩, hu⟩
    · rintro ⟨⟨hw1, hreal, _⟩, hwr⟩
      exact ⟨φ w, ⟨⟨w, hwr, rfl⟩, hreal⟩, hf_left w hw1⟩
  rw [← hpre_eq]
  have hr_le1 : (r_nn : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact hr.2.le
  calc μH[1] (f '' (Ω_r ∩ Set.range Complex.ofReal))
      = (r_nn : ℝ≥0∞) *
          ((r_nn : ℝ≥0∞)⁻¹ * μH[1] (f '' (Ω_r ∩ Set.range Complex.ofReal))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hr_nn_ne)
          ENNReal.coe_ne_top, one_mul]
    _ = (r_nn : ℝ≥0∞) * μH[1] (f_r '' (Ω_r ∩ Set.range Complex.ofReal)) := by
        rw [hsmul_meas]
    _ ≤ (r_nn : ℝ≥0∞) * ENNReal.ofReal (π ^ 2) := by gcongr
    _ ≤ 1 * ENNReal.ofReal (π ^ 2) := mul_le_mul_of_nonneg_right hr_le1 bot_le
    _ = ENNReal.ofReal (π ^ 2) := one_mul _

private lemma haymanWu_upper_bound_realAxis {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : Set.BijOn φ (ball (0 : ℂ) 1) Ω) :
    haymanWuLength φ Ω (Set.range Complex.ofReal) ≤ ENNReal.ofReal (π ^ 2) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [r]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h12 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith only [h12], by linarith only [hpos]⟩
  have hr_mono : Monotone r := fun m n hmn ↦ by
    dsimp [r]
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [one_div_le_one_div_of_le hm hle]
  let A : Set ℂ := ball (0 : ℂ) 1 ∩ φ ⁻¹' (Set.range Complex.ofReal ∩ Ω)
  have hA_mono : Monotone fun n ↦ A ∩ ball (0 : ℂ) (r n) := fun m n hmn ↦
    inter_subset_inter_right A (ball_subset_ball (hr_mono hmn))
  have hA_eq : A = ⋃ n : ℕ, A ∩ ball (0 : ℂ) (r n) := by
    rw [← inter_iUnion]
    apply Subset.antisymm
    · intro w hw
      refine ⟨hw, ?_⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hw1)
      refine mem_iUnion.mpr ⟨N, mem_ball_zero_iff.mpr ?_⟩
      dsimp [r]
      have hle : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith only [hN, hle]
    · exact inter_subset_left
  rw [haymanWuLength_def]
  change μH[1] A ≤ ENNReal.ofReal (π ^ 2)
  rw [hA_eq, hA_mono.measure_iUnion]
  exact iSup_le fun n ↦ haymanWu_inner_ball_bound hφ_diff hφ_bij (hr_mem n)

/-- **Hayman--Wu theorem (`\eqref{eq:main}`)**: for every proper open simply connected domain
`Ω ⊂neq ℂ`, conformal bijection `φ : ball 0 1 → Ω`, and straight line `L ⊆ ℂ`, the 1-dimensional
Hausdorff measure of `ball 0 1 ∩ φ ⁻¹' (L ∩ Ω)` is at most `π ^ 2`. -/
theorem haymanWu_upper_bound {Ω : Set ℂ} (_hΩ_open : IsOpen Ω) (_hΩ_ne : Ω ≠ Set.univ)
    (_hΩ_sc : IsSimplyConnected Ω) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : Set.BijOn φ (ball (0 : ℂ) 1) Ω) {L : Set ℂ} (hL : IsAffineLine L) :
    haymanWuLength φ Ω L ≤ ENNReal.ofReal (π ^ 2) := by
  obtain ⟨z₀, v, hv, rfl⟩ := (isAffineLine_iff L).mp hL
  let u : ℂ := v / (‖v‖ : ℂ)
  have hu_ne : u ≠ 0 := div_ne_zero hv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  let T : ℂ → ℂ := fun z ↦ u⁻¹ * (z - z₀)
  have hT_inj : Function.Injective T := fun z₁ z₂ heq ↦ by
    have hsub : z₁ - z₀ = z₂ - z₀ := mul_left_cancel₀ (inv_ne_zero hu_ne) heq
    exact sub_left_inj.mp hsub
  have hT_diff : Differentiable ℂ T :=
    (differentiable_const u⁻¹).mul (differentiable_id.sub (differentiable_const z₀))
  let φ' : ℂ → ℂ := T ∘ φ
  let Ω' : Set ℂ := T '' Ω
  have hφ'_diff : DifferentiableOn ℂ φ' (ball (0 : ℂ) 1) :=
    hT_diff.comp_differentiableOn hφ_diff
  have hφ'_bij : Set.BijOn φ' (ball (0 : ℂ) 1) Ω' :=
    (hT_inj.injOn.bijOn_image).comp hφ_bij
  have hpre_eq :
      ball (0 : ℂ) 1 ∩ φ ⁻¹' ((Set.range fun t : ℝ ↦ z₀ + (t : ℂ) * v) ∩ Ω) =
        ball (0 : ℂ) 1 ∩ φ' ⁻¹' (Set.range Complex.ofReal ∩ Ω') := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_range, φ', Function.comp_apply]
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    constructor
    · rintro ⟨hw, ⟨t, ht⟩, hwΩ⟩
      refine ⟨hw, ⟨‖v‖ * t, ?_⟩, ⟨φ w, hwΩ, rfl⟩⟩
      dsimp [T, u]
      rw [← ht]
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_norm_pos.ne'
      rw [Complex.ofReal_mul]; field_simp [hv, hvn]; ring
    · rintro ⟨hw, ⟨s, hs⟩, hwΩ'⟩
      refine ⟨hw, ⟨s / ‖v‖, ?_⟩, hφ_bij.mapsTo hw⟩
      dsimp [T, u] at hs
      have h1 : φ w - z₀ = u * (s : ℂ) := by
        calc φ w - z₀ = u * (u⁻¹ * (φ w - z₀)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
          _ = u * (s : ℂ) := by rw [← hs]
      have h2 : φ w = z₀ + u * (s : ℂ) := by linear_combination h1
      rw [h2]; dsimp [u]; rw [Complex.ofReal_div]
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_norm_pos.ne'
      field_simp [hvn]
  rw [haymanWuLength_def, hpre_eq, ← haymanWuLength_def]
  exact haymanWu_upper_bound_realAxis hφ'_diff hφ'_bij

/-- **Main Theorem (`\label{thm:main}`)**: the Hayman--Wu constant `haymanWuConstant` equals
`ENNReal.ofReal (π ^ 2)`. -/
theorem haymanWuConstant_eq_pi_sq :
    haymanWuConstant = ENNReal.ofReal (π ^ 2) := by
  rw [haymanWuConstant_def]
  apply le_antisymm
  · refine iSup_le fun Ω ↦ iSup_le fun hΩ_open ↦ iSup_le fun hΩ_ne ↦ iSup_le fun hΩ_sc ↦
      iSup_le fun φ ↦ iSup_le fun hφ_diff ↦ iSup_le fun hφ_bij ↦
      iSup_le fun L ↦ iSup_le fun hL ↦ ?_
    exact haymanWu_upper_bound hΩ_open hΩ_ne hΩ_sc hφ_diff hφ_bij hL
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : 0 < min (ε : ℝ) 1 := lt_min (NNReal.coe_pos.mpr hε) zero_lt_one
    obtain ⟨Ω, φ, L, hΩ_open, hΩ_ne, hΩ_sc, hφ_diff, hφ_bij, hL, hmeas⟩ :=
      oyma_lower_bound hε'
    rw [← haymanWuLength_def] at hmeas
    have hle_sup : haymanWuLength φ Ω L ≤
        ⨆ (Ω : Set ℂ) (_ : IsOpen Ω) (_ : Ω ≠ Set.univ) (_ : IsSimplyConnected Ω)
          (φ : ℂ → ℂ) (_ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
          (_ : Set.BijOn φ (ball (0 : ℂ) 1) Ω)
          (L : Set ℂ) (_ : IsAffineLine L),
          haymanWuLength φ Ω L :=
      le_iSup_of_le Ω <| le_iSup_of_le hΩ_open <| le_iSup_of_le hΩ_ne <|
        le_iSup_of_le hΩ_sc <| le_iSup_of_le φ <| le_iSup_of_le hφ_diff <|
        le_iSup_of_le hφ_bij <| le_iSup_of_le L <| le_iSup_of_le hL le_rfl
    have hle_pi : ENNReal.ofReal (π ^ 2) ≤
        ENNReal.ofReal (π ^ 2 - min (ε : ℝ) 1) + (ε : ℝ≥0∞) := by
      have h0 : 0 ≤ π ^ 2 - min (ε : ℝ) 1 := by
        have hpi := Real.pi_gt_three
        nlinarith only [hpi, min_le_right (ε : ℝ) 1]
      have h1 : (π ^ 2 : ℝ) ≤ (π ^ 2 - min (ε : ℝ) 1) + (ε : ℝ) := by
        linarith only [min_le_left (ε : ℝ) 1]
      have h2 := ENNReal.ofReal_le_ofReal h1
      simpa [ENNReal.ofReal_add h0 (NNReal.coe_nonneg ε)] using h2
    exact hle_pi.trans (by have := hmeas.le.trans hle_sup; gcongr)

/-- Real-valued corollary: `haymanWuConstant.toReal = π ^ 2`. -/
theorem haymanWuConstant_toReal_eq_pi_sq :
    haymanWuConstant.toReal = π ^ 2 := by
  rw [haymanWuConstant_eq_pi_sq, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2608_12844
