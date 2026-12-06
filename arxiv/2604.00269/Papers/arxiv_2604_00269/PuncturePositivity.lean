/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.Density

import Papers.arxiv_2604_00269.PunctureDensity
import PaperLib.Analysis.Complex.SchwarzianZero
import PaperLib.Analysis.ODE.GlobalLipschitzODE
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Complex.Conformal.Schwarzian

/-!
# Strict Positivity of the Inner Radius for Finitely Punctured Spheres

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
every finitely punctured complex plane $\mathbb{C} \setminus S$ ($S$ finite, $|S| \ge 2$) has
strictly positive inner radius of univalence (`0 < Complex.innerRadius ((S : Set ℂ)ᶜ)`).

## Main declarations

* `Papers.arxiv_2604_00269.innerRadius_sdiff_finset_pos`: strict positivity
  `0 < Complex.innerRadius ((S : Set ℂ)ᶜ)` for every finite `S : Finset ℂ` with `2 ≤ S.card`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

section PuncturePositivityProof

private lemma analyticAt_iteratedDeriv {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {z : ℂ} (hz : z ∈ Ω) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  have hfan : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd hΩ
  induction n with
  | zero => simpa using hfan z hz
  | @succ k ih =>
    have heq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext w; simp [iteratedDeriv_succ]
    rw [heq]
    exact ih.deriv

private lemma hasDerivAt_iteratedDeriv_comp {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {γ γ' : ℝ → ℂ} {t : ℝ} (ht : γ t ∈ Ω)
    (hγ : HasDerivAt γ (γ' t) t) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv n f (γ s))
      (iteratedDeriv (n + 1) f (γ t) * γ' t) t := by
  have hfn : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (γ t)) (γ t) := by
    have hd := (analyticAt_iteratedDeriv hΩ hf ht n).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at hd
  have hc := (hfn.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  convert hc using 1
  · rfl
  · simp [smul_eq_mul, mul_comm]

private lemma schwarzian_ode_on_path {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hdf : ∀ z ∈ Ω, deriv f z ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    {γ γ' : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L) (hγ_mem : ∀ t ∈ Icc 0 L, γ t ∈ Ω)
    (hγ_cont : Continuous γ) (hγ'_cont : Continuous γ')
    (hγ_diff : ∀ t ∈ Icc 0 L, HasDerivAt γ (γ' t) t) (V₀ Y₀ : ℂ)
    (hD₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      2 * deriv f (γ 0) * Q (γ 0) * Y₀ +
        (iteratedDeriv 2 f (γ 0) * Q (γ 0) - 2 * α * deriv f (γ 0) ^ 2) * V₀ = 0)
    (hQ₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      Q (γ 0) ≠ 0)
    (hsq₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      deriv f z₀ * deriv f (γ 0) * V₀ ^ 2 = Q (γ 0) ^ 2) :
    let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
    let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
    ∃ V Y : ℝ → ℂ,
      V 0 = V₀ ∧ Y 0 = Y₀ ∧
      ContinuousOn V (Icc 0 L) ∧ ContinuousOn Y (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L, HasDerivAt V (γ' t * Y t) t) ∧
      (∀ t ∈ Icc 0 L, HasDerivAt Y (-1 / 2 * γ' t * TauCeti.schwarzian f (γ t) * V t) t) ∧
      (∀ t ∈ Icc 0 L,
        2 * deriv f (γ t) * Q (γ t) * Y t +
          (iteratedDeriv 2 f (γ t) * Q (γ t) - 2 * α * deriv f (γ t) ^ 2) * V t = 0) ∧
      ((∀ t ∈ Icc 0 L, V t ≠ 0) →
        ∀ t ∈ Icc 0 L, Q (γ t) ≠ 0 ∧ deriv f z₀ * deriv f (γ t) * V t ^ 2 = Q (γ t) ^ 2) := by
  classical
  let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
  let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
  let cl : ℝ → ℝ := fun t ↦ max 0 (min t L)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcl_mem : ∀ t : ℝ, cl t ∈ Icc 0 L := fun t ↦
    ⟨le_max_left 0 _, max_le hL (min_le_right t L)⟩
  have hcl_eq : ∀ t ∈ Icc 0 L, cl t = t := fun t ht ↦ by
    dsimp [cl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let a₁ : ℝ → ℂ := fun t ↦ γ' (cl t)
  let a₂ : ℝ → ℂ := fun t ↦ -1 / 2 * γ' (cl t) * TauCeti.schwarzian f (γ (cl t))
  have hS_diff : DifferentiableOn ℂ (TauCeti.schwarzian f) Ω :=
    schwarzian_differentiableOn hΩ hf hdf
  have ha₁_cont : Continuous a₁ := hγ'_cont.comp hcl_cont
  have ha₂_cont : Continuous a₂ := by
    have hcomp : Continuous (fun t : ℝ ↦ TauCeti.schwarzian f (γ (cl t))) :=
      hS_diff.continuousOn.comp_continuous (hγ_cont.comp hcl_cont) fun t ↦ hγ_mem _ (hcl_mem t)
    exact (continuous_const.mul ha₁_cont).mul hcomp
  have hbd₁ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t ∈ Icc 0 L, ‖γ' t‖ ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hγ'_cont.norm.continuousOn
    refine ⟨max M₁ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    exact (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hbd₂ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ t ∈ Icc 0 L, ‖-1 / 2 * γ' t * TauCeti.schwarzian f (γ t)‖ ≤ M₂ := by
    have hcont_c : ContinuousOn
        (fun t : ℝ ↦ ‖-1 / 2 * γ' t * TauCeti.schwarzian f (γ t)‖) (Icc 0 L) := by
      have h1 : ContinuousOn (fun t : ℂ ↦ TauCeti.schwarzian f t) Ω := hS_diff.continuousOn
      have h2 : ContinuousOn (fun t : ℝ ↦ TauCeti.schwarzian f (γ t)) (Icc 0 L) :=
        h1.comp hγ_cont.continuousOn hγ_mem
      exact ((continuousOn_const.mul hγ'_cont.continuousOn).mul h2).norm
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hcont_c
    refine ⟨max M₂ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    exact (hM₂ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hbd₁
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbd₂
  let K : ℝ≥0 := ⟨max M₁ M₂, le_max_of_le_left hM₁_nn⟩
  let F : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p ↦ (a₁ t * p.2, a₂ t * p.1)
  have hF_lip : ∀ t : ℝ, LipschitzWith K (F t) := fun t ↦ by
    rw [lipschitzWith_iff_norm_sub_le]
    intro p q
    have ha1_le : ‖a₁ t‖ ≤ (K : ℝ) := (hM₁ (cl t) (hcl_mem t)).trans (le_max_left M₁ M₂)
    have ha2_le : ‖a₂ t‖ ≤ (K : ℝ) := (hM₂ (cl t) (hcl_mem t)).trans (le_max_right M₁ M₂)
    change ‖(a₁ t * p.2 - a₁ t * q.2, a₂ t * p.1 - a₂ t * q.1)‖ ≤ (K : ℝ) * ‖p - q‖
    rw [Prod.norm_def]
    dsimp only
    refine max_le ?_ ?_
    · rw [← mul_sub, norm_mul]
      have hq2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
      exact mul_le_mul ha1_le hq2 (norm_nonneg _) K.2
    · rw [← mul_sub, norm_mul]
      have hq1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
      exact mul_le_mul ha2_le hq1 (norm_nonneg _) K.2
  have hF_cont : ∀ p : ℂ × ℂ, Continuous (fun t ↦ F t p) := fun p ↦
    (ha₁_cont.mul continuous_const).prodMk (ha₂_cont.mul continuous_const)
  obtain ⟨Φ, hΦ₀, hΦ_deriv⟩ :=
    ODE.exists_forall_hasDerivAt_of_lipschitzWith hF_lip hF_cont 0 (V₀, Y₀)
  let V : ℝ → ℂ := fun t ↦ (Φ t).1
  let Y : ℝ → ℂ := fun t ↦ (Φ t).2
  have hV₀ : V 0 = V₀ := congrArg Prod.fst hΦ₀
  have hY₀ : Y 0 = Y₀ := congrArg Prod.snd hΦ₀
  have hV_deriv : ∀ t ∈ Icc 0 L, HasDerivAt V (γ' t * Y t) t := fun t ht ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t)
    simpa [Function.comp_def, a₁, hcl_eq t ht, V, Y, F] using hd
  have hY_deriv :
      ∀ t ∈ Icc 0 L, HasDerivAt Y (-1 / 2 * γ' t * TauCeti.schwarzian f (γ t) * V t) t :=
    fun t ht ↦ by
      have hd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t)
      simpa [Function.comp_def, a₂, hcl_eq t ht, V, Y, F] using hd
  have hV_cont : ContinuousOn V (Icc 0 L) := fun t ht ↦
    (hV_deriv t ht).continuousAt.continuousWithinAt
  have hY_cont : ContinuousOn Y (Icc 0 L) := fun t ht ↦
    (hY_deriv t ht).continuousAt.continuousWithinAt
  let D : ℝ → ℂ := fun t ↦
    2 * deriv f (γ t) * Q (γ t) * Y t +
      (iteratedDeriv 2 f (γ t) * Q (γ t) - 2 * α * deriv f (γ t) ^ 2) * V t
  have hD_deriv : ∀ t ∈ Icc 0 L,
      HasDerivAt D
        ((3 / 2 : ℂ) * γ' t * (iteratedDeriv 2 f (γ t) / deriv f (γ t)) * D t) t := by
    intro t ht
    have hγt : γ t ∈ Ω := hγ_mem t ht
    have hdf_t : deriv f (γ t) ≠ 0 := hdf (γ t) hγt
    have hf0 : HasDerivAt (fun s ↦ f (γ s)) (deriv f (γ t) * γ' t) t := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_comp hΩ hf hγt (hγ_diff t ht) 0
    have hf1 : HasDerivAt (fun s ↦ deriv f (γ s)) (iteratedDeriv 2 f (γ t) * γ' t) t := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_comp hΩ hf hγt (hγ_diff t ht) 1
    have hf2 :
        HasDerivAt (fun s ↦ iteratedDeriv 2 f (γ s)) (iteratedDeriv 3 f (γ t) * γ' t) t :=
      hasDerivAt_iteratedDeriv_comp hΩ hf hγt (hγ_diff t ht) 2
    have hQ_d : HasDerivAt (fun s ↦ Q (γ s)) (α * (deriv f (γ t) * γ' t)) t := by
      dsimp [Q]
      exact ((hf0.sub_const (f z₀)).const_mul α).const_add (deriv f z₀)
    have hterm1 :
        HasDerivAt (fun s ↦ 2 * deriv f (γ s) * Q (γ s) * Y s)
          ((2 * (iteratedDeriv 2 f (γ t) * γ' t) * Q (γ t) +
            2 * deriv f (γ t) * (α * (deriv f (γ t) * γ' t))) * Y t +
           2 * deriv f (γ t) * Q (γ t) *
            (-1 / 2 * γ' t * TauCeti.schwarzian f (γ t) * V t)) t :=
      (((hf1.const_mul (2 : ℂ)).mul hQ_d).mul (hY_deriv t ht))
    have hterm2 :
        HasDerivAt (fun s ↦ (iteratedDeriv 2 f (γ s) * Q (γ s) - 2 * α * deriv f (γ s) ^ 2) * V s)
          ((((iteratedDeriv 3 f (γ t) * γ' t) * Q (γ t) +
              iteratedDeriv 2 f (γ t) * (α * (deriv f (γ t) * γ' t))) -
            2 * α * (2 * deriv f (γ t) ^ 1 * (iteratedDeriv 2 f (γ t) * γ' t))) * V t +
           (iteratedDeriv 2 f (γ t) * Q (γ t) - 2 * α * deriv f (γ t) ^ 2) * (γ' t * Y t)) t :=
      (((hf2.mul hQ_d).sub ((hf1.pow 2).const_mul (2 * α))).mul (hV_deriv t ht))
    convert hterm1.add hterm2 using 1
    rw [TauCeti.schwarzian_eq_div_sub_sq f (γ t)]
    dsimp [D]
    field_simp [hdf_t]
    ring
  have hD_cont : ContinuousOn D (Icc 0 L) := fun t ht ↦
    (hD_deriv t ht).continuousAt.continuousWithinAt
  have hD₀' : D 0 = 0 := by
    dsimp [D, α, Q] at hD₀ ⊢
    rw [hV₀, hY₀]
    exact hD₀
  have hD_zero : ∀ t ∈ Icc 0 L, D t = 0 := by
    have hcoeff_cont :
        ContinuousOn (fun t : ℝ ↦
          ‖(3 / 2 : ℂ) * γ' t * (iteratedDeriv 2 f (γ t) / deriv f (γ t))‖) (Icc 0 L) := by
      have hfan := hf.analyticOnNhd hΩ
      have hd1 : ContinuousOn (fun w ↦ deriv f w) Ω := fun w hw ↦
        (hfan w hw).deriv.continuousAt.continuousWithinAt
      have hd2 : ContinuousOn (fun w ↦ iteratedDeriv 2 f w) Ω := fun w hw ↦
        (analyticAt_iteratedDeriv hΩ hf hw 2).continuousAt.continuousWithinAt
      have hc1 : ContinuousOn (fun t ↦ deriv f (γ t)) (Icc 0 L) :=
        hd1.comp hγ_cont.continuousOn hγ_mem
      have hc2 : ContinuousOn (fun t ↦ iteratedDeriv 2 f (γ t)) (Icc 0 L) :=
        hd2.comp hγ_cont.continuousOn hγ_mem
      exact ((continuousOn_const.mul hγ'_cont.continuousOn).mul
        (hc2.div hc1 fun t ht ↦ hdf (γ t) (hγ_mem t ht))).norm
    obtain ⟨M_D, hM_D⟩ := isCompact_Icc.bddAbove_image hcoeff_cont
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M_D) hD_cont
      (fun t ht ↦ (hD_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hD₀' fun t ht ↦ ?_
    have hle : ‖(3 / 2 : ℂ) * γ' t * (iteratedDeriv 2 f (γ t) / deriv f (γ t))‖ ≤ M_D :=
      hM_D ⟨t, Ico_subset_Icc_self ht, rfl⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  refine ⟨V, Y, hV₀, hY₀, hV_cont, hY_cont, hV_deriv, hY_deriv, hD_zero, ?_⟩
  intro hV_ne
  have hQ_ne : ∀ t ∈ Icc 0 L, Q (γ t) ≠ 0 := by
    intro t ht hQt
    have hDt := hD_zero t ht
    dsimp [D] at hDt
    rw [hQt, mul_zero, zero_mul, zero_add, mul_zero, zero_sub] at hDt
    have hmul : (-2 * α) * (deriv f (γ t) ^ 2 * V t) = 0 := by linear_combination hDt
    have hne1 : deriv f (γ t) ^ 2 * V t ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (hdf (γ t) (hγ_mem t ht))) (hV_ne t ht)
    have hα0 : α = 0 := by
      have h2α : -2 * α = 0 := (mul_eq_zero.mp hmul).resolve_right hne1
      linear_combination -h2α / 2
    have hQval : Q (γ t) = deriv f z₀ := by simp [Q, hα0]
    exact hdf z₀ hz₀ (hQval ▸ hQt)
  let R : ℝ → ℂ := fun t ↦ deriv f z₀ * deriv f (γ t) * V t ^ 2 / Q (γ t) ^ 2 - 1
  have hR_deriv : ∀ t ∈ Icc 0 L, HasDerivAt R 0 t := fun t ht ↦ by
    have hγt : γ t ∈ Ω := hγ_mem t ht
    have hf0 : HasDerivAt (fun s ↦ f (γ s)) (deriv f (γ t) * γ' t) t := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_comp hΩ hf hγt (hγ_diff t ht) 0
    have hf1 : HasDerivAt (fun s ↦ deriv f (γ s)) (iteratedDeriv 2 f (γ t) * γ' t) t := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_comp hΩ hf hγt (hγ_diff t ht) 1
    have hQ_d : HasDerivAt (fun s ↦ Q (γ s)) (α * (deriv f (γ t) * γ' t)) t := by
      dsimp [Q]
      exact ((hf0.sub_const (f z₀)).const_mul α).const_add (deriv f z₀)
    have hnum_d :
        HasDerivAt (fun s ↦ deriv f z₀ * deriv f (γ s) * V s ^ 2)
          ((deriv f z₀ * (iteratedDeriv 2 f (γ t) * γ' t)) * V t ^ 2 +
            (deriv f z₀ * deriv f (γ t)) * (2 * V t ^ 1 * (γ' t * Y t))) t :=
      ((hf1.const_mul (deriv f z₀)).mul ((hV_deriv t ht).pow 2))
    have hden_d :
        HasDerivAt (fun s ↦ Q (γ s) ^ 2) (2 * Q (γ t) ^ 1 * (α * (deriv f (γ t) * γ' t))) t :=
      hQ_d.pow 2
    have hq_d := (hnum_d.div hden_d (pow_ne_zero 2 (hQ_ne t ht))).sub_const 1
    convert hq_d using 1
    have hDt := hD_zero t ht
    dsimp [D] at hDt
    have hQne := hQ_ne t ht
    have hcalc :
        ((deriv f z₀ * (iteratedDeriv 2 f (γ t) * γ' t) * V t ^ 2 +
            deriv f z₀ * deriv f (γ t) * (2 * V t ^ 1 * (γ' t * Y t))) * Q (γ t) ^ 2 -
          deriv f z₀ * deriv f (γ t) * V t ^ 2 * (2 * Q (γ t) ^ 1 * (α * (deriv f (γ t) * γ' t)))) =
          deriv f z₀ * γ' t * V t * Q (γ t) *
            (2 * deriv f (γ t) * Q (γ t) * Y t +
              (iteratedDeriv 2 f (γ t) * Q (γ t) - 2 * α * deriv f (γ t) ^ 2) * V t) := by
      ring
    rw [hcalc, hDt, mul_zero, zero_div]
  have hR_cont : ContinuousOn R (Icc 0 L) := fun t ht ↦
    (hR_deriv t ht).continuousAt.continuousWithinAt
  have hR₀ : R 0 = 0 := by
    dsimp [R]
    rw [hV₀, div_sub_one (pow_ne_zero 2 hQ₀)]
    exact div_eq_zero_iff.mpr (Or.inl (sub_eq_zero.mpr hsq₀))
  have hR_zero : ∀ t ∈ Icc 0 L, R t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hR_cont
      (fun t ht ↦ (hR_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hR₀
      fun t _ ↦ by simp
  intro t ht
  refine ⟨hQ_ne t ht, ?_⟩
  have hRt := hR_zero t ht
  dsimp [R] at hRt
  rw [sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero 2 (hQ_ne t ht))] at hRt
  exact hRt

private lemma circle_ode_bound {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hdf : ∀ z ∈ Ω, deriv f z ≠ 0) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ 1 / 40000) (hS_norm : Complex.schwarzianNorm f Ω ≤ (c : ℝ≥0∞))
    {p : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball p (2 * r) \ {p} ⊆ Ω)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
    let z₀ : ℂ := p + (r : ℂ)
    let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
    let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
    let w : ℂ := p + (r : ℂ) * Complex.exp ((sgn * t : ℝ) * Complex.I)
    ∃ V Y : ℂ,
      ‖V - 1‖ ≤ 1 / 50 ∧ r * ‖Y‖ ≤ 1 / 50 ∧
      Q w ≠ 0 ∧
      deriv f z₀ * deriv f w * V ^ 2 = Q w ^ 2 ∧
      2 * deriv f w * Q w * Y +
        (iteratedDeriv 2 f w * Q w - 2 * α * deriv f w ^ 2) * V = 0 := by
  let z₀ : ℂ := p + (r : ℂ)
  have hz₀ : z₀ ∈ Ω := by
    refine hsub ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm]; simp [z₀, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
    · intro h; have : (r : ℂ) = 0 := add_eq_left.mp h
      exact hr.ne' (Complex.ofReal_eq_zero.mp this)
  let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
  let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
  let γ : ℝ → ℂ := fun s ↦ p + (r : ℂ) * Complex.exp ((sgn * s : ℝ) * Complex.I)
  let γ' : ℝ → ℂ := fun s ↦
    (r : ℂ) * ((sgn : ℂ) * Complex.I) * Complex.exp ((sgn * s : ℝ) * Complex.I)
  have hγ_sphere : ∀ s : ℝ, ‖γ s - p‖ = r := fun s ↦ by
    dsimp [γ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγ_mem : ∀ s : ℝ, γ s ∈ Ω := fun s ↦ by
    refine hsub ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, hγ_sphere]; linarith
    · intro h
      have h0 : ‖γ s - p‖ = 0 := by rw [Set.mem_singleton_iff.mp h, sub_self, norm_zero]
      rw [hγ_sphere] at h0; linarith
  have hγ_ball : ∀ s : ℝ, ball (γ s) r ⊆ Ω := fun s ζ hζ ↦ by
    have hζ_norm : ‖ζ - γ s‖ < r := mem_ball_iff_norm.mp hζ
    refine hsub ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm]
      calc ‖ζ - p‖ = ‖(ζ - γ s) + (γ s - p)‖ := by ring_nf
        _ ≤ ‖ζ - γ s‖ + ‖γ s - p‖ := norm_add_le _ _
        _ < r + r := by linarith [hγ_sphere s]
        _ = 2 * r := by ring
    · intro h
      have hζp : ζ = p := Set.mem_singleton_iff.mp h
      have h1 : ‖p - γ s‖ < r := hζp ▸ hζ_norm
      rw [norm_sub_rev, hγ_sphere s] at h1
      exact lt_irrefl r h1
  have hγ_diff : ∀ s : ℝ, HasDerivAt γ (γ' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ ((sgn * u : ℝ) : ℂ) * Complex.I)
        ((sgn : ℂ) * Complex.I) s := by
      have hs : HasDerivAt (fun u : ℝ ↦ (sgn * u : ℝ)) sgn s := by
        simpa using (hasDerivAt_id' s).const_mul sgn
      convert (hs.ofReal_comp).mul_const Complex.I using 1
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (r : ℂ)
    convert hmul.const_add p using 1
    dsimp [γ']; ring
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_diff s).continuousAt
  have hγ'_cont : Continuous γ' := by
    dsimp [γ']
    fun_prop
  have hγ'_norm : ∀ s : ℝ, ‖γ' s‖ = r := fun s ↦ by
    dsimp [γ']
    have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by
      rw [Complex.norm_real]
      rcases hsgn with rfl | rfl <;> norm_num
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hsgn_norm,
      Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγ0 : γ 0 = z₀ := by simp [γ, z₀]
  have hD₀ :
      2 * deriv f (γ 0) * Q (γ 0) * 0 +
        (iteratedDeriv 2 f (γ 0) * Q (γ 0) - 2 * α * deriv f (γ 0) ^ 2) * 1 = 0 := by
    rw [hγ0]
    have hQz₀ : Q z₀ = deriv f z₀ := by simp [Q]
    rw [hQz₀]
    dsimp [α]
    have hdf0 : deriv f z₀ ≠ 0 := hdf z₀ hz₀
    field_simp [hdf0]
    ring
  have hQ₀ : Q (γ 0) ≠ 0 := by rw [hγ0]; simp [Q, hdf z₀ hz₀]
  have hsq₀ : deriv f z₀ * deriv f (γ 0) * (1 : ℂ) ^ 2 = Q (γ 0) ^ 2 := by
    rw [hγ0]; simp [Q]; ring
  obtain ⟨V, Y, hV₀, hY₀, hV_cont, hY_cont, hV_d, hY_d, hD_z, himp⟩ :=
    schwarzian_ode_on_path hΩ.isOpen hf hdf hz₀ Real.pi_pos.le (fun s _ ↦ hγ_mem s)
      hγ_cont hγ'_cont (fun s _ ↦ hγ_diff s) 1 0 hD₀ hQ₀ hsq₀
  let E : ℝ → ℂ × ℂ := fun s ↦ (V s - 1, (r : ℂ) * Y s)
  let E' : ℝ → ℂ × ℂ :=
    fun s ↦ (γ' s * Y s, (r : ℂ) * (-1 / 2 * γ' s * TauCeti.schwarzian f (γ s) * V s))
  have hE_cont : ContinuousOn E (Icc 0 Real.pi) :=
    (hV_cont.sub continuousOn_const).prodMk (continuousOn_const.mul hY_cont)
  have hE_d : ∀ s ∈ Ico 0 Real.pi, HasDerivWithinAt E (E' s) (Ici s) s := fun s hs ↦ by
    have hs' : s ∈ Icc 0 Real.pi := Ico_subset_Icc_self hs
    exact (((hV_d s hs').sub_const 1).hasDerivWithinAt).prodMk
      (((hY_d s hs').const_mul (r : ℂ)).hasDerivWithinAt)
  have hE₀ : ‖E 0‖ ≤ 0 := by simp [E, hV₀, hY₀]
  have hE_bd : ∀ s ∈ Ico 0 Real.pi, ‖E' s‖ ≤ 1 * ‖E s‖ + (c : ℝ) / 2 := fun s hs ↦ by
    have hs' : s ∈ Icc 0 Real.pi := Ico_subset_Icc_self hs
    have hden : Complex.hyperbolicDensity Ω (γ s) ≤ r⁻¹ :=
      hyperbolicDensity_le_of_ball_subset hΩ hr (hγ_ball s)
    have hS_le : ‖TauCeti.schwarzian f (γ s)‖ ≤ (c : ℝ) * r⁻¹ ^ 2 := by
      calc ‖TauCeti.schwarzian f (γ s)‖
          ≤ (c : ℝ) * Complex.hyperbolicDensity Ω (γ s) ^ 2 :=
            norm_schwarzian_le_of_schwarzianNorm_le hΩ hS_norm (hγ_mem s)
        _ ≤ (c : ℝ) * r⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Complex.hyperbolicDensity_nonneg _ _) hden 2) c.2
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : ‖γ' s * Y s‖ = ‖(E s).2‖ := by
        rw [norm_mul, hγ'_norm s]; dsimp [E]; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
      rw [h1, one_mul]
      exact (norm_snd_le (E s)).trans (le_add_of_nonneg_right (by positivity))
    · have h2 : ‖(r : ℂ) * (-1 / 2 * γ' s * TauCeti.schwarzian f (γ s) * V s)‖ ≤
          (c : ℝ) / 2 * ‖V s‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul, norm_mul, norm_mul,
          hγ'_norm s, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        calc r * (1 / 2 * r * ‖TauCeti.schwarzian f (γ s)‖ * ‖V s‖)
            ≤ r * (1 / 2 * r * ((c : ℝ) * r⁻¹ ^ 2) * ‖V s‖) := by
              gcongr
          _ = (c : ℝ) / 2 * ‖V s‖ := by field_simp [hr.ne']
      have hV_le : ‖V s‖ ≤ 1 + ‖E s‖ := by
        have htri : ‖V s‖ ≤ ‖(1 : ℂ)‖ + ‖V s - 1‖ := norm_le_norm_add_norm_sub' _ _
        have hfst : ‖V s - 1‖ ≤ ‖E s‖ := norm_fst_le (E s)
        linarith [show ‖(1 : ℂ)‖ = 1 by norm_num]
      have hc2_le : (c : ℝ) / 2 ≤ 1 := by linarith
      calc ‖(r : ℂ) * (-1 / 2 * γ' s * TauCeti.schwarzian f (γ s) * V s)‖
          ≤ (c : ℝ) / 2 * (1 + ‖E s‖) :=
            h2.trans (mul_le_mul_of_nonneg_left hV_le (by positivity))
        _ = (c : ℝ) / 2 * ‖E s‖ + (c : ℝ) / 2 := by ring
        _ ≤ 1 * ‖E s‖ + (c : ℝ) / 2 := by gcongr
  have hE_gron := norm_le_gronwallBound_of_norm_deriv_right_le hE_cont hE_d hE₀ hE_bd
  have hE_small : ∀ s ∈ Icc 0 Real.pi, ‖E s‖ ≤ 1 / 50 := fun s hs ↦ by
    have hgron : gronwallBound 0 1 ((c : ℝ) / 2) (s - 0) =
        ((c : ℝ) / 2) * (Real.exp s - 1) := by
      rw [gronwallBound_of_K_ne_0 one_ne_zero]
      simp
    have hexp_s : Real.exp s ≤ Real.exp Real.pi := Real.exp_le_exp.mpr hs.2
    have hexp_pi : Real.exp Real.pi < 81 := by
      have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
      calc Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr hpi4
        _ = Real.exp 1 ^ 4 := by
            rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        _ < (3 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
        _ = 81 := by norm_num
    have h1 := (hE_gron s hs).trans_eq hgron
    have h2 : (c : ℝ) / 2 * (Real.exp s - 1) ≤ (1 / 80000 : ℝ) * 80 := by
      have h0exp : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs.1)
      have hc2 : (c : ℝ) / 2 ≤ 1 / 80000 := by linarith
      have hexp_sub : Real.exp s - 1 ≤ 80 := by linarith
      exact mul_le_mul hc2 hexp_sub h0exp (by norm_num)
    linarith
  have hV_ne : ∀ s ∈ Icc 0 Real.pi, V s ≠ 0 := fun s hs hVs ↦ by
    have hle := (norm_fst_le (E s)).trans (hE_small s hs)
    dsimp [E] at hle
    rw [hVs, zero_sub, norm_neg, norm_one] at hle
    linarith
  obtain ⟨hQt, hsqt⟩ := himp hV_ne t ht
  have hEt := hE_small t ht
  refine ⟨V t, Y t, (norm_fst_le (E t)).trans hEt, ?_, hQt, hsqt, hD_z t ht⟩
  have h2 := (norm_snd_le (E t)).trans hEt
  dsimp [E] at h2
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2

private lemma radial_ode_bound {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hdf : ∀ z ∈ Ω, deriv f z ≠ 0) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ 1 / 40000) (hS_norm : Complex.schwarzianNorm f Ω ≤ (c : ℝ≥0∞))
    {p : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball p (2 * r) \ {p} ⊆ Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {u : ℂ} (hu : ‖u‖ = 1) {V₀ Y₀ : ℂ}
    (hV₀_bd : ‖V₀ - 1‖ ≤ 1 / 50) (hY₀_bd : r * ‖Y₀‖ ≤ 1 / 50)
    (hQ₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      Q (p + (r : ℂ) * u) ≠ 0)
    (hsq₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      deriv f z₀ * deriv f (p + (r : ℂ) * u) * V₀ ^ 2 = Q (p + (r : ℂ) * u) ^ 2)
    (hD₀ :
      let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
      let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
      2 * deriv f (p + (r : ℂ) * u) * Q (p + (r : ℂ) * u) * Y₀ +
        (iteratedDeriv 2 f (p + (r : ℂ) * u) * Q (p + (r : ℂ) * u) -
          2 * α * deriv f (p + (r : ℂ) * u) ^ 2) * V₀ = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
    let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
    let γ : ℝ → ℂ := fun τ ↦ p + (r : ℂ) * (Real.exp (-τ) : ℂ) * u
    ∃ V : ℝ → ℂ,
      (∀ τ ∈ Icc 0 T, ‖V τ - 1‖ ≤ 1 / 5 ∧ Q (γ τ) ≠ 0 ∧
        deriv f z₀ * deriv f (γ τ) * V τ ^ 2 = Q (γ τ) ^ 2) := by
  let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
  let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
  let γ : ℝ → ℂ := fun τ ↦ p + (r : ℂ) * (Real.exp (-τ) : ℂ) * u
  let γ' : ℝ → ℂ := fun τ ↦ -(r : ℂ) * (Real.exp (-τ) : ℂ) * u
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hγ_norm : ∀ τ : ℝ, ‖γ τ - p‖ = r * Real.exp (-τ) := fun τ ↦ by
    dsimp [γ]
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hu, mul_one]
  have hγ_mem : ∀ τ ∈ Icc 0 T, γ τ ∈ ball p (2 * r) \ {p} := fun τ hτ ↦ by
    have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.1)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, hγ_norm τ]
      nlinarith
    · intro h
      have h0 : ‖γ τ - p‖ = 0 := by rw [Set.mem_singleton_iff.mp h, sub_self, norm_zero]
      rw [hγ_norm τ] at h0
      exact (mul_pos hr (Real.exp_pos (-τ))).ne' h0
  have hγ_diff : ∀ τ : ℝ, HasDerivAt γ (γ' τ) τ := fun τ ↦ by
    have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_id' τ).neg.exp
    have hc := (hre.ofReal_comp).const_mul (r : ℂ) |>.mul_const u |>.const_add p
    convert hc using 1
    dsimp [γ']; push_cast; ring
  have hγ'_diff : ∀ τ : ℝ, HasDerivAt γ' (-γ' τ) τ := fun τ ↦ by
    have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_id' τ).neg.exp
    have hc := (hre.ofReal_comp).const_mul (-(r : ℂ)) |>.mul_const u
    convert hc using 1
    dsimp [γ']; push_cast; ring
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun τ ↦ (hγ_diff τ).continuousAt
  have hγ'_cont : Continuous γ' := continuous_iff_continuousAt.mpr fun τ ↦ (hγ'_diff τ).continuousAt
  have hγ0 : γ 0 = p + (r : ℂ) * u := by simp [γ]
  obtain ⟨V, Y, hV₀, hY₀, hV_cont, hY_cont, hV_d, hY_d, _, himp⟩ :=
    schwarzian_ode_on_path hΩ.isOpen hf hdf hz₀ hT (fun τ hτ ↦ hsub (hγ_mem τ hτ))
      hγ_cont hγ'_cont (fun τ _ ↦ hγ_diff τ) V₀ Y₀
      (by simpa [hγ0] using hD₀) (by simpa [hγ0] using hQ₀) (by simpa [hγ0] using hsq₀)
  have hS_rad : ∀ τ ∈ Icc 0 T,
      ‖γ' τ ^ 2 * TauCeti.schwarzian f (γ τ)‖ ≤ (c : ℝ) / (4 * (τ + Real.log 2) ^ 2) := by
    intro τ hτ
    have hmem := hγ_mem τ hτ
    have hden := hyperbolicDensity_le_of_puncturedBall_subset hΩ (by positivity : 0 < 2 * r)
      hsub hmem
    have hS_le := norm_schwarzian_le_of_schwarzianNorm_le hΩ hS_norm (hsub hmem)
    have hden_nn : 0 ≤ Complex.hyperbolicDensity Ω (γ τ) := Complex.hyperbolicDensity_nonneg _ _
    have hden_sq :
        Complex.hyperbolicDensity Ω (γ τ) ^ 2 ≤
          (2 * ‖γ τ - p‖ * Real.log (2 * r / ‖γ τ - p‖))⁻¹ ^ 2 :=
      pow_le_pow_left₀ hden_nn hden 2
    have hlog_eq : Real.log (2 * r / ‖γ τ - p‖) = τ + Real.log 2 := by
      rw [hγ_norm τ,
        show 2 * r / (r * Real.exp (-τ)) = 2 * Real.exp τ by
          rw [Real.exp_neg]; field_simp [hr.ne'],
        Real.log_mul two_ne_zero (Real.exp_pos τ).ne', Real.log_exp]
      ring
    have hlog_pos : 0 < τ + Real.log 2 := by linarith [hτ.1, hlog2]
    have hγ'_norm_τ : ‖γ' τ‖ = r * Real.exp (-τ) := by
      dsimp [γ']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one]
    rw [norm_mul, norm_pow, hγ'_norm_τ]
    calc (r * Real.exp (-τ)) ^ 2 * ‖TauCeti.schwarzian f (γ τ)‖
        ≤ (r * Real.exp (-τ)) ^ 2 * ((c : ℝ) * Complex.hyperbolicDensity Ω (γ τ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)
      _ ≤ (r * Real.exp (-τ)) ^ 2 *
            ((c : ℝ) * (2 * ‖γ τ - p‖ * Real.log (2 * r / ‖γ τ - p‖))⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_sq c.2) (sq_nonneg _)
      _ = (c : ℝ) / (4 * (τ + Real.log 2) ^ 2) := by
          rw [hlog_eq, hγ_norm τ]
          field_simp [hr.ne', (Real.exp_pos (-τ)).ne', hlog_pos.ne']
          ring
  let w : ℝ → ℂ := fun τ ↦ γ' τ * Y τ
  let q : ℝ → ℂ := fun τ ↦ V τ + w τ
  let q' : ℝ → ℂ := fun τ ↦ -1 / 2 * γ' τ ^ 2 * TauCeti.schwarzian f (γ τ) * V τ
  have hq_d : ∀ τ ∈ Icc 0 T, HasDerivAt q (q' τ) τ := fun τ hτ ↦ by
    have hw_d : HasDerivAt w (-γ' τ * Y τ + γ' τ * (-1 / 2 * γ' τ *
        TauCeti.schwarzian f (γ τ) * V τ)) τ := (hγ'_diff τ).mul (hY_d τ hτ)
    convert (hV_d τ hτ).add hw_d using 1
    dsimp [q']; ring
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    hV_cont.add (hγ'_cont.continuousOn.mul hY_cont)
  have hq'_cont : ContinuousOn q' (Icc 0 T) := by
    have hS_diff := schwarzian_differentiableOn hΩ.isOpen hf hdf
    have hS_cont : ContinuousOn (fun τ ↦ TauCeti.schwarzian f (γ τ)) (Icc 0 T) :=
      hS_diff.continuousOn.comp hγ_cont.continuousOn fun τ hτ ↦ hsub (hγ_mem τ hτ)
    exact (((continuousOn_const.mul (hγ'_cont.continuousOn.pow 2)).mul hS_cont).mul hV_cont)
  have hV_bd : ∀ τ ∈ Icc 0 T, ‖V τ - 1‖ ≤ 1 / 5 := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {τ ∈ Icc 0 T | 1 / 5 ≤ ‖V τ - 1‖}
    have hB_ne : B.Nonempty := by
      obtain ⟨τ, hτ, hlt⟩ := hnot
      exact ⟨τ, hτ, hlt.le⟩
    have hB_closed : IsClosed B := by
      have hcont_sub : ContinuousOn (fun τ ↦ ‖V τ - 1‖) (Icc 0 T) :=
        (hV_cont.sub continuousOn_const).norm
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1.1⟩
    let τ₀ : ℝ := sInf B
    have hτ₀_mem : τ₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have hτ₀_Icc : τ₀ ∈ Icc 0 T := hτ₀_mem.1
    have hτ₀_ge : 1 / 5 ≤ ‖V τ₀ - 1‖ := hτ₀_mem.2
    have hτ₀_pos : 0 < τ₀ := by
      refine lt_of_le_of_ne hτ₀_Icc.1 (fun h0 ↦ ?_)
      rw [← h0, hV₀] at hτ₀_ge
      linarith
    have hV_le_τ₀ : ∀ s ∈ Icc 0 τ₀, ‖V s - 1‖ ≤ 1 / 5 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hsub_cont : ContinuousOn (fun x ↦ ‖V x - 1‖) (Icc 0 T) :=
          (hV_cont.sub continuousOn_const).norm
        have hcont_τ₀ : ContinuousWithinAt (fun x ↦ ‖V x - 1‖) (Iio τ₀) τ₀ :=
          (hsub_cont τ₀ hτ₀_Icc).mono_of_mem_nhdsWithin
            (mem_of_superset (Ioo_mem_nhdsLT hτ₀_pos) fun x hx ↦
              ⟨hx.1.le, hx.2.le.trans hτ₀_Icc.2⟩)
        have hlt_nhds : ∀ᶠ x in 𝓝[<] τ₀, ‖V x - 1‖ ≤ 1 / 5 := by
          filter_upwards [Ioo_mem_nhdsLT hτ₀_pos] with x hx
          by_contra hge
          push Not at hge
          have hxB : x ∈ B := ⟨⟨hx.1.le, hx.2.le.trans hτ₀_Icc.2⟩, hge.le⟩
          linarith [hx.2, csInf_le hB_bdd hxB]
        exact le_of_tendsto hcont_τ₀ hlt_nhds
      · by_contra hge
        push Not at hge
        have hsB : s ∈ B := ⟨⟨hs.1, hlt.le.trans hτ₀_Icc.2⟩, hge.le⟩
        linarith [csInf_le hB_bdd hsB]
    have hV_norm_le : ∀ s ∈ Icc 0 τ₀, ‖V s‖ ≤ 6 / 5 := fun s hs ↦ by
      have htri : ‖V s‖ ≤ ‖(1 : ℂ)‖ + ‖V s - 1‖ := norm_le_norm_add_norm_sub' _ _
      linarith [hV_le_τ₀ s hs, show ‖(1 : ℂ)‖ = 1 by norm_num]
    have hq_le : ∀ s ∈ Icc 0 τ₀, ‖q s - 1‖ ≤ 1 / 10 := fun s hs ↦ by
      have hdiff_s : q s - q 0 = ∫ t in (0 : ℝ)..s, q' t := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
        · intro t ht
          rw [uIcc_of_le hs.1] at ht
          exact hq_d t ⟨ht.1, ht.2.trans (hs.2.trans hτ₀_Icc.2)⟩
        · exact (hq'_cont.mono (Icc_subset_Icc_right
            (hs.2.trans hτ₀_Icc.2))).intervalIntegrable_of_Icc hs.1
      have hlog_int : ∫ t in (0 : ℝ)..s, (t + Real.log 2)⁻¹ ^ 2 =
          (Real.log 2)⁻¹ - (s + Real.log 2)⁻¹ := by
        let F : ℝ → ℝ := fun t ↦ -(t + Real.log 2)⁻¹
        have hFd : ∀ t ∈ uIcc 0 s, HasDerivAt F ((t + Real.log 2)⁻¹ ^ 2) t := fun t ht ↦ by
          rw [uIcc_of_le hs.1, mem_Icc] at ht
          have hpos : t + Real.log 2 ≠ 0 := by linarith [ht.1, hlog2]
          have hadd : HasDerivAt (fun x ↦ x + Real.log 2) 1 t := (hasDerivAt_id' t).add_const _
          convert (hadd.inv hpos).neg using 1
          field_simp [hpos]
        have hFc : ContinuousOn (fun t : ℝ ↦ (t + Real.log 2)⁻¹ ^ 2) (uIcc 0 s) := by
          intro t ht
          rw [uIcc_of_le hs.1, mem_Icc] at ht
          have hpos : t + Real.log 2 ≠ 0 := by linarith [ht.1, hlog2]
          exact (((continuousAt_id.add continuousAt_const).inv₀ hpos).pow 2).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hFc.intervalIntegrable]
        dsimp [F]; ring
      have hbd_int : ∀ t ∈ Icc 0 s,
          ‖q' t‖ ≤ (3 * (c : ℝ) / 20) * (t + Real.log 2)⁻¹ ^ 2 := fun t ht ↦ by
        have ht_Icc : t ∈ Icc 0 τ₀ := ⟨ht.1, ht.2.trans hs.2⟩
        have ht_T : t ∈ Icc 0 T := ⟨ht.1, ht_Icc.2.trans hτ₀_Icc.2⟩
        have hS_t := hS_rad t ht_T
        have hV_t := hV_norm_le t ht_Icc
        dsimp [q']
        rw [show (-1 / 2 : ℂ) * γ' t ^ 2 * TauCeti.schwarzian f (γ t) * V t =
            (-1 / 2 : ℂ) * (γ' t ^ 2 * TauCeti.schwarzian f (γ t)) * V t by ring,
          norm_mul, norm_mul, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        calc 1 / 2 * ‖γ' t ^ 2 * TauCeti.schwarzian f (γ t)‖ * ‖V t‖
            ≤ 1 / 2 * ((c : ℝ) / (4 * (t + Real.log 2) ^ 2)) * (6 / 5) := by
              gcongr
          _ = (3 * (c : ℝ) / 20) * (t + Real.log 2)⁻¹ ^ 2 := by
              have hpos : t + Real.log 2 ≠ 0 := by linarith [ht.1, hlog2]
              field_simp [hpos]; ring
      have hint_mono :
          ∫ t in (0 : ℝ)..s, ‖q' t‖ ≤
            ∫ t in (0 : ℝ)..s, (3 * (c : ℝ) / 20) * (t + Real.log 2)⁻¹ ^ 2 := by
        refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ hbd_int
        · exact (hq'_cont.norm.mono (Icc_subset_Icc_right
            (hs.2.trans hτ₀_Icc.2))).intervalIntegrable_of_Icc hs.1
        · have hcont_rhs :
              ContinuousOn (fun t : ℝ ↦ (3 * (c : ℝ) / 20) * (t + Real.log 2)⁻¹ ^ 2)
                (uIcc 0 s) := by
            rw [uIcc_of_le hs.1]
            exact continuousOn_const.mul
              (((continuousOn_id.add continuousOn_const).inv₀
                fun x hx ↦ by dsimp at *; linarith [hx.1, hlog2]).pow 2)
          exact hcont_rhs.intervalIntegrable
      have hnorm_diff : ‖q s - q 0‖ ≤ 1 / 50 := by
        rw [hdiff_s]
        calc ‖∫ t in (0 : ℝ)..s, q' t‖
            ≤ ∫ t in (0 : ℝ)..s, ‖q' t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ t in (0 : ℝ)..s, (3 * (c : ℝ) / 20) * (t + Real.log 2)⁻¹ ^ 2 := hint_mono
          _ = (3 * (c : ℝ) / 20) * ∫ t in (0 : ℝ)..s, (t + Real.log 2)⁻¹ ^ 2 :=
              intervalIntegral.integral_const_mul _ _
          _ = (3 * (c : ℝ) / 20) * ((Real.log 2)⁻¹ - (s + Real.log 2)⁻¹) := by rw [hlog_int]
          _ ≤ (3 * (c : ℝ) / 20) * 2 := by
              have hinv_le : (Real.log 2)⁻¹ - (s + Real.log 2)⁻¹ ≤ 2 := by
                have h1 : (Real.log 2)⁻¹ < 2 := by
                  rw [inv_lt_comm₀ (by linarith [hlog2]) zero_lt_two]
                  linarith [hlog2]
                have h2 : 0 ≤ (s + Real.log 2)⁻¹ :=
                  inv_nonneg.mpr (by linarith [hs.1, hlog2])
                linarith
              gcongr
          _ ≤ 1 / 50 := by linarith
      have hq0_bd : ‖q 0 - 1‖ ≤ 2 / 50 := by
        have hw0_bd : ‖w 0‖ ≤ 1 / 50 := by
          dsimp [w]
          rw [norm_mul, show γ' 0 = -(r : ℂ) * u by simp [γ'], norm_mul, norm_neg,
            Complex.norm_real, Real.norm_of_nonneg hr.le, hu, mul_one, hY₀]
          exact hY₀_bd
        have htri : ‖q 0 - 1‖ ≤ ‖V 0 - 1‖ + ‖w 0‖ := by
          calc ‖V 0 + w 0 - 1‖ = ‖(V 0 - 1) + w 0‖ := by ring_nf
            _ ≤ ‖V 0 - 1‖ + ‖w 0‖ := norm_add_le _ _
        linarith [hV₀.symm ▸ hV₀_bd]
      have htri : ‖q s - 1‖ ≤ ‖q s - q 0‖ + ‖q 0 - 1‖ := by
        calc ‖q s - 1‖ = ‖(q s - q 0) + (q 0 - 1)‖ := by ring_nf
          _ ≤ ‖q s - q 0‖ + ‖q 0 - 1‖ := norm_add_le _ _
      linarith
    let m : ℝ → ℂ := fun s ↦ (Real.exp s : ℂ) * (V s - 1)
    let m' : ℝ → ℂ := fun s ↦ (Real.exp s : ℂ) * (q s - 1)
    have hm_d : ∀ s ∈ Icc 0 τ₀, HasDerivAt m (m' s) s := fun s hs ↦ by
      have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ₀_Icc.2⟩
      have hexp_d : HasDerivAt (fun x : ℝ ↦ (Real.exp x : ℂ)) (Real.exp s : ℂ) s :=
        (Real.hasDerivAt_exp s).ofReal_comp
      convert hexp_d.mul ((hV_d s hs_T).sub_const 1) using 1
      dsimp [m', q, w]; ring
    have hm'_cont : ContinuousOn m' (Icc 0 τ₀) := by
      have hq_sub : ContinuousOn (fun s ↦ q s - 1) (Icc 0 τ₀) :=
        (hq_cont.mono (Icc_subset_Icc_right hτ₀_Icc.2)).sub continuousOn_const
      exact ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul hq_sub)
    have hm_diff : m τ₀ - m 0 = ∫ s in (0 : ℝ)..τ₀, m' s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro s hs
        rw [uIcc_of_le hτ₀_Icc.1] at hs
        exact hm_d s hs
      · exact hm'_cont.intervalIntegrable_of_Icc hτ₀_Icc.1
    have hm'_bd : ∀ s ∈ Icc 0 τ₀, ‖m' s‖ ≤ (1 / 10 : ℝ) * Real.exp s := fun s hs ↦ by
      dsimp [m']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hq_le s hs) (Real.exp_pos s).le
    have hm_int_bd : ‖m τ₀ - m 0‖ ≤ (1 / 10 : ℝ) * (Real.exp τ₀ - 1) := by
      rw [hm_diff]
      calc ‖∫ s in (0 : ℝ)..τ₀, m' s‖
          ≤ ∫ s in (0 : ℝ)..τ₀, ‖m' s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ₀_Icc.1
        _ ≤ ∫ s in (0 : ℝ)..τ₀, (1 / 10 : ℝ) * Real.exp s := by
            refine intervalIntegral.integral_mono_on hτ₀_Icc.1
              (hm'_cont.norm.intervalIntegrable_of_Icc hτ₀_Icc.1) ?_ hm'_bd
            exact (continuousOn_const.mul Real.continuous_exp.continuousOn).intervalIntegrable
        _ = (1 / 10 : ℝ) * ∫ s in (0 : ℝ)..τ₀, Real.exp s :=
            intervalIntegral.integral_const_mul _ _
        _ = (1 / 10 : ℝ) * (Real.exp τ₀ - 1) := by rw [integral_exp, Real.exp_zero]
    have hm_tau0 : Real.exp τ₀ * ‖V τ₀ - 1‖ ≤ 1 / 50 + (1 / 10) * (Real.exp τ₀ - 1) := by
      have hm0_bd : ‖m 0‖ ≤ 1 / 50 := by
        simpa [m, Real.exp_zero, hV₀] using hV₀_bd
      have htri : ‖m τ₀‖ ≤ ‖m 0‖ + ‖m τ₀ - m 0‖ := norm_le_norm_add_norm_sub' _ _
      have hlhs : ‖m τ₀‖ = Real.exp τ₀ * ‖V τ₀ - 1‖ := by
        dsimp [m]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos τ₀).le]
      linarith
    have hlt_tau0 : 1 / 50 + (1 / 10) * (Real.exp τ₀ - 1) < (1 / 10) * Real.exp τ₀ := by linarith
    have h_absurd : ‖V τ₀ - 1‖ < 1 / 10 := by
      have hexp_pos := Real.exp_pos τ₀
      nlinarith
    linarith
  refine ⟨V, fun τ hτ ↦ ?_⟩
  have hV_ne : ∀ s ∈ Icc 0 T, V s ≠ 0 := fun s hs hVs ↦ by
    have hle := hV_bd s hs
    rw [hVs, zero_sub, norm_neg, norm_one] at hle
    linarith
  obtain ⟨hQ, hsq⟩ := himp hV_ne τ hτ
  exact ⟨hV_bd τ hτ, hQ, hsq⟩

private lemma residue_eq_zero_of_small_schwarzianNorm {S : Finset ℂ} (hS : 2 ≤ S.card)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (S : Set ℂ)ᶜ)
    (hdf : ∀ z ∈ (S : Set ℂ)ᶜ, deriv f z ≠ 0) {c : ℝ≥0} (hc : (c : ℝ) ≤ 1 / 40000)
    (hS_norm : Complex.schwarzianNorm f (S : Set ℂ)ᶜ ≤ (c : ℝ≥0∞)) :
    ∀ z ∈ (S : Set ℂ)ᶜ, TauCeti.schwarzian f z = 0 := by
  let Ω : Set ℂ := (S : Set ℂ)ᶜ
  have hΩ : Complex.IsHyperbolicDomain Ω := isHyperbolicDomain_compl_finset hS
  obtain ⟨a, hg_eq, _, _⟩ := schwarzian_eq_sum_div_sub_of_norm_le hS hf hdf hS_norm
  obtain ⟨δ, _, hδ_pos, _, _, hδ_sub, _⟩ := exists_sep_radius_finset hS
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ_pos
  have hsub_ball : ∀ p ∈ S, ball p (2 * r) \ {p} ⊆ Ω := fun p hp ↦ by
    rw [show 2 * r = δ by dsimp [r]; ring]
    exact hδ_sub p hp
  have ha_zero : ∀ p ∈ S, a p = 0 := by
    intro p hp
    let z₀ : ℂ := p + (r : ℂ)
    have hz₀ : z₀ ∈ Ω := by
      refine hsub_ball p hp ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm]; simp [z₀, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
      · intro h; have : (r : ℂ) = 0 := add_eq_left.mp h
        exact hr.ne' (Complex.ofReal_eq_zero.mp this)
    let α : ℂ := (1 / 2 : ℂ) * (iteratedDeriv 2 f z₀ / deriv f z₀)
    let Q : ℂ → ℂ := fun w ↦ deriv f z₀ + α * (f w - f z₀)
    let M : ℂ → ℂ := fun w ↦ (w - f z₀) / (deriv f z₀ + α * (w - f z₀))
    let g : ℂ → ℂ := M ∘ f
    have hcircle_unit : ∀ u : ℂ, ‖u‖ = 1 →
        ∃ V₀ Y₀ : ℂ, ‖V₀ - 1‖ ≤ 1 / 50 ∧ r * ‖Y₀‖ ≤ 1 / 50 ∧
          Q (p + (r : ℂ) * u) ≠ 0 ∧
          deriv f z₀ * deriv f (p + (r : ℂ) * u) * V₀ ^ 2 = Q (p + (r : ℂ) * u) ^ 2 ∧
          2 * deriv f (p + (r : ℂ) * u) * Q (p + (r : ℂ) * u) * Y₀ +
            (iteratedDeriv 2 f (p + (r : ℂ) * u) * Q (p + (r : ℂ) * u) -
              2 * α * deriv f (p + (r : ℂ) * u) ^ 2) * V₀ = 0 := by
      intro u hu
      have hu_eq : u = Complex.exp ((Complex.arg u : ℝ) * Complex.I) := by
        simpa [hu] using (Complex.norm_mul_exp_arg_mul_I u).symm
      by_cases harg : 0 ≤ Complex.arg u
      · have ht : Complex.arg u ∈ Icc 0 Real.pi := ⟨harg, Complex.arg_le_pi u⟩
        obtain ⟨V₀, Y₀, h1, h2, h3, h4, h5⟩ :=
          circle_ode_bound hΩ hf hdf hc hS_norm hr (hsub_ball p hp) (Or.inl rfl)
            (Complex.arg u) ht
        rw [one_mul] at h3 h4 h5
        simp only [← hu_eq] at h3 h4 h5
        exact ⟨V₀, Y₀, h1, h2, h3, h4, h5⟩
      · have harg' : 0 ≤ -Complex.arg u := by linarith
        have ht : -Complex.arg u ∈ Icc 0 Real.pi :=
          ⟨harg', by linarith [Complex.neg_pi_lt_arg u]⟩
        obtain ⟨V₀, Y₀, h1, h2, h3, h4, h5⟩ :=
          circle_ode_bound hΩ hf hdf hc hS_norm hr (hsub_ball p hp) (Or.inr rfl)
            (-Complex.arg u) ht
        rw [show (-1 * -Complex.arg u : ℝ) = Complex.arg u by ring] at h3 h4 h5
        simp only [← hu_eq] at h3 h4 h5
        exact ⟨V₀, Y₀, h1, h2, h3, h4, h5⟩
    have hQ_sphere : ∀ w ∈ sphere p r, Q w ≠ 0 := fun w hw ↦ by
      have hw_norm : ‖w - p‖ = r := mem_sphere_iff_norm.mp hw
      let u : ℂ := (w - p) / (r : ℂ)
      have hu : ‖u‖ = 1 := by
        rw [norm_div, hw_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
      have hw_eq : p + (r : ℂ) * u = w := by
        dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring
      obtain ⟨_, _, _, _, hQ, _, _⟩ := hcircle_unit u hu
      rwa [hw_eq] at hQ
    have hg_sphere_cont : ContinuousOn g (sphere p r) := fun w hw ↦ by
      have hwΩ : w ∈ Ω := by
        refine hsub_ball p hp ⟨?_, ?_⟩
        · rw [mem_ball_iff_norm, mem_sphere_iff_norm.mp hw]; linarith
        · intro h
          have h0 := mem_sphere_iff_norm.mp hw
          rw [Set.mem_singleton_iff.mp h, sub_self, norm_zero] at h0
          linarith
      have hf_c : ContinuousAt f w := (hf.differentiableAt (hΩ.isOpen.mem_nhds hwΩ)).continuousAt
      have hQ_c : ContinuousAt Q w := (continuousAt_const.add (continuousAt_const.mul
        (hf_c.sub continuousAt_const)))
      exact ((hf_c.sub continuousAt_const).div hQ_c (hQ_sphere w hw)).continuousWithinAt
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere p r).bddAbove_image hg_sphere_cont.norm
    have hradial_z : ∀ z ∈ ball p r \ {p},
        Q z ≠ 0 ∧ 25 / 36 ≤ ‖deriv g z‖ ∧ ‖g z‖ ≤ max M₀ 0 + (25 / 16 : ℝ) * r := by
      intro z hz
      have hzp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
      have hzr : ‖z - p‖ < r := mem_ball_iff_norm.mp hz.1
      let u : ℂ := (z - p) / (‖z - p‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp.le, div_self hzp.ne']
      let T : ℝ := Real.log (r / ‖z - p‖)
      have hT : 0 < T := Real.log_pos ((one_lt_div hzp).mpr hzr)
      obtain ⟨V₀, Y₀, hV₀, hY₀, hQ₀, hsq₀, hD₀⟩ := hcircle_unit u hu
      obtain ⟨V, hV⟩ :=
        radial_ode_bound hΩ hf hdf hc hS_norm hr (hsub_ball p hp) hz₀ hu hV₀ hY₀
          hQ₀ hsq₀ hD₀ hT.le
      let γ : ℝ → ℂ := fun τ ↦ p + (r : ℂ) * (Real.exp (-τ) : ℂ) * u
      let γ' : ℝ → ℂ := fun τ ↦ -(r : ℂ) * (Real.exp (-τ) : ℂ) * u
      have hγ_T : γ T = z := by
        dsimp [γ, T, u]
        rw [Real.exp_neg, Real.exp_log (div_pos hr hzp), inv_div]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hzp.ne']
        ring
      have hg_deriv_τ : ∀ τ ∈ Icc 0 T,
          Q (γ τ) ≠ 0 ∧
          HasDerivAt g (deriv f z₀ * deriv f (γ τ) / Q (γ τ) ^ 2) (γ τ) ∧
          deriv g (γ τ) = (V τ ^ 2)⁻¹ := by
        intro τ hτ
        obtain ⟨hV_bd, hQτ, hsqτ⟩ := hV τ hτ
        have hγτ_mem : γ τ ∈ Ω := by
          refine hsub_ball p hp ⟨?_, ?_⟩
          · rw [mem_ball_iff_norm]
            dsimp [γ]
            rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              hu, mul_one]
            nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.1)]
          · intro h
            have h0 : ‖γ τ - p‖ = 0 := by rw [Set.mem_singleton_iff.mp h, sub_self, norm_zero]
            dsimp [γ] at h0
            rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              hu, mul_one] at h0
            exact (mul_pos hr (Real.exp_pos (-τ))).ne' h0
        have hf_d : HasDerivAt f (deriv f (γ τ)) (γ τ) :=
          (hf.differentiableAt (hΩ.isOpen.mem_nhds hγτ_mem)).hasDerivAt
        have hQ_d : HasDerivAt Q (α * deriv f (γ τ)) (γ τ) := by
          dsimp [Q]; exact ((hf_d.sub_const _).const_mul α).const_add _
        have hg_d : HasDerivAt g (deriv f z₀ * deriv f (γ τ) / Q (γ τ) ^ 2) (γ τ) := by
          have hg_eq_fun : g = (fun x ↦ f x - f z₀) / Q := by ext w; rfl
          have hdiv := (hf_d.sub_const (f z₀)).div hQ_d hQτ
          rw [hg_eq_fun]
          convert hdiv using 1
          dsimp [Q]; ring
        have hVne : V τ ≠ 0 := fun h0 ↦ by
          rw [h0, zero_sub, norm_neg, norm_one] at hV_bd; linarith
        refine ⟨hQτ, hg_d, ?_⟩
        rw [hg_d.deriv]
        have hsqτ' : deriv f z₀ * deriv f (γ τ) * V τ ^ 2 = Q (γ τ) ^ 2 := hsqτ
        rw [← hsqτ']
        field_simp [hdf z₀ hz₀, hdf (γ τ) hγτ_mem, hVne]
      obtain ⟨hQz, hg_dz, hderiv_T⟩ := hg_deriv_τ T ⟨hT.le, le_rfl⟩
      rw [hγ_T] at hQz hderiv_T
      have hV_norm_T : 4 / 5 ≤ ‖V T‖ ∧ ‖V T‖ ≤ 6 / 5 := by
        have hbd := (hV T ⟨hT.le, le_rfl⟩).1
        have h1 : ‖(1 : ℂ)‖ - ‖V T‖ ≤ ‖1 - V T‖ := norm_sub_norm_le 1 (V T)
        have h2 : ‖V T‖ ≤ ‖(1 : ℂ)‖ + ‖V T - 1‖ := norm_le_norm_add_norm_sub' _ _
        rw [norm_sub_rev] at h1
        rw [norm_one] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hderiv_lb : 25 / 36 ≤ ‖deriv g z‖ := by
        rw [hderiv_T, norm_inv, norm_pow]
        have hsq : ‖V T‖ ^ 2 ≤ (6 / 5 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hV_norm_T.2 2
        have hV45 : 0 < ‖V T‖ ^ 2 := by nlinarith [hV_norm_T.1]
        calc (25 / 36 : ℝ) = ((6 / 5 : ℝ) ^ 2)⁻¹ := by norm_num
          _ ≤ (‖V T‖ ^ 2)⁻¹ := inv_anti₀ hV45 hsq
      have hcomp_d : ∀ τ ∈ Icc 0 T,
          HasDerivAt (fun s ↦ g (γ s)) (deriv g (γ τ) * γ' τ) τ := fun τ hτ ↦ by
        have hγ_d : HasDerivAt γ (γ' τ) τ := by
          have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
            simpa using (hasDerivAt_id' τ).neg.exp
          have hc := (hre.ofReal_comp).const_mul (r : ℂ) |>.mul_const u |>.const_add p
          convert hc using 1
          dsimp [γ']; push_cast; ring
        have hdg := (hg_deriv_τ τ hτ).2.1
        rw [← hdg.deriv] at hdg
        convert (hdg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ hγ_d using 1
        · rfl
        · simp [smul_eq_mul, mul_comm]
      have hcomp_cont : ContinuousOn (fun τ ↦ deriv g (γ τ) * γ' τ) (Icc 0 T) := fun τ hτ ↦ by
        have hg_an : ContinuousAt (deriv g) (γ τ) := by
          have hmem : ∀ᶠ w in 𝓝 (γ τ), w ∈ Ω := hΩ.isOpen.mem_nhds (by
            refine hsub_ball p hp ⟨?_, ?_⟩
            · rw [mem_ball_iff_norm]; dsimp [γ]
              rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.le, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one]
              nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.1)]
            · intro h
              have h0 : ‖γ τ - p‖ = 0 := by rw [Set.mem_singleton_iff.mp h, sub_self, norm_zero]
              dsimp [γ] at h0
              rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.le, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one] at h0
              exact (mul_pos hr (Real.exp_pos (-τ))).ne' h0)
          have hQ_ne_nhds : ∀ᶠ w in 𝓝 (γ τ), Q w ≠ 0 := by
            have hQc : ContinuousAt Q (γ τ) := by
              have hfc : ContinuousAt f (γ τ) :=
                (hf.differentiableAt hmem).continuousAt
              exact continuousAt_const.add (continuousAt_const.mul (hfc.sub continuousAt_const))
            exact hQc.eventually_ne (hg_deriv_τ τ hτ).1
          have hg_d_on : ∀ᶠ w in 𝓝 (γ τ), DifferentiableAt ℂ g w := by
            filter_upwards [hmem, hQ_ne_nhds] with w hwΩ hwQ
            have hfw := (hf.differentiableAt (hΩ.isOpen.mem_nhds hwΩ)).hasDerivAt
            have hQw : HasDerivAt Q (α * deriv f w) w := by
              dsimp [Q]; exact ((hfw.sub_const _).const_mul α).const_add _
            exact ((hfw.sub_const (f z₀)).div hQw hwQ).differentiableAt
          obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg_d_on
          have hg_diff_ball : DifferentiableOn ℂ g (ball (γ τ) ε) :=
            fun w hw ↦ (hball w hw).differentiableWithinAt
          exact ((hg_diff_ball.analyticOnNhd isOpen_ball
            (γ τ) (mem_ball_self hε)).deriv).continuousAt
        have hγc : ContinuousAt γ τ := by dsimp [γ]; fun_prop
        have hγ'c : ContinuousAt γ' τ := by dsimp [γ']; fun_prop
        exact ((hg_an.comp hγc).mul hγ'c).continuousWithinAt
      have hg_diff_int : g z - g (p + (r : ℂ) * u) = ∫ τ in (0 : ℝ)..T, deriv g (γ τ) * γ' τ := by
        rw [← hγ_T, show p + (r : ℂ) * u = γ 0 by simp [γ]]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hcomp_d τ (by rwa [uIcc_of_le hT.le] at hτ))
          (hcomp_cont.intervalIntegrable_of_Icc hT.le)).symm
      have hintegrand_le : ∀ τ ∈ Icc 0 T,
          ‖deriv g (γ τ) * γ' τ‖ ≤ (25 / 16 : ℝ) * r * Real.exp (-τ) := fun τ hτ ↦ by
        have hV_lb : 4 / 5 ≤ ‖V τ‖ := by
          have hbd := (hV τ hτ).1
          have h1 : ‖(1 : ℂ)‖ - ‖V τ‖ ≤ ‖1 - V τ‖ := norm_sub_norm_le 1 (V τ)
          rw [norm_sub_rev, norm_one] at h1
          linarith
        have hdg_le : ‖deriv g (γ τ)‖ ≤ 25 / 16 := by
          rw [(hg_deriv_τ τ hτ).2.2, norm_inv, norm_pow]
          have hsq : (4 / 5 : ℝ) ^ 2 ≤ ‖V τ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hV_lb 2
          calc (‖V τ‖ ^ 2)⁻¹ ≤ ((4 / 5 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) hsq
            _ = 25 / 16 := by norm_num
        have hγ'_norm : ‖γ' τ‖ = r * Real.exp (-τ) := by
          dsimp [γ']
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one]
        rw [norm_mul, hγ'_norm]
        calc ‖deriv g (γ τ)‖ * (r * Real.exp (-τ))
            ≤ (25 / 16 : ℝ) * (r * Real.exp (-τ)) := by gcongr
          _ = (25 / 16 : ℝ) * r * Real.exp (-τ) := by ring
      have hdiff_bd : ‖g z - g (p + (r : ℂ) * u)‖ ≤ (25 / 16 : ℝ) * r := by
        rw [hg_diff_int]
        have hint_exp :
            ∫ τ in (0 : ℝ)..T, Real.exp (-τ) = 1 - Real.exp (-T) := by
          have hFd : ∀ τ ∈ uIcc 0 T, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-τ)) τ :=
            fun τ _ ↦ by
              convert ((hasDerivAt_id' τ).neg.exp).neg using 1
              dsimp; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
            ((Real.continuous_exp.comp continuous_neg).continuousOn.intervalIntegrable)]
          simp only [neg_zero, Real.exp_zero]
          ring
        calc ‖∫ τ in (0 : ℝ)..T, deriv g (γ τ) * γ' τ‖
            ≤ ∫ τ in (0 : ℝ)..T, ‖deriv g (γ τ) * γ' τ‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT.le
          _ ≤ ∫ τ in (0 : ℝ)..T, (25 / 16 : ℝ) * r * Real.exp (-τ) := by
              refine intervalIntegral.integral_mono_on hT.le
                (hcomp_cont.norm.intervalIntegrable_of_Icc hT.le) ?_ hintegrand_le
              exact (continuousOn_const.mul
                (Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable
          _ = (25 / 16 : ℝ) * r * ∫ τ in (0 : ℝ)..T, Real.exp (-τ) :=
              intervalIntegral.integral_const_mul _ _
          _ = (25 / 16 : ℝ) * r * (1 - Real.exp (-T)) := by rw [hint_exp]
          _ ≤ (25 / 16 : ℝ) * r * 1 := by
              gcongr
              linarith [Real.exp_pos (-T)]
          _ = (25 / 16 : ℝ) * r := mul_one _
      have hM_u : ‖g (p + (r : ℂ) * u)‖ ≤ max M₀ 0 := by
        have hmem_sp : p + (r : ℂ) * u ∈ sphere p r := by
          rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le, hu, mul_one]
        exact (hM₀ ⟨p + (r : ℂ) * u, hmem_sp, rfl⟩).trans (le_max_left _ _)
      have htri : ‖g z‖ ≤ ‖g (p + (r : ℂ) * u)‖ + ‖g z - g (p + (r : ℂ) * u)‖ := by
        calc ‖g z‖ = ‖g (p + (r : ℂ) * u) + (g z - g (p + (r : ℂ) * u))‖ := by ring_nf
          _ ≤ ‖g (p + (r : ℂ) * u)‖ + ‖g z - g (p + (r : ℂ) * u)‖ := norm_add_le _ _
      exact ⟨hQz, hderiv_lb, by linarith⟩
    have hg_diff : DifferentiableOn ℂ g (ball p r \ {p}) := fun z hz ↦ by
      have hzΩ : z ∈ Ω := hsub_ball p hp ⟨mem_ball_iff_norm.mpr
        (by linarith [mem_ball_iff_norm.mp hz.1]), hz.2⟩
      have hfw := (hf.differentiableAt (hΩ.isOpen.mem_nhds hzΩ)).hasDerivAt
      have hQw : HasDerivAt Q (α * deriv f z) z := by
        dsimp [Q]; exact ((hfw.sub_const _).const_mul α).const_add _
      exact ((hfw.sub_const (f z₀)).div hQw
        (hradial_z z hz).1).differentiableAt.differentiableWithinAt
    have hg_bdd : BddAbove (norm ∘ g '' (ball p r \ {p})) := by
      refine ⟨max M₀ 0 + (25 / 16 : ℝ) * r, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hradial_z z hz).2.2
    let g_ext : ℂ → ℂ := Function.update g p (limUnder (𝓝[≠] p) g)
    have hg_ext_diff : DifferentiableOn ℂ g_ext (ball p r) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds p hr) hg_diff hg_bdd
    have hg_ext_deriv : ∀ z ∈ ball p r \ {p}, deriv g_ext z = deriv g z := fun z hz ↦ by
      have hopen : IsOpen (ball p r \ {p}) := isOpen_ball.sdiff isClosed_singleton
      have hagree : g_ext =ᶠ[𝓝 z] g := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact Function.update_of_ne hw.2 _ _
      exact hagree.deriv.eq_of_nhds
    have hderiv_nz : ∀ z ∈ ball p r, deriv g_ext z ≠ 0 := fun z hz ↦ by
      rcases eq_or_ne z p with rfl | hzp
      · have hd_cont : ContinuousAt (deriv g_ext) z :=
          ((hg_ext_diff.analyticOnNhd isOpen_ball z hz).deriv).continuousAt
        have hbd : ∀ᶠ w in 𝓝[≠] z, 25 / 36 ≤ ‖deriv g_ext w‖ := by
          have hmem : ball z r \ {z} ∈ 𝓝[≠] z := by
            rw [Set.sdiff_eq, inter_comm]
            exact inter_mem_nhdsWithin {z}ᶜ (ball_mem_nhds z hr)
          filter_upwards [hmem] with w hw
          rw [hg_ext_deriv w hw]
          exact (hradial_z w hw).2.1
        have hlim : 25 / 36 ≤ ‖deriv g_ext z‖ :=
          ge_of_tendsto (hd_cont.norm.mono_left nhdsWithin_le_nhds) hbd
        intro h0
        rw [h0, norm_zero] at hlim
        norm_num at hlim
      · rw [hg_ext_deriv z ⟨hz, hzp⟩]
        intro h0
        have hlim := (hradial_z z ⟨hz, hzp⟩).2.1
        rw [h0, norm_zero] at hlim
        norm_num at hlim
    have hS_g_ext : ContinuousAt (TauCeti.schwarzian g_ext) p := by
      have hdiff_S := schwarzian_differentiableOn isOpen_ball hg_ext_diff hderiv_nz
      exact (hdiff_S.differentiableAt (ball_mem_nhds p hr)).continuousAt
    have hS_agree : ∀ z ∈ ball p r \ {p},
        TauCeti.schwarzian g_ext z = TauCeti.schwarzian f z := fun z hz ↦ by
      have hopen : IsOpen (ball p r \ {p}) := isOpen_ball.sdiff isClosed_singleton
      have hagree : g_ext =ᶠ[𝓝 z] g := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact Function.update_of_ne hw.2 _ _
      have hS1 : TauCeti.schwarzian g_ext z = TauCeti.schwarzian g z := by
        have hd1 : deriv g_ext z = deriv g z := hagree.deriv.eq_of_nhds
        have hd2 : iteratedDeriv 2 g_ext z = iteratedDeriv 2 g z :=
          (hagree.iteratedDeriv 2).eq_of_nhds
        have hd3 : iteratedDeriv 3 g_ext z = iteratedDeriv 3 g z :=
          (hagree.iteratedDeriv 3).eq_of_nhds
        rw [TauCeti.schwarzian_eq_div_sub_sq, TauCeti.schwarzian_eq_div_sub_sq, hd1, hd2, hd3]
      have hzΩ : z ∈ Ω := hsub_ball p hp ⟨mem_ball_iff_norm.mpr
        (by linarith [mem_ball_iff_norm.mp hz.1]), hz.2⟩
      have hf_an : AnalyticAt ℂ f z :=
        (hf.analyticOnNhd hΩ.isOpen) z hzΩ
      have hD_mob : (1 : ℂ) * (deriv f z₀ - α * f z₀) - (-f z₀) * α ≠ 0 := by
        rw [show (1 : ℂ) * (deriv f z₀ - α * f z₀) - (-f z₀) * α = deriv f z₀ by ring]
        exact hdf z₀ hz₀
      have hden_mob : α * f z + (deriv f z₀ - α * f z₀) ≠ 0 := by
        have hQz := (hradial_z z hz).1
        dsimp [Q] at hQz
        convert hQz using 1
        ring
      have hS2 : TauCeti.schwarzian g z = TauCeti.schwarzian f z := by
        have hg_mob : g = fun y ↦ ((1 : ℂ) * f y + (-f z₀)) /
            (α * f y + (deriv f z₀ - α * f z₀)) := by
          ext y; simp [g, M]; ring_nf
        rw [hg_mob]
        exact TauCeti.schwarzian_moebius hD_mob hf_an hden_mob
      exact hS1.trans hS2
    have htend0 : Tendsto (fun z ↦ (z - p) * TauCeti.schwarzian f z) (𝓝[≠] p) (𝓝 0) := by
      have ht_ext :
          Tendsto (fun z ↦ (z - p) * TauCeti.schwarzian g_ext z) (𝓝[≠] p)
            (𝓝 ((p - p) * TauCeti.schwarzian g_ext p)) := by
        have hcont : ContinuousAt (fun z ↦ (z - p) * TauCeti.schwarzian g_ext z) p :=
          (continuousAt_id.sub continuousAt_const).mul hS_g_ext
        exact hcont.mono_left nhdsWithin_le_nhds
      rw [sub_self, zero_mul] at ht_ext
      refine ht_ext.congr' ?_
      have hmem : ball p r \ {p} ∈ 𝓝[≠] p := by
        rw [Set.sdiff_eq, inter_comm]
        exact inter_mem_nhdsWithin {p}ᶜ (ball_mem_nhds p hr)
      filter_upwards [hmem] with z hz
      rw [hS_agree z hz]
    have htend_ap : Tendsto (fun z ↦ (z - p) * TauCeti.schwarzian f z) (𝓝[≠] p) (𝓝 (a p)) := by
      have hsum_cont : ContinuousAt (fun z : ℂ ↦ ∑ q ∈ S.erase p, a q / (z - q)) p := by
        have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ ∑ q ∈ S.erase p, a q / (z - q)) p := by
          refine DifferentiableAt.fun_sum fun q hq ↦ ?_
          have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
          exact (differentiableAt_const _).div (differentiableAt_id.sub_const q) hpq
        exact hdiff.continuousAt
      have hsum_rem :
          Tendsto (fun z ↦ a p + (z - p) * ∑ q ∈ S.erase p, a q / (z - q)) (𝓝[≠] p)
            (𝓝 (a p + (p - p) * ∑ q ∈ S.erase p, a q / (p - q))) := by
        have hcont : ContinuousAt (fun z ↦ a p + (z - p) * ∑ q ∈ S.erase p, a q / (z - q)) p :=
          continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hsum_cont)
        exact hcont.mono_left nhdsWithin_le_nhds
      simp only [sub_self, zero_mul, add_zero] at hsum_rem
      refine hsum_rem.congr' ?_
      have hmem : ball p r \ {p} ∈ 𝓝[≠] p := by
        rw [Set.sdiff_eq, inter_comm]
        exact inter_mem_nhdsWithin {p}ᶜ (ball_mem_nhds p hr)
      filter_upwards [hmem] with z hz
      have hzΩ : z ∈ Ω := hsub_ball p hp ⟨mem_ball_iff_norm.mpr
        (by linarith [mem_ball_iff_norm.mp hz.1]), hz.2⟩
      rw [hg_eq z hzΩ, ← Finset.add_sum_erase S _ hp, mul_add]
      have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz.2
      rw [mul_div_cancel₀ _ hzp]
    exact tendsto_nhds_unique htend_ap htend0
  intro z hz
  rw [hg_eq z hz]
  exact Finset.sum_eq_zero fun q hq ↦ by rw [ha_zero q hq, zero_div]

/-- Strict positivity of the inner radius of univalence of `ℂ \ S` for every finite puncture set
`S : Finset ℂ` with `2 ≤ S.card`. -/
theorem innerRadius_sdiff_finset_pos {S : Finset ℂ} (hS : 2 ≤ S.card) :
    0 < Complex.innerRadius (S : Set ℂ)ᶜ := by
  let Ω : Set ℂ := (S : Set ℂ)ᶜ
  have hΩ : Complex.IsHyperbolicDomain Ω := isHyperbolicDomain_compl_finset hS
  let c : ℝ≥0 := ⟨1 / 40000, by norm_num⟩
  have hc_pos : (0 : ℝ≥0∞) < (c : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (show (0 : ℝ) < 1 / 40000 by norm_num)
  have hc_le : (c : ℝ) ≤ 1 / 40000 := le_rfl
  have hle : (c : ℝ≥0∞) ≤ Complex.innerRadius Ω := by
    rw [Complex.innerRadius_def]
    refine le_iSup₂_of_le c ?_ le_rfl
    intro f hf hdf hS_norm
    have hSz : ∀ z ∈ Ω, TauCeti.schwarzian f z = 0 :=
      residue_eq_zero_of_small_schwarzianNorm hS hf hdf hc_le hS_norm
    obtain ⟨A, B, C, D, hD, hmob⟩ :=
      Complex.eqOn_moebius_of_schwarzian_eq_zero hΩ.isOpen hΩ.isConnected hf hdf hSz
    intro z₁ hz₁ z₂ hz₂ hfeq
    have h1 := hmob z₁ hz₁
    have h2 := hmob z₂ hz₂
    rw [h1.2, h2.2] at hfeq
    have hcross : (A * z₁ + B) * (C * z₂ + D) = (A * z₂ + B) * (C * z₁ + D) :=
      (div_eq_div_iff h1.1 h2.1).mp hfeq
    have hfac : (A * D - B * C) * (z₁ - z₂) = 0 := by linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hD)
  exact lt_of_lt_of_le hc_pos hle

end PuncturePositivityProof

end Papers.arxiv_2604_00269
