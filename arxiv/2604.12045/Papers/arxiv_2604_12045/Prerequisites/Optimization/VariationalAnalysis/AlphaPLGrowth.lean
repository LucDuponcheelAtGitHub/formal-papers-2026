/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Generalized $\alpha$-PL Gradient Dominance and Error-Bound Growth

This module develops generalized Polyak--{\L}ojasiewicz ($\alpha$-PL) gradient dominance,
polynomial error-bound growth ($q$-growth), the Ekeland variational derivation of
$\frac{\alpha}{\alpha - 1}$-growth from local and global $\alpha$-PL inequalities for Fr\'echet
differentiable functionals, differential invexity and Hilbert-space Polyak--{\L}ojasiewicz
bridges, and exact-constant examples on top of `Mathlib`, `TauCeti`,
`PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass`,
`PaperLib.Optimization.FirstOrder.ProximalGradient`, and
`PaperLib.Analysis.Variational.Ekeland`.

## Main declarations

- `Optimization.HasAlphaPLOn`, `Optimization.HasAlphaPL`, `Optimization.HasLocalAlphaPL`,
  `Optimization.HasAlphaGrowthOn`, `Optimization.HasAlphaGrowth`,
  `Optimization.HasLocalAlphaGrowth`: generalized $\alpha$-PL gradient dominance and $q$-growth
  conditions with characterization and localization APIs.
- `Optimization.hasAlphaGrowthOn_of_hasAlphaPLOn`,
  `Optimization.HasLocalAlphaPL.hasLocalAlphaGrowth`, `Optimization.HasAlphaPL.hasAlphaGrowth`:
  Ekeland variational derivation of $\frac{\alpha}{\alpha - 1}$-growth from $\alpha$-PL
  ($\alpha > 1$) with the sharp constant
  $\bigl(\frac{\alpha - 1}{\alpha}\bigr)^{\alpha / (\alpha - 1)} \mu^{1 / (\alpha - 1)}$.
- `Optimization.HasAlphaPL.isDiffInvex`, `Optimization.HasAlphaPL.isPolyakLojasiewicz`,
  `Optimization.hasAlphaPL_two_iff_isPolyakLojasiewicz`,
  `Optimization.hasAlphaPL_two_iff_exists_isPolyakLojasiewicz`: differential invexity and
  Hilbert-space `TauCeti.IsPolyakLojasiewicz` bridges.
- `Optimization.flatMinimaTwoPLWitness`, `Optimization.contDiff_flatMinimaTwoPLWitness`,
  `Optimization.globalMinima_flatMinimaTwoPLWitness`,
  `Optimization.hasAlphaPL_flatMinimaTwoPLWitness`, `Optimization.quarticPLWitness`,
  `Optimization.hasAlphaPL_quarticPLWitness`: exact-constant $2$-PL and $4/3$-PL examples.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Gradient

namespace Optimization

/-! ### Helper lemmas on global minimizers and infima -/

section MinimaHelpers

private lemma bddBelow_range_of_exists_isMinOn {E : Type*} {f : E → ℝ}
    (hmin : ∃ xMin : E, IsMinOn f Set.univ xMin) : BddBelow (Set.range f) := by
  obtain ⟨xMin, hxMin⟩ := hmin
  exact ⟨f xMin, Set.forall_mem_range.mpr fun y ↦ hxMin (Set.mem_univ y)⟩

private lemma sInf_range_le_of_exists_isMinOn {E : Type*} {f : E → ℝ}
    (hmin : ∃ xMin : E, IsMinOn f Set.univ xMin) (x : E) :
    sInf (Set.range f) ≤ f x :=
  csInf_le (bddBelow_range_of_exists_isMinOn hmin) (Set.mem_range_self x)

private lemma apply_eq_sInf_range_of_isMinOn {E : Type*} {f : E → ℝ} {z : E}
    (hz : IsMinOn f Set.univ z) : f z = sInf (Set.range f) :=
  le_antisymm
    (le_csInf ⟨f z, Set.mem_range_self z⟩
      (Set.forall_mem_range.mpr fun y ↦ hz (Set.mem_univ y)))
    (csInf_le (bddBelow_range_of_exists_isMinOn ⟨z, hz⟩) (Set.mem_range_self z))

private lemma isMinOn_of_apply_le_sInf_range {E : Type*} {f : E → ℝ}
    (hmin : ∃ xMin : E, IsMinOn f Set.univ xMin) {z : E} (hz : f z ≤ sInf (Set.range f)) :
    IsMinOn f Set.univ z :=
  fun y _ ↦ hz.trans (sInf_range_le_of_exists_isMinOn hmin y)

end MinimaHelpers

/-! ### Generalized $\alpha$-PL and $q$-growth conditions -/

section Definitions

section AlphaPLDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` satisfies the *$\alpha$-Polyak–Łojasiewicz ($\alpha$-PL) condition* on
`S : Set E` with exponent `α > 0` and constant `μ > 0` if `f` is Fréchet differentiable on `S`,
attains its global minimum on `E`, and satisfies
`μ * (f x - sInf (Set.range f)) ≤ ‖fderiv ℝ f x‖ ^ α` for every `x ∈ S`. -/
@[expose] def HasAlphaPLOn (S : Set E) (f : E → ℝ) (α μ : ℝ) : Prop :=
  0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f S ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
    ∀ x ∈ S, μ * (f x - sInf (Set.range f)) ≤ ‖fderiv ℝ f x‖ ^ α

/-- Definitional equality for `Optimization.HasAlphaPLOn`. -/
theorem hasAlphaPLOn_def (S : Set E) (f : E → ℝ) (α μ : ℝ) :
    HasAlphaPLOn S f α μ =
      (0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f S ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ S, μ * (f x - sInf (Set.range f)) ≤ ‖fderiv ℝ f x‖ ^ α) := rfl

/-- Characterization of `Optimization.HasAlphaPLOn`. -/
theorem hasAlphaPLOn_iff {S : Set E} {f : E → ℝ} {α μ : ℝ} :
    HasAlphaPLOn S f α μ ↔
      0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f S ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ S, μ * (f x - sInf (Set.range f)) ≤ ‖fderiv ℝ f x‖ ^ α := Iff.rfl

/-- A function `f : E → ℝ` satisfies the *global $\alpha$-PL condition* with exponent `α > 0` and
constant `μ > 0` if `Optimization.HasAlphaPLOn Set.univ f α μ` holds. -/
@[expose] def HasAlphaPL (f : E → ℝ) (α μ : ℝ) : Prop :=
  HasAlphaPLOn Set.univ f α μ

/-- Definitional equality for `Optimization.HasAlphaPL`. -/
theorem hasAlphaPL_def (f : E → ℝ) (α μ : ℝ) :
    HasAlphaPL f α μ = HasAlphaPLOn Set.univ f α μ := rfl

/-- Characterization of `Optimization.HasAlphaPL` via `Optimization.HasAlphaPLOn`. -/
theorem hasAlphaPL_iff_hasAlphaPLOn {f : E → ℝ} {α μ : ℝ} :
    HasAlphaPL f α μ ↔ HasAlphaPLOn Set.univ f α μ := Iff.rfl

/-- Characterization of `Optimization.HasAlphaPL`. -/
theorem hasAlphaPL_iff {f : E → ℝ} {α μ : ℝ} :
    HasAlphaPL f α μ ↔
      0 < α ∧ 0 < μ ∧ Differentiable ℝ f ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x : E, μ * (f x - sInf (Set.range f)) ≤ ‖fderiv ℝ f x‖ ^ α := by
  simp only [HasAlphaPL, hasAlphaPLOn_iff, differentiableOn_univ, Set.mem_univ, forall_true_left]

/-- A function `f : E → ℝ` satisfies the *local $\alpha$-PL condition* with exponent `α > 0` and
constant `μ > 0` if there exists an open neighborhood `N` of the global minimizer set
`{z : E | IsMinOn f Set.univ z}` on which `Optimization.HasAlphaPLOn N f α μ` holds. -/
@[expose] def HasLocalAlphaPL (f : E → ℝ) (α μ : ℝ) : Prop :=
  ∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧ HasAlphaPLOn N f α μ

/-- Definitional equality for `Optimization.HasLocalAlphaPL`. -/
theorem hasLocalAlphaPL_def (f : E → ℝ) (α μ : ℝ) :
    HasLocalAlphaPL f α μ =
      (∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧
        HasAlphaPLOn N f α μ) := rfl

/-- Characterization of `Optimization.HasLocalAlphaPL`. -/
theorem hasLocalAlphaPL_iff {f : E → ℝ} {α μ : ℝ} :
    HasLocalAlphaPL f α μ ↔
      ∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧
        HasAlphaPLOn N f α μ := Iff.rfl

/-- Every global $\alpha$-PL function satisfies the local $\alpha$-PL condition. -/
theorem HasAlphaPL.hasLocalAlphaPL {f : E → ℝ} {α μ : ℝ} (hpl : HasAlphaPL f α μ) :
    HasLocalAlphaPL f α μ :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, hpl⟩

end AlphaPLDefs

section AlphaGrowthDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- A function `f : E → ℝ` satisfies the *$q$-growth condition* on `S : Set E` with exponent `q > 0`
and constant `η > 0` if `f` attains its global minimum on `E` and satisfies
`η * Metric.infDist x {z : E | IsMinOn f Set.univ z} ^ q ≤ f x - sInf (Set.range f)` for every
`x ∈ S`. -/
@[expose] def HasAlphaGrowthOn (S : Set E) (f : E → ℝ) (q η : ℝ) : Prop :=
  0 < q ∧ 0 < η ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
    ∀ x ∈ S, η * Metric.infDist x {z : E | IsMinOn f Set.univ z} ^ q ≤ f x - sInf (Set.range f)

/-- Definitional equality for `Optimization.HasAlphaGrowthOn`. -/
theorem hasAlphaGrowthOn_def (S : Set E) (f : E → ℝ) (q η : ℝ) :
    HasAlphaGrowthOn S f q η =
      (0 < q ∧ 0 < η ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ S,
          η * Metric.infDist x {z : E | IsMinOn f Set.univ z} ^ q ≤ f x - sInf (Set.range f)) :=
  rfl

/-- Characterization of `Optimization.HasAlphaGrowthOn`. -/
theorem hasAlphaGrowthOn_iff {S : Set E} {f : E → ℝ} {q η : ℝ} :
    HasAlphaGrowthOn S f q η ↔
      0 < q ∧ 0 < η ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ S,
          η * Metric.infDist x {z : E | IsMinOn f Set.univ z} ^ q ≤ f x - sInf (Set.range f) :=
  Iff.rfl

/-- A function `f : E → ℝ` satisfies the *global $q$-growth condition* with exponent `q > 0` and
constant `η > 0` if `Optimization.HasAlphaGrowthOn Set.univ f q η` holds. -/
@[expose] def HasAlphaGrowth (f : E → ℝ) (q η : ℝ) : Prop :=
  HasAlphaGrowthOn Set.univ f q η

/-- Definitional equality for `Optimization.HasAlphaGrowth`. -/
theorem hasAlphaGrowth_def (f : E → ℝ) (q η : ℝ) :
    HasAlphaGrowth f q η = HasAlphaGrowthOn Set.univ f q η := rfl

/-- Characterization of `Optimization.HasAlphaGrowth` via `Optimization.HasAlphaGrowthOn`. -/
theorem hasAlphaGrowth_iff_hasAlphaGrowthOn {f : E → ℝ} {q η : ℝ} :
    HasAlphaGrowth f q η ↔ HasAlphaGrowthOn Set.univ f q η := Iff.rfl

/-- Characterization of `Optimization.HasAlphaGrowth`. -/
theorem hasAlphaGrowth_iff {f : E → ℝ} {q η : ℝ} :
    HasAlphaGrowth f q η ↔
      0 < q ∧ 0 < η ∧ (∃ xMin : E, IsMinOn f Set.univ xMin) ∧
        ∀ x : E,
          η * Metric.infDist x {z : E | IsMinOn f Set.univ z} ^ q ≤ f x - sInf (Set.range f) := by
  simp only [HasAlphaGrowth, hasAlphaGrowthOn_iff, Set.mem_univ, forall_true_left]

/-- A function `f : E → ℝ` satisfies the *local $q$-growth condition* with exponent `q > 0` and
constant `η > 0` if there exists an open neighborhood `N` of the global minimizer set
`{z : E | IsMinOn f Set.univ z}` on which `Optimization.HasAlphaGrowthOn N f q η` holds. -/
@[expose] def HasLocalAlphaGrowth (f : E → ℝ) (q η : ℝ) : Prop :=
  ∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧ HasAlphaGrowthOn N f q η

/-- Definitional equality for `Optimization.HasLocalAlphaGrowth`. -/
theorem hasLocalAlphaGrowth_def (f : E → ℝ) (q η : ℝ) :
    HasLocalAlphaGrowth f q η =
      (∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧
        HasAlphaGrowthOn N f q η) := rfl

/-- Characterization of `Optimization.HasLocalAlphaGrowth`. -/
theorem hasLocalAlphaGrowth_iff {f : E → ℝ} {q η : ℝ} :
    HasLocalAlphaGrowth f q η ↔
      ∃ N : Set E, IsOpen N ∧ {z : E | IsMinOn f Set.univ z} ⊆ N ∧
        HasAlphaGrowthOn N f q η := Iff.rfl

/-- Every global $q$-growth function satisfies the local $q$-growth condition. -/
theorem HasAlphaGrowth.hasLocalAlphaGrowth {f : E → ℝ} {q η : ℝ} (hg : HasAlphaGrowth f q η) :
    HasLocalAlphaGrowth f q η :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, hg⟩

end AlphaGrowthDefs

end Definitions

/-! ### $\alpha$-PL to $\frac{\alpha}{\alpha - 1}$-growth via Ekeland's variational principle -/

section AlphaPLToGrowth

private lemma norm_fderiv_le_of_eventually_le_add_mul_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {y : E} (hf : DifferentiableAt ℝ φ y) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ᶠ z in 𝓝 y, φ y ≤ φ z + γ * dist z y) : ‖fderiv ℝ φ y‖ ≤ γ := by
  have hslope : TauCeti.descendingSlope (fun x ↦ (φ x : EReal)) y ≤ ENNReal.ofReal γ := by
    refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards [nhdsWithin_le_nhds h] with z hz
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hγ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm] at hz
    linarith
  have hnorm : ENNReal.ofReal ‖fderiv ℝ φ y‖ ≤ ENNReal.ofReal γ := by
    rw [ofReal_norm]
    exact hf.hasFDerivAt.descendingSlope_eq.symm.trans_le hslope
  exact (ENNReal.ofReal_le_ofReal_iff hγ).mp hnorm

private lemma ekeland_alphaPL_ball_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf_cont : Continuous f) {fStar α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ)
    (hle : ∀ z : E, fStar ≤ f z) {N_PL : Set E} (hN_PL : IsOpen N_PL)
    (hdiff : DifferentiableOn ℝ f N_PL)
    (hpl : ∀ z ∈ N_PL, μ * (f z - fStar) ≤ ‖fderiv ℝ f z‖ ^ α)
    {xBar : E} {r : ℝ} (hr : 0 < r) (hball_sub : Metric.closedBall xBar r ⊆ N_PL)
    {x : E} (hx_ball : x ∈ Metric.ball xBar (r / 2))
    (hx_lt : (f x - fStar) ^ ((α - 1) / α) < ((α - 1) / α) * μ ^ (1 / α) * (r / 2)) :
    (∃ y ∈ Metric.closedBall xBar r, f y = fStar) ∧
      Metric.infDist x {z : E | f z = fStar} ≤
        (f x - fStar) ^ ((α - 1) / α) / (((α - 1) / α) * μ ^ (1 / α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  let q : ℝ := (α - 1) / α
  have hq_pos : 0 < q := div_pos hα1_pos hα_pos
  let c : ℝ := q * μ ^ (1 / α)
  have hc_pos : 0 < c := mul_pos hq_pos (Real.rpow_pos_of_pos hμ _)
  let g : E → ℝ := fun z ↦ (f z - fStar) ^ q
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const hq_pos.le).comp (hf_cont.sub continuous_const)
  have hg_nonneg : ∀ z : E, 0 ≤ g z := fun z ↦ Real.rpow_nonneg (sub_nonneg.mpr (hle z)) q
  by_cases hfx : f x = fStar
  · have hx_cb : x ∈ Metric.closedBall xBar r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le) hx_ball)
    have hinf_zero : Metric.infDist x {z : E | f z = fStar} = 0 :=
      Metric.infDist_zero_of_mem_closure (subset_closure hfx)
    refine ⟨⟨x, hx_cb, hfx⟩, ?_⟩
    rw [hfx, sub_self, Real.zero_rpow hq_pos.ne', zero_div, hinf_zero]
  · have hfx_gt : fStar < f x := lt_of_le_of_ne (hle x) (Ne.symm hfx)
    have hgx_pos : 0 < g x := Real.rpow_pos_of_pos (sub_pos.mpr hfx_gt) q
    have hstep : ∀ γ : ℝ, 2 * g x / r < γ → γ < c →
        ∃ y ∈ Metric.closedBall xBar r, f y = fStar ∧ dist y x ≤ g x / γ := by
      intro γ hγ_lo hγ_hi
      have hγ_pos : 0 < γ := lt_trans (by positivity) hγ_lo
      let lam : ℝ := g x / γ
      have hlam_pos : 0 < lam := div_pos hgx_pos hγ_pos
      have hlam_lt : lam < r / 2 := by
        rw [div_lt_div_iff₀ hγ_pos two_pos]
        rw [div_lt_iff₀ hr] at hγ_lo
        linarith
      have hx_cb : x ∈ Metric.closedBall xBar r :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le) hx_ball)
      have hbdd : BddBelow (g '' Metric.closedBall xBar r) :=
        ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hg_nonneg z⟩
      have hmin : g x ≤ sInf (g '' Metric.closedBall xBar r) + g x := by
        have hsInf_nn : 0 ≤ sInf (g '' Metric.closedBall xBar r) :=
          le_csInf ⟨g x, Set.mem_image_of_mem g hx_cb⟩ (by rintro _ ⟨z, _, rfl⟩; exact hg_nonneg z)
        linarith
      obtain ⟨y, hy_cb, _, hy_dist, hy_strict⟩ :=
        TauCeti.ekeland_on_isClosed Metric.isClosed_closedBall
          hg_cont.continuousOn.lowerSemicontinuousOn hbdd hgx_pos hlam_pos hx_cb hmin
      have hdiv_lam : g x / lam = γ := div_div_cancel₀ hgx_pos.ne'
      rw [hdiv_lam] at hy_strict
      have hy_ball : y ∈ Metric.ball xBar r := by
        rw [Metric.mem_ball]
        calc
          dist y xBar ≤ dist y x + dist x xBar := dist_triangle y x xBar
          _ ≤ lam + dist x xBar := add_le_add hy_dist le_rfl
          _ < r / 2 + r / 2 := add_lt_add hlam_lt (Metric.mem_ball.mp hx_ball)
          _ = r := add_halves r
      have hfy_eq : f y = fStar := by
        by_contra hfy_ne
        have hfy_gt : fStar < f y := lt_of_le_of_ne (hle y) (Ne.symm hfy_ne)
        have hfy_sub_pos : 0 < f y - fStar := sub_pos.mpr hfy_gt
        have hf_diff_y : DifferentiableAt ℝ f y :=
          hdiff.differentiableAt (hN_PL.mem_nhds (hball_sub hy_cb))
        have hg_fderiv : HasFDerivAt g ((q * (f y - fStar) ^ (q - 1)) • fderiv ℝ f y) y :=
          (hf_diff_y.hasFDerivAt.sub_const fStar).rpow_const (Or.inl hfy_sub_pos.ne')
        have hnorm_g_le : ‖fderiv ℝ g y‖ ≤ γ := by
          refine norm_fderiv_le_of_eventually_le_add_mul_dist hg_fderiv.differentiableAt
            hγ_pos.le ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz_ball
          have hz_cb : z ∈ Metric.closedBall xBar r := Metric.ball_subset_closedBall hz_ball
          rcases eq_or_ne z y with rfl | hzy
          · simp
          · exact (hy_strict z hz_cb hzy).le
        have hnorm_g_ge : c ≤ ‖fderiv ℝ g y‖ := by
          have hpl_y : μ * (f y - fStar) ≤ ‖fderiv ℝ f y‖ ^ α := hpl y (hball_sub hy_cb)
          have hrpow_f : μ ^ (1 / α) * (f y - fStar) ^ (1 / α) ≤ ‖fderiv ℝ f y‖ := by
            have h1 := Real.rpow_le_rpow (mul_nonneg hμ.le hfy_sub_pos.le) hpl_y
              (one_div_pos.mpr hα_pos).le
            rw [one_div, Real.mul_rpow hμ.le hfy_sub_pos.le,
              Real.rpow_rpow_inv (norm_nonneg _) hα_pos.ne'] at h1
            simpa only [one_div] using h1
          have hcoeff_pos : 0 < q * (f y - fStar) ^ (q - 1) :=
            mul_pos hq_pos (Real.rpow_pos_of_pos hfy_sub_pos _)
          rw [hg_fderiv.fderiv, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
          calc
            c = q * μ ^ (1 / α) * 1 := by simp [c]
            _ = q * μ ^ (1 / α) * ((f y - fStar) ^ (q - 1) * (f y - fStar) ^ (1 / α)) := by
              congr 1
              rw [← Real.rpow_add hfy_sub_pos]
              have hexp : q - 1 + 1 / α = 0 := by simp only [q]; field_simp; ring
              rw [hexp, Real.rpow_zero]
            _ = (q * (f y - fStar) ^ (q - 1)) * (μ ^ (1 / α) * (f y - fStar) ^ (1 / α)) := by
              ring
            _ ≤ (q * (f y - fStar) ^ (q - 1)) * ‖fderiv ℝ f y‖ :=
              mul_le_mul_of_nonneg_left hrpow_f hcoeff_pos.le
        linarith
      exact ⟨y, hy_cb, hfy_eq, hy_dist⟩
    have h2gx_lt : 2 * g x / r < c := by
      rw [div_lt_iff₀ hr]
      linarith
    obtain ⟨γ₀, hγ₀_lo, hγ₀_hi⟩ := exists_between h2gx_lt
    obtain ⟨y₀, hy₀_cb, hfy₀, _⟩ := hstep γ₀ hγ₀_lo hγ₀_hi
    refine ⟨⟨y₀, hy₀_cb, hfy₀⟩, ?_⟩
    by_contra! hlt_dist
    set d : ℝ := Metric.infDist x {z : E | f z = fStar}
    have hd_pos : 0 < d := lt_of_le_of_lt (by positivity) hlt_dist
    have hdiv_lt_c : g x / d < c := by
      rw [div_lt_iff₀ hd_pos]
      rw [div_lt_iff₀ hc_pos] at hlt_dist
      linarith
    obtain ⟨γ₁, hγ₁_lo, hγ₁_hi⟩ := exists_between (max_lt h2gx_lt hdiv_lt_c)
    obtain ⟨y₁, _, hfy₁, hy₁_dist⟩ :=
      hstep γ₁ (lt_of_le_of_lt (le_max_left _ _) hγ₁_lo) hγ₁_hi
    have hγ₁_pos : 0 < γ₁ := lt_trans (by positivity) (lt_of_le_of_lt (le_max_left _ _) hγ₁_lo)
    have hdiv_lt_γ₁ : g x / d < γ₁ := lt_of_le_of_lt (le_max_right _ _) hγ₁_lo
    have hd_le_y₁ : d ≤ dist y₁ x := by
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem hfy₁
    have hy₁_lt_d : dist y₁ x < d := by
      refine lt_of_le_of_lt hy₁_dist ?_
      rw [div_lt_iff₀ hγ₁_pos]
      rw [div_lt_iff₀ hd_pos] at hdiv_lt_γ₁
      linarith
    linarith

private lemma exists_eq_of_fderiv_norm_rpow_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {fStar α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ)
    (hle : ∀ x : E, fStar ≤ f x)
    (hpl : ∀ x : E, μ * (f x - fStar) ≤ ‖fderiv ℝ f x‖ ^ α) :
    ∃ xMin : E, f xMin = fStar := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  let q : ℝ := (α - 1) / α
  let c : ℝ := q * μ ^ (1 / α)
  have hc_pos : 0 < c := mul_pos (div_pos hα1_pos hα_pos) (Real.rpow_pos_of_pos hμ _)
  let r : ℝ := 2 * ((f 0 - fStar) ^ q / c) + 2
  have hr_nn : 0 ≤ (f 0 - fStar) ^ q / c :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hle 0)) q) hc_pos.le
  have hr_pos : 0 < r := by linarith
  have h0_ball : (0 : E) ∈ Metric.ball (0 : E) (r / 2) :=
    Metric.mem_ball_self (half_pos hr_pos)
  have h0_lt : (f 0 - fStar) ^ q < c * (r / 2) := by
    have hr2 : (f 0 - fStar) ^ q / c < r / 2 := by dsimp only [r]; linarith
    exact ((div_lt_iff₀ hc_pos).mp hr2).trans_eq (mul_comm _ _)
  obtain ⟨⟨y, _, hfy⟩, _⟩ := ekeland_alphaPL_ball_point hf.continuous hα hμ hle isOpen_univ
    hf.differentiableOn (fun z _ ↦ hpl z) hr_pos (Set.subset_univ _) h0_ball h0_lt
  exact ⟨y, hfy⟩

/-- **Localized $\alpha$-PL implies $\frac{\alpha}{\alpha - 1}$-growth on an explicit open
sublevel-ball neighborhood.** On a real Banach space `E`, if `f : E → ℝ` is Fr\'echet
differentiable, `1 < α`, `N_PL` is open, `Optimization.HasAlphaPLOn N_PL f α μ`, and `xBar` is a
global minimizer in `N_PL` with `Metric.closedBall xBar r ⊆ N_PL` (`0 < r`), then on the open
sublevel-ball
`{x ∈ Metric.ball xBar (r / 2) | (f x - sInf (Set.range f)) ^ ((α - 1) / α) < ...}`,
`f` satisfies `Optimization.HasAlphaGrowthOn` with exponent `α / (α - 1)` and constant
`((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))`. -/
theorem hasAlphaGrowthOn_of_hasAlphaPLOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {α μ : ℝ} (hα : 1 < α)
    {N_PL : Set E} (hN_PL : IsOpen N_PL) (hpl : HasAlphaPLOn N_PL f α μ)
    {xBar : E} (hxBar : xBar ∈ {z : E | IsMinOn f Set.univ z} ∩ N_PL)
    {r : ℝ} (hr : 0 < r) (hball_sub : Metric.closedBall xBar r ⊆ N_PL) :
    HasAlphaGrowthOn
      {x ∈ Metric.ball xBar (r / 2) |
        (f x - sInf (Set.range f)) ^ ((α - 1) / α) <
          ((α - 1) / α) * μ ^ (1 / α) * (r / 2)}
      f (α / (α - 1)) (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) := by
  obtain ⟨_, hμ, hdiff, hmin, hineq⟩ := hasAlphaPLOn_iff.mp hpl
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  let q : ℝ := (α - 1) / α
  let p : ℝ := α / (α - 1)
  let c : ℝ := q * μ ^ (1 / α)
  let η : ℝ := ((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))
  have hq_pos : 0 < q := div_pos hα1_pos hα_pos
  have hp_pos : 0 < p := div_pos hα_pos hα1_pos
  have hc_pos : 0 < c := mul_pos hq_pos (Real.rpow_pos_of_pos hμ _)
  have hη_pos : 0 < η := mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hμ _)
  refine ⟨hp_pos, hη_pos, ⟨xBar, hxBar.1⟩, fun x ⟨hx_ball, hx_lt⟩ ↦ ?_⟩
  have hle : ∀ z : E, sInf (Set.range f) ≤ f z := sInf_range_le_of_exists_isMinOn hmin
  obtain ⟨_, hinf_le⟩ := ekeland_alphaPL_ball_point hf.continuous hα hμ hle hN_PL hdiff hineq
    hr hball_sub hx_ball hx_lt
  have hset_eq : {z : E | f z = sInf (Set.range f)} = {z : E | IsMinOn f Set.univ z} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ isMinOn_of_apply_le_sInf_range hmin hz.le, apply_eq_sInf_range_of_isMinOn⟩
  rw [hset_eq] at hinf_le
  set d : ℝ := Metric.infDist x {z : E | IsMinOn f Set.univ z}
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hmul_le : c * d ≤ (f x - sInf (Set.range f)) ^ q := by
    rw [mul_comm]
    exact (le_div_iff₀ hc_pos).mp hinf_le
  have hrpow_le : (c * d) ^ p ≤ ((f x - sInf (Set.range f)) ^ q) ^ p :=
    Real.rpow_le_rpow (mul_nonneg hc_pos.le hd_nn) hmul_le hp_pos.le
  have hcp_eq : c ^ p = η := by
    dsimp only [c, η, p, q]
    rw [Real.mul_rpow hq_pos.le (Real.rpow_nonneg hμ.le _), ← Real.rpow_mul hμ.le]
    congr 2
    field_simp
  have hrhs_eq : ((f x - sInf (Set.range f)) ^ q) ^ p = f x - sInf (Set.range f) := by
    rw [← Real.rpow_mul (sub_nonneg.mpr (hle x))]
    have hqp : q * p = 1 := by dsimp only [q, p]; field_simp
    rw [hqp, Real.rpow_one]
  rw [Real.mul_rpow hc_pos.le hd_nn, hcp_eq, hrhs_eq] at hrpow_le
  exact hrpow_le

/-- **Local $\alpha$-PL implies local $\frac{\alpha}{\alpha - 1}$-growth.** On a real Banach space
`E`, if `f : E → ℝ` is Fr\'echet differentiable, `1 < α`, and `Optimization.HasLocalAlphaPL f α μ`,
then `f` satisfies `Optimization.HasLocalAlphaGrowth f (α / (α - 1))` with constant
`((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))`. -/
theorem HasLocalAlphaPL.hasLocalAlphaGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {α μ : ℝ} (hα : 1 < α)
    (hpl : HasLocalAlphaPL f α μ) :
    HasLocalAlphaGrowth f (α / (α - 1))
      (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) := by
  classical
  obtain ⟨N_PL, hN_PL_open, hP_sub, hplOn⟩ := hasLocalAlphaPL_iff.mp hpl
  obtain ⟨_, hμ, _, ⟨xMin, hxMin⟩, _⟩ := hasAlphaPLOn_iff.mp hplOn
  let P : Set E := {z : E | IsMinOn f Set.univ z}
  let q : ℝ := (α - 1) / α
  let c : ℝ := q * μ ^ (1 / α)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hα) hα_pos
  have hc_pos : 0 < c := mul_pos hq_pos (Real.rpow_pos_of_pos hμ _)
  have hex_r : ∀ xBar : E, ∃ r > 0, xBar ∈ P → Metric.closedBall xBar r ⊆ N_PL := by
    intro xBar
    by_cases hxBar : xBar ∈ P
    · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hN_PL_open xBar (hP_sub hxBar)
      refine ⟨r₀ / 2, half_pos hr₀, fun _ ↦ ?_⟩
      exact (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
    · exact ⟨1, zero_lt_one, fun h ↦ (hxBar h).elim⟩
  choose r hr_pos hball_sub using hex_r
  let U : E → Set E := fun xBar ↦
    {x ∈ Metric.ball xBar (r xBar / 2) | (f x - sInf (Set.range f)) ^ q < c * (r xBar / 2)}
  have hU_open : ∀ xBar : E, IsOpen (U xBar) := by
    intro xBar
    have hg_cont : Continuous (fun x : E ↦ (f x - sInf (Set.range f)) ^ q) :=
      (Real.continuous_rpow_const hq_pos.le).comp (hf.continuous.sub continuous_const)
    exact Metric.isOpen_ball.inter (isOpen_Iio.preimage hg_cont)
  let N_G : Set E := ⋃ xBar ∈ P, U xBar
  have hN_G_open : IsOpen N_G := isOpen_biUnion fun xBar _ ↦ hU_open xBar
  have hP_sub_NG : P ⊆ N_G := by
    intro xBar hxBar
    refine Set.mem_biUnion hxBar ⟨Metric.mem_ball_self (half_pos (hr_pos xBar)), ?_⟩
    have hfxBar : f xBar = sInf (Set.range f) := apply_eq_sInf_range_of_isMinOn hxBar
    rw [hfxBar, sub_self, Real.zero_rpow hq_pos.ne']
    exact mul_pos hc_pos (half_pos (hr_pos xBar))
  have hgrowth_NG : HasAlphaGrowthOn N_G f (α / (α - 1))
      (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) := by
    have hp_pos : 0 < α / (α - 1) := div_pos hα_pos (sub_pos.mpr hα)
    have hη_pos : 0 < ((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1)) :=
      mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hμ _)
    refine ⟨hp_pos, hη_pos, ⟨xMin, hxMin⟩, fun x hx ↦ ?_⟩
    obtain ⟨xBar, hxBar, hxU⟩ := Set.mem_iUnion₂.mp hx
    have hgrowthU := hasAlphaGrowthOn_of_hasAlphaPLOn hf hα hN_PL_open hplOn
      ⟨hxBar, hP_sub hxBar⟩ (hr_pos xBar) (hball_sub xBar hxBar)
    exact (hasAlphaGrowthOn_iff.mp hgrowthU).2.2.2 x hxU
  exact ⟨N_G, hN_G_open, hP_sub_NG, hgrowth_NG⟩

/-- **Global $\alpha$-PL implies global $\frac{\alpha}{\alpha - 1}$-growth.** On a real Banach space
`E`, if `1 < α` and `Optimization.HasAlphaPL f α μ`, then `f` satisfies
`Optimization.HasAlphaGrowth f (α / (α - 1))` with constant
`((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))`. -/
theorem HasAlphaPL.hasAlphaGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {α μ : ℝ} (hα : 1 < α) (hpl : HasAlphaPL f α μ) :
    HasAlphaGrowth f (α / (α - 1))
      (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) := by
  obtain ⟨_, hμ, hf, ⟨xBar, hxBar⟩, _⟩ := hasAlphaPL_iff.mp hpl
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let q : ℝ := (α - 1) / α
  let c : ℝ := q * μ ^ (1 / α)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hα) hα_pos
  have hc_pos : 0 < c := mul_pos hq_pos (Real.rpow_pos_of_pos hμ _)
  have hp_pos : 0 < α / (α - 1) := div_pos hα_pos (sub_pos.mpr hα)
  have hη_pos : 0 < ((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1)) :=
    mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hμ _)
  rw [hasAlphaGrowth_iff]
  refine ⟨hp_pos, hη_pos, ⟨xBar, hxBar⟩, fun x ↦ ?_⟩
  let r : ℝ := 2 * max (dist x xBar) ((f x - sInf (Set.range f)) ^ q / c) + 2
  have hmax_nn : 0 ≤ max (dist x xBar) ((f x - sInf (Set.range f)) ^ q / c) :=
    le_trans dist_nonneg (le_max_left _ _)
  have hr_pos : 0 < r := by linarith
  have hx_ball : x ∈ Metric.ball xBar (r / 2) := by
    rw [Metric.mem_ball]
    have hle_max : dist x xBar ≤ max (dist x xBar) ((f x - sInf (Set.range f)) ^ q / c) :=
      le_max_left _ _
    dsimp only [r]
    linarith
  have hx_lt : (f x - sInf (Set.range f)) ^ q < c * (r / 2) := by
    have hdiv_lt : (f x - sInf (Set.range f)) ^ q / c < r / 2 := by
      have hle_max : (f x - sInf (Set.range f)) ^ q / c ≤
          max (dist x xBar) ((f x - sInf (Set.range f)) ^ q / c) := le_max_right _ _
      dsimp only [r]
      linarith
    exact ((div_lt_iff₀ hc_pos).mp hdiv_lt).trans_eq (mul_comm _ _)
  have hgrowthU := hasAlphaGrowthOn_of_hasAlphaPLOn hf hα isOpen_univ hpl
    ⟨hxBar, Set.mem_univ xBar⟩ hr_pos (Set.subset_univ _)
  exact (hasAlphaGrowthOn_iff.mp hgrowthU).2.2.2 x ⟨hx_ball, hx_lt⟩

end AlphaPLToGrowth

/-! ### Differential invexity and Hilbert-space Polyak–Łojasiewicz bridges -/

section InvexAndHilbertBridges

/-- Every global $\alpha$-PL function (`α > 0`) is differentiably invex in the sense of
`VariationalAnalysis.IsDiffInvex`. -/
theorem HasAlphaPL.isDiffInvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {α μ : ℝ} (hpl : HasAlphaPL f α μ) : VariationalAnalysis.IsDiffInvex f := by
  obtain ⟨hα, hμ, hdiff, hmin, hineq⟩ := hasAlphaPL_iff.mp hpl
  refine (VariationalAnalysis.isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hdiff).mpr fun x hx ↦ ?_
  have hle := hineq x
  rw [hx, norm_zero, Real.zero_rpow hα.ne'] at hle
  exact isMinOn_of_apply_le_sInf_range hmin
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right hle hμ))

/-- A global $2$-PL function on a real Hilbert space satisfies `TauCeti.IsPolyakLojasiewicz`
with constant `μ / 2` and optimal value `sInf (Set.range f)`. -/
theorem HasAlphaPL.isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ : ℝ} (hpl : HasAlphaPL f 2 μ) :
    TauCeti.IsPolyakLojasiewicz (μ / 2) (sInf (Set.range f)) f (gradient f) := by
  obtain ⟨_, hμ, _, hmin, hineq⟩ := hasAlphaPL_iff.mp hpl
  refine ⟨half_pos hμ, fun x ↦ ⟨sInf_range_le_of_exists_isMinOn hmin x, ?_⟩⟩
  have hnorm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hle := hineq x
  rw [hnorm, Real.rpow_two] at hle
  linarith

private lemma hasAlphaPL_two_of_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ fStar : ℝ} (hf : Differentiable ℝ f)
    (hpl : TauCeti.IsPolyakLojasiewicz (μ / 2) fStar f (gradient f)) :
    HasAlphaPL f 2 μ ∧ fStar = sInf (Set.range f) := by
  obtain ⟨hμ2, hineq⟩ := TauCeti.isPolyakLojasiewicz_iff.mp hpl
  have hμ : 0 < μ := by linarith
  have hnorm_eq : ∀ x : E, ‖fderiv ℝ f x‖ = ‖gradient f x‖ := fun x ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hfderiv_ineq : ∀ x : E, μ * (f x - fStar) ≤ ‖fderiv ℝ f x‖ ^ (2 : ℝ) := fun x ↦ by
    rw [hnorm_eq x, Real.rpow_two]
    linarith [(hineq x).2]
  obtain ⟨xMin, hxMin⟩ := exists_eq_of_fderiv_norm_rpow_ge hf one_lt_two hμ
    (fun x ↦ (hineq x).1) hfderiv_ineq
  have hxMin_global : IsMinOn f Set.univ xMin := fun y _ ↦ hxMin ▸ (hineq y).1
  have hfStar_eq : fStar = sInf (Set.range f) :=
    hxMin.symm.trans (apply_eq_sInf_range_of_isMinOn hxMin_global)
  refine ⟨?_, hfStar_eq⟩
  rw [hasAlphaPL_iff]
  refine ⟨zero_lt_two, hμ, hf, ⟨xMin, hxMin_global⟩, fun x ↦ ?_⟩
  rw [← hfStar_eq]
  exact hfderiv_ineq x

/-- On a real Hilbert space, `Optimization.HasAlphaPL f 2 μ` is equivalent to
`TauCeti.IsPolyakLojasiewicz (μ / 2) fStar f (gradient f)` whenever `f` is Fréchet
differentiable and `fStar = sInf (Set.range f)`. -/
theorem hasAlphaPL_two_iff_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ fStar : ℝ} (hf : Differentiable ℝ f)
    (hfStar : fStar = sInf (Set.range f)) :
    HasAlphaPL f 2 μ ↔ TauCeti.IsPolyakLojasiewicz (μ / 2) fStar f (gradient f) :=
  ⟨fun hpl ↦ hfStar ▸ HasAlphaPL.isPolyakLojasiewicz hpl,
    fun hpl ↦ (hasAlphaPL_two_of_isPolyakLojasiewicz hf hpl).1⟩

/-- On a real Hilbert space, a Fréchet differentiable function satisfies
`Optimization.HasAlphaPL f 2 μ` if and only if there exists `fStar : ℝ` such that
`TauCeti.IsPolyakLojasiewicz (μ / 2) fStar f (gradient f)`. -/
theorem hasAlphaPL_two_iff_exists_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {μ : ℝ} (hf : Differentiable ℝ f) :
    HasAlphaPL f 2 μ ↔ ∃ fStar : ℝ, TauCeti.IsPolyakLojasiewicz (μ / 2) fStar f (gradient f) :=
  ⟨fun hpl ↦ ⟨sInf (Set.range f), HasAlphaPL.isPolyakLojasiewicz hpl⟩,
    fun ⟨_, hpl⟩ ↦ (hasAlphaPL_two_of_isPolyakLojasiewicz hf hpl).1⟩

end InvexAndHilbertBridges

/-! ### Exact-constant examples -/

section Examples

private lemma norm_fderiv_real_eq_abs_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  have hle : ‖fderiv ℝ f x‖ ≤ |deriv f x| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    rw [hf.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  have hge : |deriv f x| ≤ ‖fderiv ℝ f x‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (1 : ℝ)
    conv_lhs at h1 =>
      rw [hf.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, Real.norm_eq_abs]
    simpa only [norm_one, mul_one] using h1
  exact le_antisymm hle hge

private lemma hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ (max t 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [le_of_lt ht]
    have hzero : 2 * max x 0 = 0 := by simp [le_of_lt hx]
    rw [hzero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_zero, smul_eq_mul]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
      self_mem_nhdsWithin] with t ht ht0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero, zero_add]
    rcases le_total t 0 with ht_le | ht_ge
    · simp [ht_le, hε]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
      rw [max_eq_left ht_ge, sq, inv_mul_cancel_left₀ ht_pos.ne', abs_of_pos ht_pos]
      exact abs_of_pos ht_pos ▸ ht
  · have hev : (fun t : ℝ ↦ (max t 0) ^ 2) =ᶠ[𝓝 x] fun t ↦ t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [le_of_lt ht]
    have hmax : max x 0 = x := max_eq_left hx.le
    rw [hmax]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev

/-- Smooth ($C^1$) function on `ℝ` vanishing identically on the compact interval `[-1, 1]` and
growing quadratically outside `[-1, 1]`: `x ↦ (max (x - 1) 0) ^ 2 + (max (-x - 1) 0) ^ 2`. -/
@[expose] def flatMinimaTwoPLWitness (x : ℝ) : ℝ :=
  (max (x - 1) 0) ^ 2 + (max (-x - 1) 0) ^ 2

/-- Definitional equality for `Optimization.flatMinimaTwoPLWitness`. -/
theorem flatMinimaTwoPLWitness_def (x : ℝ) :
    flatMinimaTwoPLWitness x = (max (x - 1) 0) ^ 2 + (max (-x - 1) 0) ^ 2 := rfl

@[simp, grind =]
theorem flatMinimaTwoPLWitness_apply (x : ℝ) :
    flatMinimaTwoPLWitness x = (max (x - 1) 0) ^ 2 + (max (-x - 1) 0) ^ 2 := rfl

private lemma hasDerivAt_flatMinimaTwoPLWitness (x : ℝ) :
    HasDerivAt flatMinimaTwoPLWitness (2 * max (x - 1) 0 - 2 * max (-x - 1) 0) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (max (t - 1) 0) ^ 2) (2 * max (x - 1) 0) x := by
    have hc : ((fun t : ℝ ↦ (max t 0) ^ 2) ∘ fun t : ℝ ↦ t - 1) =
        fun t : ℝ ↦ (max (t - 1) 0) ^ 2 := rfl
    have hid : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    rw [← hc]
    simpa only [mul_one] using (hasDerivAt_posPart_sq (x - 1)).comp x hid
  have h2 : HasDerivAt (fun t : ℝ ↦ (max (-t - 1) 0) ^ 2) (-(2 * max (-x - 1) 0)) x := by
    have hc : ((fun t : ℝ ↦ (max t 0) ^ 2) ∘ fun t : ℝ ↦ -t - 1) =
        fun t : ℝ ↦ (max (-t - 1) 0) ^ 2 := rfl
    rw [← hc]
    have hid : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
    simpa [mul_neg] using (hasDerivAt_posPart_sq (-x - 1)).comp x hid
  have hsum : ((fun t : ℝ ↦ (max (t - 1) 0) ^ 2) + fun t : ℝ ↦ (max (-t - 1) 0) ^ 2) =
      flatMinimaTwoPLWitness := rfl
  rw [← hsum, sub_eq_add_neg]
  exact h1.add h2

/-- `Optimization.flatMinimaTwoPLWitness` is continuously differentiable ($C^1$) on `ℝ`. -/
theorem contDiff_flatMinimaTwoPLWitness : ContDiff ℝ 1 flatMinimaTwoPLWitness := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_flatMinimaTwoPLWitness x).differentiableAt, ?_⟩
  have hderiv_eq : deriv flatMinimaTwoPLWitness =
      fun x : ℝ ↦ 2 * max (x - 1) 0 - 2 * max (-x - 1) 0 :=
    funext fun x ↦ (hasDerivAt_flatMinimaTwoPLWitness x).deriv
  rw [hderiv_eq]
  fun_prop

/-- The global minimizer set of `Optimization.flatMinimaTwoPLWitness` is the non-singleton compact
interval `[-1, 1]`. -/
theorem globalMinima_flatMinimaTwoPLWitness :
    {z : ℝ | IsMinOn flatMinimaTwoPLWitness Set.univ z} = Set.Icc (-1 : ℝ) 1 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ flatMinimaTwoPLWitness x := fun x ↦ by
    dsimp only [flatMinimaTwoPLWitness]; positivity
  have hzero_iff : ∀ x : ℝ, flatMinimaTwoPLWitness x = 0 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x
    dsimp only [flatMinimaTwoPLWitness]
    rw [Set.mem_Icc]
    constructor
    · intro h
      have h1 : (max (x - 1) 0) ^ 2 = 0 := by nlinarith [sq_nonneg (max (-x - 1) 0)]
      have h2 : (max (-x - 1) 0) ^ 2 = 0 := by nlinarith [sq_nonneg (max (x - 1) 0)]
      have h1' : max (x - 1) 0 ≤ 0 := (sq_eq_zero_iff.mp h1).le
      have h2' : max (-x - 1) 0 ≤ 0 := (sq_eq_zero_iff.mp h2).le
      exact ⟨by linarith [le_max_left (-x - 1) 0], by linarith [le_max_left (x - 1) 0]⟩
    · rintro ⟨hx1, hx2⟩
      have h1 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (-x - 1) 0 = 0 := max_eq_right (by linarith)
      simp [h1, h2]
  ext z
  rw [Set.mem_ofPred_eq, ← hzero_iff z]
  refine ⟨fun hz ↦ le_antisymm ?_ (hnonneg z), fun hz y _ ↦ hz.symm ▸ hnonneg y⟩
  have h0 : flatMinimaTwoPLWitness 0 = 0 := (hzero_iff 0).mpr ⟨by norm_num, by norm_num⟩
  exact h0 ▸ hz (Set.mem_univ 0)

/-- `Optimization.flatMinimaTwoPLWitness` satisfies `Optimization.HasAlphaPL` with `(α, μ) = (2, 4)`
and achieves exact equality in the $2$-growth bound with constant `1` on `[-1, 1]`. -/
theorem hasAlphaPL_flatMinimaTwoPLWitness :
    HasAlphaPL flatMinimaTwoPLWitness 2 4 ∧
      ∀ x : ℝ, 1 * Metric.infDist x {z : ℝ | IsMinOn flatMinimaTwoPLWitness Set.univ z} ^ (2 : ℝ) =
        flatMinimaTwoPLWitness x - sInf (Set.range flatMinimaTwoPLWitness) := by
  have h0_min : IsMinOn flatMinimaTwoPLWitness Set.univ 0 := by
    rw [← Set.mem_ofPred_eq (p := fun z ↦ IsMinOn flatMinimaTwoPLWitness Set.univ z),
      globalMinima_flatMinimaTwoPLWitness]
    exact ⟨by norm_num, by norm_num⟩
  have hsInf : sInf (Set.range flatMinimaTwoPLWitness) = 0 := by
    rw [← apply_eq_sInf_range_of_isMinOn h0_min]
    dsimp only [flatMinimaTwoPLWitness]
    norm_num
  have hpl : HasAlphaPL flatMinimaTwoPLWitness 2 4 := by
    rw [hasAlphaPL_iff]
    refine ⟨zero_lt_two, by norm_num,
      contDiff_flatMinimaTwoPLWitness.differentiable one_ne_zero, ⟨0, h0_min⟩, fun x ↦ ?_⟩
    rw [hsInf, sub_zero, Real.rpow_two,
      norm_fderiv_real_eq_abs_deriv (hasDerivAt_flatMinimaTwoPLWitness x).differentiableAt,
      (hasDerivAt_flatMinimaTwoPLWitness x).deriv, sq_abs]
    have hprod : max (x - 1) 0 * max (-x - 1) 0 = 0 := by
      rcases le_total x 0 with hx | hx
      · have : max (x - 1) 0 = 0 := max_eq_right (by linarith)
        simp [this]
      · have : max (-x - 1) 0 = 0 := max_eq_right (by linarith)
        simp [this]
    dsimp only [flatMinimaTwoPLWitness]
    nlinarith
  refine ⟨hpl, fun x ↦ ?_⟩
  rw [globalMinima_flatMinimaTwoPLWitness, hsInf, sub_zero, one_mul, Real.rpow_two]
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases lt_or_ge x (-1) with hx_lt | hx_ge
  · have hinf : Metric.infDist x (Set.Icc (-1 : ℝ) 1) = -1 - x := by
      refine le_antisymm ?_ ?_
      · have hle := Metric.infDist_le_dist_of_mem (x := x)
          (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
        rw [Real.dist_eq, abs_of_neg (by linarith)] at hle
        linarith
      · rw [Metric.le_infDist hne]
        rintro y ⟨hy1, _⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
    rw [hinf]
    have h1 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
    have h2 : max (-x - 1) 0 = -1 - x := by
      rw [max_eq_left (by linarith)]
      ring
    simp [flatMinimaTwoPLWitness, h1, h2]
  · rcases le_total x 1 with hx_le | hx_gt1
    · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx_ge, hx_le⟩
      rw [Metric.infDist_zero_of_mem_closure (subset_closure hmem)]
      have h1 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (-x - 1) 0 = 0 := max_eq_right (by linarith)
      simp [flatMinimaTwoPLWitness, h1, h2]
    · have hinf : Metric.infDist x (Set.Icc (-1 : ℝ) 1) = x - 1 := by
        refine le_antisymm ?_ ?_
        · have hle := Metric.infDist_le_dist_of_mem (x := x)
            (Set.right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
          rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hle
          exact hle
        · rw [Metric.le_infDist hne]
          rintro y ⟨_, hy2⟩
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith
      rw [hinf]
      have h1 : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
      have h2 : max (-x - 1) 0 = 0 := max_eq_right (by linarith)
      simp [flatMinimaTwoPLWitness, h1, h2]

/-- Quartic objective `x ↦ x ^ 4` on `ℝ`, witnessing non-quadratic $\alpha$-PL (`α = 4 / 3`) and
exact $4$-growth equality. -/
@[expose] def quarticPLWitness (x : ℝ) : ℝ :=
  x ^ 4

/-- Definitional equality for `Optimization.quarticPLWitness`. -/
theorem quarticPLWitness_def (x : ℝ) : quarticPLWitness x = x ^ 4 := rfl

@[simp, grind =]
theorem quarticPLWitness_apply (x : ℝ) : quarticPLWitness x = x ^ 4 := rfl

/-- `Optimization.quarticPLWitness` satisfies `Optimization.HasAlphaPL` with
`(α, μ) = (4 / 3, 4 ^ (4 / 3 : ℝ))` and achieves exact equality in the induced $4$-growth
inequality. -/
theorem hasAlphaPL_quarticPLWitness :
    HasAlphaPL quarticPLWitness (4 / 3) ((4 : ℝ) ^ (4 / 3 : ℝ)) ∧
      ∀ x : ℝ, 1 * Metric.infDist x {z : ℝ | IsMinOn quarticPLWitness Set.univ z} ^ (4 : ℝ) =
        quarticPLWitness x - sInf (Set.range quarticPLWitness) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ quarticPLWitness x := fun x ↦ by
    dsimp only [quarticPLWitness]; positivity
  have h0_min : IsMinOn quarticPLWitness Set.univ 0 := fun y _ ↦ by
    simpa [quarticPLWitness] using hnonneg y
  have hsInf : sInf (Set.range quarticPLWitness) = 0 := by
    rw [← apply_eq_sInf_range_of_isMinOn h0_min]
    simp [quarticPLWitness]
  have hmin_eq : {z : ℝ | IsMinOn quarticPLWitness Set.univ z} = {0} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ h0_min⟩
    have hle : (z ^ 2) ^ 2 ≤ 0 := by
      have h0 : quarticPLWitness z ≤ quarticPLWitness 0 := hz (Set.mem_univ 0)
      dsimp only [quarticPLWitness] at h0
      linarith
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hdiff : Differentiable ℝ quarticPLWitness := by
    change Differentiable ℝ (fun t : ℝ ↦ t ^ 4)
    fun_prop
  have hpl : HasAlphaPL quarticPLWitness (4 / 3) ((4 : ℝ) ^ (4 / 3 : ℝ)) := by
    rw [hasAlphaPL_iff]
    refine ⟨by norm_num, Real.rpow_pos_of_pos (by norm_num) _, hdiff, ⟨0, h0_min⟩, fun x ↦ ?_⟩
    rw [hsInf, sub_zero, norm_fderiv_real_eq_abs_deriv (hdiff x)]
    have hderiv : deriv quarticPLWitness x = 4 * x ^ 3 := by
      have hd := hasDerivAt_pow 4 x
      change HasDerivAt quarticPLWitness (4 * x ^ 3) x at hd
      exact hd.deriv
    rw [hderiv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.mul_rpow (by norm_num) (abs_nonneg _)]
    have hx4 : |x ^ 3| ^ (4 / 3 : ℝ) = x ^ 4 := by
      rw [abs_pow, ← Real.rpow_natCast |x| 3, ← Real.rpow_mul (abs_nonneg x)]
      have hexp : ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact Even.pow_abs (by decide : Even 4) x
    rw [hx4]
    rfl
  refine ⟨hpl, fun x ↦ ?_⟩
  rw [hmin_eq, hsInf, sub_zero, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul]
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast]
  change |x| ^ 4 = x ^ 4
  exact Even.pow_abs (by decide : Even 4) x

end Examples

end Optimization
