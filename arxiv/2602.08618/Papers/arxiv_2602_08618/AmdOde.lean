module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_08618.Preliminaries

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous-Time Accelerated Mirror Descent and NAG ODEs

Formalizes Section 4.1 and the Euclidean NAG ODE specialization of Keiya Sakabe, *"Nesterov's
Accelerated Gradient for Unbounded Convex
Functions Finds the Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618`), under standard
Lean axioms.

## Main declarations

* `existsUnique_isAmdSol`, `amdX`, `amdZ`, `isAmdSol_amd`, `eqOn_of_isAmdSol`,
  `amdX_eq_integral`: global `C^1([0, ∞))` existence, uniqueness, and weighted-average integral
  representation for the accelerated mirror descent ODE (`\label{eqn:AMF}`,
  Krichene–Bayen–Bartlett Theorem 1) for all `R > 0`.
* `hasDerivWithinAt_amdEnergy`, `antitoneOn_amdEnergy`, `amd_suboptimal_le`: derivative
  identity, Lyapunov monotonicity, and `O(t^{-2})` function-value convergence rate
  (`\label{dfn:Lyapunov}`, Krichene–Bayen–Bartlett Theorem 2).
* `isSmoothConvex_half_norm_sq`, `gradient_half_norm_sq`, `gradient_half_norm_sq_apply`,
  `dualDomain_half_norm_sq`, `isNagSol_iff_isAmdSol`, `existsUnique_isNagSol`, `nagX`, `nagZ`,
  `isNagSol_nag`, `eqOn_of_isNagSol`: Euclidean specialization to the Su–Boyd–Candès NAG ODE.

## Source correspondence

* `main.tex`: Section 4.1 (`\label{subsec:AMD}`, L666–L718) and
  Section 4.2 Euclidean specialization (`\label{eqn:NAGflow}`, L724–L737).

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace NNReal intervalIntegral

namespace Papers.arxiv_2602_08618

/-! ### Mirror-Smooth Calculus Helpers -/

section MirrorSmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isMirrorSmoothOn_of_isSmoothConvex {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {s : Set E} (hs : Convex ℝ s) : IsMirrorSmoothOn L s f := by
  rw [isMirrorSmoothOn_iff]
  refine ⟨hf.pos, univ, isOpen_univ, subset_univ s, hf.convexOn.subset (subset_univ s) hs,
    fun x _ ↦ hf.differentiable x, fun x _ y _ ↦ hf.lipschitz x y⟩

/-- Any globally `L`-smooth convex function satisfies `IsMirrorSmoothOn L univ f`. -/
theorem IsSmoothConvex.isMirrorSmoothOn_univ {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    IsMirrorSmoothOn L univ f :=
  isMirrorSmoothOn_of_isSmoothConvex hf convex_univ

private lemma continuousOn_grad_of_isMirrorSmoothOn {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) : ContinuousOn (gradient F) 𝒳 := by
  rcases isMirrorSmoothOn_iff.mp hF with ⟨hLF, _, _, _, _, _, hlip⟩
  have hL : LipschitzOnWith (Real.toNNReal LF) (gradient F) 𝒳 := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm, Real.coe_toNNReal LF hLF.le] using hlip x hx y hy
  exact hL.continuousOn

private lemma isMirrorSmoothOn_hasFDerivAt {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x : E} (hx : x ∈ 𝒳) :
    HasFDerivAt F (innerSL ℝ (gradient F x)) x := by
  rcases isMirrorSmoothOn_iff.mp hF with ⟨_, U, _, hXU, _, hdiff, _⟩
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff x (hXU hx)).hasGradientAt

private lemma isMirrorSmoothOn_add_inner_le {LF : ℝ} {𝒳 : Set E} {F : E → ℝ}
    (hF : IsMirrorSmoothOn LF 𝒳 F) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    F x + ⟪gradient F x, y - x⟫_ℝ ≤ F y := by
  rcases isMirrorSmoothOn_iff.mp hF with ⟨_, U, _, hXU, hconv, hdiff, _⟩
  exact (convexOn_iff_tangent_le_of_hasGradientAt hconv.1
    fun z hz ↦ (hdiff z (hXU hz)).hasGradientAt).mp hconv x hx y hy

end MirrorSmoothHelpers

/-! ### Unit-Interval Averaging Operator and `v = u^R` Substitution -/

section AmdStepXHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unit-interval representation `X_Z(t) = ∫_{0}^{1} ∇ψ⋆(Z(t v^{1/R})) dv` valid for all
`R > 0` and `t ≥ 0`. -/
private def amdStepX (ψStar : E → ℝ) (R : ℝ) (Z : ℝ → E) (t : ℝ) : E :=
  ∫ v in (0 : ℝ)..1, gradient ψStar (Z (t * v ^ (1 / R)))

omit [CompleteSpace E] in
private lemma continuous_rpow_inv {R : ℝ} (hR : 0 < R) :
    Continuous (fun v : ℝ ↦ v ^ (1 / R)) :=
  continuous_id.rpow_const (fun _ ↦ Or.inr (one_div_pos.mpr hR).le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma mul_rpow_mem_Icc {R t v : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (hv : v ∈ Icc (0 : ℝ) 1) :
    t * v ^ (1 / R) ∈ Icc 0 t :=
  ⟨mul_nonneg ht (Real.rpow_nonneg hv.1 _),
    mul_le_of_le_one_right ht (Real.rpow_le_one hv.1 hv.2 (one_div_pos.mpr hR).le)⟩

private lemma amdStepX_integrand_continuousOn {Lψ R t : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z : ℝ → E} (ht : 0 ≤ t)
    (hZ : ContinuousOn Z (Icc 0 t)) :
    ContinuousOn (fun v : ℝ ↦ gradient ψStar (Z (t * v ^ (1 / R)))) (Icc 0 1) := by
  refine hψ.continuous_grad.comp_continuousOn (hZ.comp ?_ (fun v hv ↦ mul_rpow_mem_Icc hR ht hv))
  exact (continuous_const.mul (continuous_rpow_inv hR)).continuousOn

private lemma amdStepX_zero (ψStar : E → ℝ) (R : ℝ) (Z : ℝ → E) :
    amdStepX ψStar R Z 0 = gradient ψStar (Z 0) := by
  simp [amdStepX]

private lemma amdStepX_congr_on_Icc {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) {Z₁ Z₂ : ℝ → E}
    (hEq : EqOn Z₁ Z₂ (Icc 0 t)) (ψStar : E → ℝ) :
    amdStepX ψStar R Z₁ t = amdStepX ψStar R Z₂ t := by
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le zero_le_one] at hv
  rw [hEq (mul_rpow_mem_Icc hR ht hv)]

private lemma amdStepX_continuousOn {Lψ R T : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z : ℝ → E}
    (hZ : ContinuousOn Z (Icc 0 T)) :
    ContinuousOn (amdStepX ψStar R Z) (Icc 0 T) := by
  have hunif : UniformContinuousOn Z (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hZ
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * Lψ)) (by
    have := hψ.pos; positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hcont₀ :=
    amdStepX_integrand_continuousOn hψ hR ht₀.1 (hZ.mono (Icc_subset_Icc_right ht₀.2))
  have hcont := amdStepX_integrand_continuousOn hψ hR ht.1 (hZ.mono (Icc_subset_Icc_right ht.2))
  have hint₀ : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t₀ * v ^ (1 / R)))) volume 0 1 :=
    hcont₀.intervalIntegrable_of_Icc zero_le_one
  have hint : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t * v ^ (1 / R)))) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, amdStepX, amdStepX, ← intervalIntegral.integral_sub hint hint₀]
  have hle : ‖∫ v in (0 : ℝ)..1,
      (gradient ψStar (Z (t * v ^ (1 / R))) - gradient ψStar (Z (t₀ * v ^ (1 / R))))‖ ≤
      ∫ _ in (0 : ℝ)..1, (ε / 2 : ℝ) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (hint.sub hint₀).norm intervalIntegrable_const fun v hv ↦ ?_
    have hmem : t * v ^ (1 / R) ∈ Icc 0 T :=
      Icc_subset_Icc_right ht.2 (mul_rpow_mem_Icc hR ht.1 hv)
    have hmem₀ : t₀ * v ^ (1 / R) ∈ Icc 0 T :=
      Icc_subset_Icc_right ht₀.2 (mul_rpow_mem_Icc hR ht₀.1 hv)
    have hrpow_nonneg : 0 ≤ v ^ (1 / R) := Real.rpow_nonneg hv.1 _
    have hrpow_le : v ^ (1 / R) ≤ 1 := Real.rpow_le_one hv.1 hv.2 (one_div_pos.mpr hR).le
    have hdist_v : dist (t * v ^ (1 / R)) (t₀ * v ^ (1 / R)) < δ := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hrpow_nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) hrpow_le).trans_lt hdist
    have hZ_lt : ‖Z (t * v ^ (1 / R)) - Z (t₀ * v ^ (1 / R))‖ < ε / (2 * Lψ) := by
      simpa [dist_eq_norm] using hδ_unif _ hmem _ hmem₀ hdist_v
    have hLne : Lψ ≠ 0 := hψ.pos.ne'
    calc ‖gradient ψStar (Z (t * v ^ (1 / R))) - gradient ψStar (Z (t₀ * v ^ (1 / R)))‖
        ≤ Lψ * ‖Z (t * v ^ (1 / R)) - Z (t₀ * v ^ (1 / R))‖ := hψ.lipschitz _ _
      _ ≤ Lψ * (ε / (2 * Lψ)) := mul_le_mul_of_nonneg_left hZ_lt.le hψ.nonneg
      _ = ε / 2 := by field_simp
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
  linarith

private lemma amdStepX_mem_dualDomain {Lψ R t : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z : ℝ → E} (ht : 0 ≤ t)
    (hZ : ContinuousOn Z (Icc 0 t)) :
    amdStepX ψStar R Z t ∈ dualDomain ψStar := by
  let g : ℝ → ℝ := fun s ↦ ⟪gradient ψStar (Z s), Z s⟫_ℝ - ψStar (Z s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((hψ.continuous_grad.comp_continuousOn hZ).inner hZ).sub (hψ.continuous.comp_continuousOn hZ)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg_cont
  have hcont := amdStepX_integrand_continuousOn hψ hR ht hZ
  have hint : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t * v ^ (1 / R)))) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  rw [mem_dualDomain_iff]
  intro htop
  have hbound : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψStar z : EReal))
      (amdStepX ψStar R Z t) ≤ (M : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hinner_int : ⟪y, amdStepX ψStar R Z t⟫_ℝ =
        ∫ v in (0 : ℝ)..1, ⟪y, gradient ψStar (Z (t * v ^ (1 / R)))⟫_ℝ := by
      simpa [amdStepX, innerSL_apply_apply] using
        ((innerSL ℝ y).intervalIntegral_comp_comm hint).symm
    have hcont_inner :
        ContinuousOn (fun v ↦ ⟪y, gradient ψStar (Z (t * v ^ (1 / R)))⟫_ℝ) (Icc 0 1) :=
      continuousOn_const.inner hcont
    have hconst_int : ψStar y = ∫ _ in (0 : ℝ)..1, ψStar y := by simp
    have hsub_int : ⟪y, amdStepX ψStar R Z t⟫_ℝ - ψStar y =
        ∫ v in (0 : ℝ)..1, (⟪y, gradient ψStar (Z (t * v ^ (1 / R)))⟫_ℝ - ψStar y) := by
      rw [hinner_int]
      nth_rw 1 [hconst_int]
      exact (intervalIntegral.integral_sub
        (hcont_inner.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        intervalIntegrable_const).symm
    have hle_M : ∫ v in (0 : ℝ)..1,
        (⟪y, gradient ψStar (Z (t * v ^ (1 / R)))⟫_ℝ - ψStar y) ≤
        ∫ _ in (0 : ℝ)..1, M := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_
          intervalIntegrable_const fun v hv ↦ ?_
      · exact (hcont_inner.sub continuousOn_const).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one
      · have hmem : t * v ^ (1 / R) ∈ Icc 0 t := mul_rpow_mem_Icc hR ht hv
        have htan := hψ.add_inner_le (Z (t * v ^ (1 / R))) y
        rw [inner_sub_right, real_inner_comm y] at htan
        have hg_le : g (t * v ^ (1 / R)) ≤ M := hM (mem_image_of_mem g hmem)
        dsimp only [g] at hg_le
        linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle_M
    linarith [hsub_int, hle_M]
  rw [htop] at hbound
  exact (EReal.coe_lt_top M).not_ge hbound

private lemma norm_amdStepX_sub_le {Lψ R t α C : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z₁ Z₂ : ℝ → E} (ht : 0 ≤ t)
    (hZ₁ : ContinuousOn Z₁ (Icc 0 t)) (hZ₂ : ContinuousOn Z₂ (Icc 0 t))
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hbound : ∀ s ∈ Icc 0 t, ‖Z₁ s - Z₂ s‖ ≤ C * Real.exp (α * s)) :
    ‖amdStepX ψStar R Z₁ t - amdStepX ψStar R Z₂ t‖ ≤ Lψ * C * Real.exp (α * t) := by
  have h1 : IntervalIntegrable (fun v ↦ gradient ψStar (Z₁ (t * v ^ (1 / R)))) volume 0 1 :=
    (amdStepX_integrand_continuousOn hψ hR ht hZ₁).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun v ↦ gradient ψStar (Z₂ (t * v ^ (1 / R)))) volume 0 1 :=
    (amdStepX_integrand_continuousOn hψ hR ht hZ₂).intervalIntegrable_of_Icc zero_le_one
  rw [amdStepX, amdStepX, ← intervalIntegral.integral_sub h1 h2]
  have hmono : ∫ v in (0 : ℝ)..1,
      ‖gradient ψStar (Z₁ (t * v ^ (1 / R))) - gradient ψStar (Z₂ (t * v ^ (1 / R)))‖ ≤
      ∫ _ in (0 : ℝ)..1, Lψ * C * Real.exp (α * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (h1.sub h2).norm
      intervalIntegrable_const fun v hv ↦ ?_
    have hmem : t * v ^ (1 / R) ∈ Icc 0 t := mul_rpow_mem_Icc hR ht hv
    have hlip := hψ.lipschitz (Z₁ (t * v ^ (1 / R))) (Z₂ (t * v ^ (1 / R)))
    have hzb := hbound (t * v ^ (1 / R)) hmem
    have hexp : Real.exp (α * (t * v ^ (1 / R))) ≤ Real.exp (α * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.2 hα)
    calc ‖gradient ψStar (Z₁ (t * v ^ (1 / R))) - gradient ψStar (Z₂ (t * v ^ (1 / R)))‖
        ≤ Lψ * ‖Z₁ (t * v ^ (1 / R)) - Z₂ (t * v ^ (1 / R))‖ := hlip
      _ ≤ Lψ * (C * Real.exp (α * (t * v ^ (1 / R)))) := mul_le_mul_of_nonneg_left hzb hψ.nonneg
      _ ≤ Lψ * (C * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) hψ.nonneg
      _ = Lψ * C * Real.exp (α * t) := (mul_assoc _ _ _).symm
  simpa using (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hmono

private lemma amdStepX_rpow_smul_eq_integral {Lψ R t : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z : ℝ → E} (ht : 0 ≤ t)
    (hZ : ContinuousOn Z (Icc 0 t)) :
    t ^ R • amdStepX ψStar R Z t =
      ∫ s in (0 : ℝ)..t, (R * s ^ (R - 1)) • gradient ψStar (Z s) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow hR.ne']
  let G : ℝ → E := fun s ↦ (R * s ^ (R - 1)) • gradient ψStar (Z s)
  have hG_int : IntervalIntegrable G volume 0 t := by
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ R * s ^ (R - 1)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul R
    exact hrpow.smul_continuousOn (hψ.continuous_grad.comp_continuousOn
      (hZ.mono (uIcc_of_le ht_pos.le ▸ Subset.rfl)))
  have hsub_eq : ∀ a ∈ Ioo (0 : ℝ) 1,
      t ^ R • ∫ v in a..1, gradient ψStar (Z (t * v ^ (1 / R))) =
        ∫ u in (t * a ^ (1 / R))..t, G u := fun a ha ↦ by
    let f : ℝ → ℝ := fun v ↦ t * v ^ (1 / R)
    let f' : ℝ → ℝ := fun v ↦ (t / R) * v ^ (1 / R - 1)
    have hf_deriv : ∀ v ∈ uIcc a 1, HasDerivAt f (f' v) v := fun v hv ↦ by
      rw [uIcc_of_le ha.2.le] at hv
      have hv_pos : 0 < v := ha.1.trans_le hv.1
      have hd := (Real.hasDerivAt_rpow_const (p := 1 / R) (Or.inl hv_pos.ne')).const_mul t
      refine hd.congr_deriv ?_
      dsimp only [f']
      ring
    have hf'_cont : ContinuousOn f' (uIcc a 1) := by
      rw [uIcc_of_le ha.2.le]
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ ?_)
      exact Or.inl (ha.1.trans_le hv.1).ne'
    have hG_cont : ContinuousOn G (f '' uIcc a 1) := by
      rw [uIcc_of_le ha.2.le]
      have hsub_img : f '' Icc a 1 ⊆ Ioc 0 t := by
        rintro _ ⟨v, hv, rfl⟩
        have hv_pos : 0 < v := ha.1.trans_le hv.1
        have hmem := mul_rpow_mem_Icc hR ht_pos.le ⟨hv_pos.le, hv.2⟩
        exact ⟨mul_pos ht_pos (Real.rpow_pos_of_pos hv_pos _), hmem.2⟩
      have hG_Ioc : ContinuousOn G (Ioc 0 t) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
          Or.inl (mem_Ioc.mp hs).1.ne')).smul
            (hψ.continuous_grad.comp_continuousOn (hZ.mono Ioc_subset_Icc_self))
      exact hG_Ioc.mono hsub_img
    have hcov := intervalIntegral.integral_deriv_smul_comp' hf_deriv hf'_cont hG_cont
    have hfa : f a = t * a ^ (1 / R) := rfl
    have hf1 : f 1 = t := by simp [f]
    rw [hfa, hf1] at hcov
    rw [← hcov, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le ha.2.le] at hv
    have hv_pos : 0 < v := ha.1.trans_le hv.1
    have hcoef : f' v * (R * (f v) ^ (R - 1)) = t ^ R := by
      dsimp only [f, f']
      rw [Real.mul_rpow ht_pos.le (Real.rpow_nonneg hv_pos.le _), ← Real.rpow_mul hv_pos.le]
      have hRne : R ≠ 0 := hR.ne'
      have hexp1 : (1 / R) * (R - 1) = 1 - 1 / R := by field_simp
      have hvt : v ^ (1 / R - 1) * v ^ (1 - 1 / R) = 1 := by
        rw [← Real.rpow_add hv_pos]; simp
      have htt : t * t ^ (R - 1) = t ^ R := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, add_sub_cancel]
      rw [hexp1]
      calc (t / R) * v ^ (1 / R - 1) * (R * (t ^ (R - 1) * v ^ (1 - 1 / R)))
          = ((1 / R) * R) * (t * t ^ (R - 1)) * (v ^ (1 / R - 1) * v ^ (1 - 1 / R)) := by ring
        _ = 1 * t ^ R * 1 := by rw [one_div_mul_cancel hRne, htt, hvt]
        _ = t ^ R := by ring
    change t ^ R • gradient ψStar (Z (f v)) =
      f' v • ((R * (f v) ^ (R - 1)) • gradient ψStar (Z (f v)))
    rw [smul_smul, hcoef]
  have hint_unit : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t * v ^ (1 / R)))) volume 0 1 :=
    (amdStepX_integrand_continuousOn hψ hR ht_pos.le hZ).intervalIntegrable_of_Icc zero_le_one
  have hlhs_cont : ContinuousOn
      (fun a : ℝ ↦ t ^ R • ∫ v in a..1, gradient ψStar (Z (t * v ^ (1 / R)))) (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    refine continuousOn_const.smul (intervalIntegral.continuousOn_primitive_interval_left ?_)
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint_unit
  have hlhs_lim : Tendsto
      (fun a : ℝ ↦ t ^ R • ∫ v in a..1, gradient ψStar (Z (t * v ^ (1 / R))))
      (𝓝[>] 0) (𝓝 (t ^ R • amdStepX ψStar R Z t)) := by
    have h0 := hlhs_cont.continuousWithinAt (left_mem_Icc.mpr zero_le_one)
    refine h0.tendsto.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsWithin_mono 0 Ioo_subset_Icc_self
  have hrhs_cont : ContinuousOn (fun u : ℝ ↦ ∫ s in u..t, G s) (Icc 0 t) := by
    rw [← uIcc_of_le ht_pos.le]
    refine intervalIntegral.continuousOn_primitive_interval_left ?_
    rw [uIcc_of_le ht_pos.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mp hG_int
  have hmap_lim : Tendsto (fun a : ℝ ↦ t * a ^ (1 / R)) (𝓝[>] 0) (𝓝[Icc 0 t] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun a : ℝ ↦ t * a ^ (1 / R)) :=
        continuous_const.mul (continuous_rpow_inv hR)
      have h0 : t * (0 : ℝ) ^ (1 / R) = 0 := by
        rw [Real.zero_rpow (one_div_pos.mpr hR).ne', mul_zero]
      have hlim : Tendsto (fun a : ℝ ↦ t * a ^ (1 / R)) (𝓝[>] 0) (𝓝 (t * (0 : ℝ) ^ (1 / R))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [h0] at hlim
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      exact mul_rpow_mem_Icc hR ht_pos.le (Ioo_subset_Icc_self ha)
  have hrhs_lim : Tendsto (fun a : ℝ ↦ ∫ u in (t * a ^ (1 / R))..t, G u) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..t, G u)) :=
    (hrhs_cont.continuousWithinAt (left_mem_Icc.mpr ht_pos.le)).tendsto.comp hmap_lim
  have hev : (fun a : ℝ ↦ t ^ R • ∫ v in a..1, gradient ψStar (Z (t * v ^ (1 / R)))) =ᶠ[𝓝[>] 0]
      (fun a : ℝ ↦ ∫ u in (t * a ^ (1 / R))..t, G u) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact hsub_eq a ha
  exact tendsto_nhds_unique (hlhs_lim.congr' hev) hrhs_lim

private lemma amdStepX_hasDerivAt {Lψ R t : ℝ} {ψStar : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) {Z : ℝ → E} (hZ : ContinuousOn Z (Ici 0))
    (ht : 0 < t) :
    HasDerivAt (amdStepX ψStar R Z)
      ((R / t) • (gradient ψStar (Z t) - amdStepX ψStar R Z t)) t := by
  let G : ℝ → E := fun s ↦ (R * s ^ (R - 1)) • gradient ψStar (Z s)
  have hG_int : IntervalIntegrable G volume 0 t := by
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ R * s ^ (R - 1)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul R
    exact hrpow.smul_continuousOn (hψ.continuous_grad.comp_continuousOn
      (hZ.mono (uIcc_of_le ht.le ▸ Icc_subset_Ici_self)))
  have hG_on : ContinuousOn G (Ioi 0) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (mem_Ioi.mp hs).ne')).smul
        (hψ.continuous_grad.comp_continuousOn (hZ.mono Ioi_subset_Ici_self))
  have hG_cont : ContinuousAt G t := hG_on.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hG_meas : StronglyMeasurableAtFilter G (𝓝 t) volume :=
    hG_on.stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hI_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, G s) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right hG_int hG_meas hG_cont
  have hrpow_deriv : HasDerivAt (fun u : ℝ ↦ u ^ (-R)) ((-R) * t ^ (-R - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hprod := hrpow_deriv.smul hI_deriv
  have heq : amdStepX ψStar R Z =ᶠ[𝓝 t] (fun u : ℝ ↦ u ^ (-R) • ∫ s in (0 : ℝ)..u, G s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    rw [← amdStepX_rpow_smul_eq_integral hψ hR hu_pos.le (hZ.mono Icc_subset_Ici_self), smul_smul,
      ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, one_smul]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hInt : ∫ s in (0 : ℝ)..t, G s = t ^ R • amdStepX ψStar R Z t :=
    (amdStepX_rpow_smul_eq_integral hψ hR ht.le (hZ.mono Icc_subset_Ici_self)).symm
  rw [hInt, smul_smul, smul_smul]
  have hc1 : (-R * t ^ (-R - 1)) * t ^ R = -(R / t) := by
    calc (-R * t ^ (-R - 1)) * t ^ R = (-R) * (t ^ (-R - 1) * t ^ R) := by ring
      _ = (-R) * t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht, show (-R - 1) + R = (-1 : ℝ) by ring]
      _ = -(R / t) := by rw [Real.rpow_neg_one]; ring
  have hc2 : t ^ (-R) * (R * t ^ (R - 1)) = R / t := by
    calc t ^ (-R) * (R * t ^ (R - 1)) = R * (t ^ (-R) * t ^ (R - 1)) := by ring
      _ = R * t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht, show -R + (R - 1) = (-1 : ℝ) by ring]
      _ = R / t := by rw [Real.rpow_neg_one]; ring
  rw [hc1, hc2, smul_sub, neg_smul]
  abel

end AmdStepXHelpers

/-! ### Existence, Uniqueness, and Integral Representations (`eqn:AMF`, `KBB2015` Thm 1) -/

section ExistenceUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def amdIntegralStep (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (Z : ℝ → E) (t : ℝ) : E :=
  Z₀ - ∫ s in (0 : ℝ)..t, (s / R) • gradient F (amdStepX ψStar R Z s)

private lemma amdIntegralStep_congr_on_Icc {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) {Z₁ Z₂ : ℝ → E}
    (hEq : EqOn Z₁ Z₂ (Icc 0 t)) (ψStar F : E → ℝ) (Z₀ : E) :
    amdIntegralStep ψStar F R Z₀ Z₁ t = amdIntegralStep ψStar F R Z₀ Z₂ t := by
  simp only [amdIntegralStep]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [amdStepX_congr_on_Icc hR hs.1 (hEq.mono (Icc_subset_Icc_right hs.2)) ψStar]

private lemma amdIntegralStep_integrand_continuousOn {Lψ LF R T : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) {Z : ℝ → E} (hZ : ContinuousOn Z (Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ (s / R) • gradient F (amdStepX ψStar R Z s)) (Icc 0 T) := by
  refine (continuousOn_id.div_const R).smul ?_
  refine (continuousOn_grad_of_isMirrorSmoothOn hF).comp
    (amdStepX_continuousOn hψ hR hZ) fun s hs ↦ ?_
  exact amdStepX_mem_dualDomain hψ hR hs.1 (hZ.mono (Icc_subset_Icc_right hs.2))

private lemma amdIntegralStep_continuousOn {Lψ LF R T : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) {Z : ℝ → E} (hT : 0 ≤ T) (hZ : ContinuousOn Z (Icc 0 T)) :
    ContinuousOn (amdIntegralStep ψStar F R Z₀ Z) (Icc 0 T) := by
  have hg := amdIntegralStep_integrand_continuousOn hψ hF hR hZ
  have hint : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (s / R) • gradient F (amdStepX ψStar R Z s)) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hg.integrableOn_Icc)
  exact continuousOn_const.sub hint

private def amdExt {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (W : Icc (0 : ℝ) T →ᵇ E) (s : ℝ) : E :=
  Real.exp (α * s) • W (Set.projIcc 0 T hT s)

omit [CompleteSpace E] in
private lemma amdExt_continuous {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (W : Icc (0 : ℝ) T →ᵇ E) :
    Continuous (amdExt hT α W) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (W.continuous.comp continuous_projIcc)

private def amdOp {Lψ LF R T : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (hT : 0 ≤ T) (α : ℝ) (Z₀ : E) (W : Icc (0 : ℝ) T →ᵇ E) :
    Icc (0 : ℝ) T →ᵇ E :=
  mkOfCompact
    ⟨fun t : Icc (0 : ℝ) T ↦
        Real.exp (-α * (t : ℝ)) • amdIntegralStep ψStar F R Z₀ (amdExt hT α W) (t : ℝ), by
      have hcont := amdIntegralStep_continuousOn hψ hF hR Z₀ hT
        (amdExt_continuous hT α W).continuousOn
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (hcont.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩

private lemma amdOp_contracting {Lψ LF R T : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (hT : 0 < T) (Z₀ : E) :
    ContractingWith (1 / 2 : ℝ≥0)
      (amdOp hψ hF hR hT.le (2 * (LF * Lψ * T / R) + 1) Z₀) := by
  let K : ℝ := LF * Lψ * T / R
  let α : ℝ := 2 * K + 1
  rcases isMirrorSmoothOn_iff.mp hF with ⟨hLF, _, _, _, _, _, hlipF⟩
  have hK : 0 < K := by dsimp [K]; have := hψ.pos; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  let Z₁ : ℝ → E := amdExt hT.le α W₁
  let Z₂ : ℝ → E := amdExt hT.le α W₂
  have hZ₁_cont : Continuous Z₁ := amdExt_continuous hT.le α W₁
  have hZ₂_cont : Continuous Z₂ := amdExt_continuous hT.le α W₂
  have hg₁ : IntervalIntegrable (fun s ↦ (s / R) • gradient F (amdStepX ψStar R Z₁ s))
      volume 0 t.1 :=
    (amdIntegralStep_integrand_continuousOn hψ hF hR
      (hZ₁_cont.continuousOn (s := Icc 0 t.1))).intervalIntegrable_of_Icc t.2.1
  have hg₂ : IntervalIntegrable (fun s ↦ (s / R) • gradient F (amdStepX ψStar R Z₂ s))
      volume 0 t.1 :=
    (amdIntegralStep_integrand_continuousOn hψ hF hR
      (hZ₂_cont.continuousOn (s := Icc 0 t.1))).intervalIntegrable_of_Icc t.2.1
  have hZ_bound : ∀ s ∈ Icc 0 t.1, ‖Z₁ s - Z₂ s‖ ≤ dist W₁ W₂ * Real.exp (α * s) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := Icc_subset_Icc_right t.2.2 hs
    simp only [Z₁, Z₂, amdExt, Set.projIcc_of_mem hT.le hsT, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (α * s))]
    exact mul_le_mul_of_nonneg_right
      (by simpa [dist_eq_norm] using dist_coe_le_dist (f := W₁) (g := W₂) ⟨s, hsT⟩)
      (Real.exp_pos _).le
  have hint_exp :
      ∫ s in (0 : ℝ)..t.1, (K * dist W₁ W₂) * Real.exp (α * s) =
        (K * dist W₁ W₂) * ((Real.exp (α * t.1) - 1) / α) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t.1,
        HasDerivAt (fun x ↦ Real.exp (α * x) / α) (Real.exp (α * s)) s := fun s _ ↦ by
      have hd := ((Real.hasDerivAt_exp (α * s)).comp s
        ((hasDerivAt_id s).const_mul α)).div_const α
      refine hd.congr_deriv ?_
      have hαne : α ≠ 0 := hα.ne'
      simp only [mul_one]; field_simp
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (α * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [mul_zero, Real.exp_zero, sub_div]
  have hint_le : ‖amdIntegralStep ψStar F R Z₀ Z₁ t.1 - amdIntegralStep ψStar F R Z₀ Z₂ t.1‖ ≤
      (K * dist W₁ W₂) * ((Real.exp (α * t.1) - 1) / α) := by
    rw [amdIntegralStep, amdIntegralStep, sub_sub_sub_cancel_left,
      ← intervalIntegral.integral_sub hg₂ hg₁]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
    rw [← hint_exp]
    have hexp_int :
        IntervalIntegrable (fun s ↦ (K * dist W₁ W₂) * Real.exp (α * s)) volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable _ _
    refine intervalIntegral.integral_mono_on t.2.1 (hg₂.sub hg₁).norm hexp_int fun s hs ↦ ?_
    have hX₁ : amdStepX ψStar R Z₁ s ∈ dualDomain ψStar :=
      amdStepX_mem_dualDomain hψ hR hs.1 (hZ₁_cont.continuousOn)
    have hX₂ : amdStepX ψStar R Z₂ s ∈ dualDomain ψStar :=
      amdStepX_mem_dualDomain hψ hR hs.1 (hZ₂_cont.continuousOn)
    have hX_diff := norm_amdStepX_sub_le hψ hR hs.1 hZ₂_cont.continuousOn hZ₁_cont.continuousOn
      hα.le dist_nonneg fun u hu ↦ by
        simpa [norm_sub_rev] using hZ_bound u (Icc_subset_Icc_right hs.2 hu)
    have hsT : s ≤ T := hs.2.trans t.2.2
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hR.le)]
    calc (s / R) * ‖gradient F (amdStepX ψStar R Z₂ s) - gradient F (amdStepX ψStar R Z₁ s)‖
        ≤ (T / R) * (LF * ‖amdStepX ψStar R Z₂ s - amdStepX ψStar R Z₁ s‖) := by
          gcongr; exact hlipF _ hX₂ _ hX₁
      _ ≤ (T / R) * (LF * (Lψ * dist W₁ W₂ * Real.exp (α * s))) := by gcongr
      _ = (K * dist W₁ W₂) * Real.exp (α * s) := by dsimp [K]; ring
  have hdrop : (K * dist W₁ W₂) * ((Real.exp (α * t.1) - 1) / α) ≤
      (K / α) * dist W₁ W₂ * Real.exp (α * t.1) := by
    have h1 : Real.exp (α * t.1) - 1 ≤ Real.exp (α * t.1) := sub_le_self _ zero_le_one
    have h2 : (K * dist W₁ W₂) / α * (Real.exp (α * t.1) - 1) ≤
        (K * dist W₁ W₂) / α * Real.exp (α * t.1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (K * dist W₁ W₂) * ((Real.exp (α * t.1) - 1) / α) =
        (K * dist W₁ W₂) / α * (Real.exp (α * t.1) - 1) by ring,
      show (K / α) * dist W₁ W₂ * Real.exp (α * t.1) =
        (K * dist W₁ W₂) / α * Real.exp (α * t.1) by ring]
  have hKα : K / α ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hα two_pos]
    dsimp [α]
    linarith
  calc dist (amdOp hψ hF hR hT.le α Z₀ W₁ t) (amdOp hψ hF hR hT.le α Z₀ W₂ t)
      = Real.exp (-α * t.1) *
          ‖amdIntegralStep ψStar F R Z₀ Z₁ t.1 - amdIntegralStep ψStar F R Z₀ Z₂ t.1‖ := by
        rw [dist_eq_norm, amdOp, amdOp]
        simp only [mkOfCompact_apply, ContinuousMap.coe_mk, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        rfl
    _ ≤ Real.exp (-α * t.1) * ((K / α) * dist W₁ W₂ * Real.exp (α * t.1)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans hdrop) (Real.exp_pos _).le
    _ = (K / α) * dist W₁ W₂ := by
        rw [show Real.exp (-α * t.1) * ((K / α) * dist W₁ W₂ * Real.exp (α * t.1)) =
            (Real.exp (-α * t.1) * Real.exp (α * t.1)) * ((K / α) * dist W₁ W₂) by ring,
          ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ (1 / 2 : ℝ) * dist W₁ W₂ := mul_le_mul_of_nonneg_right hKα dist_nonneg

private def fixedZ {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) (T : ℝ) (hT : 0 < T) : ℝ → E :=
  amdExt hT.le (2 * (LF * Lψ * T / R) + 1)
    (ContractingWith.fixedPoint _ (amdOp_contracting hψ hF hR hT Z₀))

private lemma fixedZ_continuous {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) (T : ℝ) (hT : 0 < T) :
    Continuous (fixedZ hψ hF hR Z₀ T hT) :=
  amdExt_continuous hT.le _ _

private lemma fixedZ_spec {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) (T : ℝ) (hT : 0 < T) :
    EqOn (fixedZ hψ hF hR Z₀ T hT) (amdIntegralStep ψStar F R Z₀ (fixedZ hψ hF hR Z₀ T hT))
      (Icc 0 T) := by
  intro t ht
  let α : ℝ := 2 * (LF * Lψ * T / R) + 1
  have hfix := (amdOp_contracting hψ hF hR hT Z₀).fixedPoint_isFixedPt
  have happ := congrArg (fun W ↦ W ⟨t, ht⟩) hfix
  simp only [amdOp, mkOfCompact_apply, ContinuousMap.coe_mk] at happ
  have hmul : Real.exp (α * t) • (Real.exp (-α * t) •
      amdIntegralStep ψStar F R Z₀ (fixedZ hψ hF hR Z₀ T hT) t) =
      amdIntegralStep ψStar F R Z₀ (fixedZ hψ hF hR Z₀ T hT) t := by
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have hL : fixedZ hψ hF hR Z₀ T hT t = Real.exp (α * t) •
      (ContractingWith.fixedPoint _ (amdOp_contracting hψ hF hR hT Z₀)) ⟨t, ht⟩ := by
    simp only [fixedZ, amdExt, Set.projIcc_of_mem hT.le ht]
    rfl
  rw [hL, ← happ]
  exact hmul

private lemma eqOn_fixedZ {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) (T : ℝ) (hT : 0 < T) {Z : ℝ → E}
    (hZc : ContinuousOn Z (Icc 0 T))
    (hZeq : EqOn Z (amdIntegralStep ψStar F R Z₀ Z) (Icc 0 T)) :
    EqOn Z (fixedZ hψ hF hR Z₀ T hT) (Icc 0 T) := by
  let α : ℝ := 2 * (LF * Lψ * T / R) + 1
  let W : Icc (0 : ℝ) T →ᵇ E :=
    mkOfCompact ⟨fun t : Icc (0 : ℝ) T ↦ Real.exp (-α * t.1) • Z t.1,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (hZc.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩
  have hW_ext : EqOn (amdExt hT.le α W) Z (Icc 0 T) := fun t ht ↦ by
    simp only [amdExt, W, Set.projIcc_of_mem hT.le ht, mkOfCompact_apply, ContinuousMap.coe_mk,
      smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have hW_fix : amdOp hψ hF hR hT.le α Z₀ W = W := by
    ext t
    simp only [amdOp, W, mkOfCompact_apply, ContinuousMap.coe_mk]
    rw [amdIntegralStep_congr_on_Icc hR t.2.1 (hW_ext.mono (Icc_subset_Icc_right t.2.2))
      ψStar F Z₀, ← hZeq t.2]
  have hW_eq := (amdOp_contracting hψ hF hR hT Z₀).fixedPoint_unique hW_fix
  intro t ht
  have happ := congrArg (fun f ↦ f ⟨t, ht⟩) hW_eq
  simp only [W, mkOfCompact_apply, ContinuousMap.coe_mk] at happ
  have hfixed_val : fixedZ hψ hF hR Z₀ T hT t = Real.exp (α * t) •
      (ContractingWith.fixedPoint _ (amdOp_contracting hψ hF hR hT Z₀)) ⟨t, ht⟩ := by
    simp only [fixedZ, amdExt, Set.projIcc_of_mem hT.le ht]
    rfl
  rw [hfixed_val, ← happ, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
    one_smul]

private def globalZ {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) (t : ℝ) : E :=
  fixedZ hψ hF hR Z₀ (max t 1) (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) t

private lemma globalZ_eqOn_fixedZ {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) {T : ℝ} (hT : 0 < T) :
    EqOn (globalZ hψ hF hR Z₀) (fixedZ hψ hF hR Z₀ T hT) (Icc 0 T) := fun t ht ↦ by
  let T₁ : ℝ := max t 1
  have hT₁ : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  rcases le_total T₁ T with hle | hle
  · have heq := eqOn_fixedZ hψ hF hR Z₀ T₁ hT₁
      ((fixedZ_continuous hψ hF hR Z₀ T hT).continuousOn)
      ((fixedZ_spec hψ hF hR Z₀ T hT).mono (Icc_subset_Icc_right hle))
    exact (heq ⟨ht.1, le_max_left t 1⟩).symm
  · have heq := eqOn_fixedZ hψ hF hR Z₀ T hT
      ((fixedZ_continuous hψ hF hR Z₀ T₁ hT₁).continuousOn)
      ((fixedZ_spec hψ hF hR Z₀ T₁ hT₁).mono (Icc_subset_Icc_right hle))
    exact heq ht

private lemma globalZ_continuousOn {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) :
    ContinuousOn (globalZ hψ hF hR Z₀) (Ici 0) := by
  intro t ht
  have ht_pos : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hsub : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  have heq := (globalZ_eqOn_fixedZ hψ hF hR Z₀ ht_pos).symm
  have hc : ContinuousWithinAt (fixedZ hψ hF hR Z₀ (t + 1) ht_pos) (Ici 0) t :=
    (fixedZ_continuous hψ hF hR Z₀ (t + 1) ht_pos).continuousAt.continuousWithinAt
  exact hc.congr_of_eventuallyEq (Eventually.mono hsub fun x hx ↦ (heq hx).symm)
    (heq ⟨ht, by linarith⟩).symm

private lemma globalZ_spec {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    globalZ hψ hF hR Z₀ t = amdIntegralStep ψStar F R Z₀ (globalZ hψ hF hR Z₀) t := by
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have htT : t ∈ Icc 0 T := ⟨ht, le_max_left t 1⟩
  have heq := globalZ_eqOn_fixedZ hψ hF hR Z₀ hT
  rw [heq htT, fixedZ_spec hψ hF hR Z₀ T hT htT]
  exact amdIntegralStep_congr_on_Icc hR ht
    (heq.symm.mono (Icc_subset_Icc_right (le_max_left t 1))) ψStar F Z₀

private lemma isAmdSol_global {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) :
    IsAmdSol ψStar F R Z₀
      (amdStepX ψStar R (globalZ hψ hF hR Z₀)) (globalZ hψ hF hR Z₀) := by
  let Z := globalZ hψ hF hR Z₀
  let X := amdStepX ψStar R Z
  have hZc : ContinuousOn Z (Ici 0) := globalZ_continuousOn hψ hF hR Z₀
  have hZ0 : Z 0 = Z₀ := by
    dsimp only [Z]
    rw [globalZ_spec hψ hF hR Z₀ le_rfl, amdIntegralStep]
    simp
  have hX0 : X 0 = gradient ψStar Z₀ := by
    dsimp [X]; rw [amdStepX_zero, hZ0]
  have hX_mem : ∀ t ≥ 0, X t ∈ dualDomain ψStar := fun t ht ↦
    amdStepX_mem_dualDomain hψ hR ht (hZc.mono Icc_subset_Ici_self)
  have hXc : ContinuousOn X (Ici 0) := by
    intro t ht
    have ht_pos : 0 < t + 1 := by linarith [mem_Ici.mp ht]
    have hsub : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact ((amdStepX_continuousOn hψ hR (hZc.mono Icc_subset_Ici_self)) t
      ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hsub
  let gZ : ℝ → E := fun s ↦ -(s / R) • gradient F (X s)
  have hgZ_cont : ContinuousOn gZ (Ici 0) :=
    ((continuousOn_id.div_const R).neg).smul
      ((continuousOn_grad_of_isMirrorSmoothOn hF).comp hXc fun s hs ↦ hX_mem s hs)
  have hZ_eq_int : ∀ t ≥ 0, Z t = Z₀ + ∫ s in (0 : ℝ)..t, gZ s := fun t ht ↦ by
    dsimp only [Z]
    rw [globalZ_spec hψ hF hR Z₀ ht, amdIntegralStep, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [X, Z, gZ]; rw [neg_smul]
  have hZ_deriv_pos : ∀ t > 0, HasDerivAt Z (gZ t) t := fun t ht ↦ by
    have hG_int : IntervalIntegrable gZ volume 0 t :=
      (hgZ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
    have hgZ_Ioi : ContinuousOn gZ (Ioi 0) := hgZ_cont.mono Ioi_subset_Ici_self
    have hgZ_at : ContinuousAt gZ t := hgZ_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht)
    have hgZ_meas : StronglyMeasurableAtFilter gZ (𝓝 t) volume :=
      hgZ_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hI := (intervalIntegral.integral_hasDerivAt_right hG_int hgZ_meas hgZ_at).const_add Z₀
    refine hI.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hZ_eq_int s (mem_Ioi.mp hs).le
  have hZ_deriv_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Z (gZ t) (Ici 0) t := fun t ht ↦ by
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · have hgZ_Ioi : ContinuousOn gZ (Ioi 0) := hgZ_cont.mono Ioi_subset_Ici_self
      have hgZ_meas : StronglyMeasurableAtFilter gZ (𝓝[>] 0) volume :=
        hgZ_Ioi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
      have hI := (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0)
        (s := Ici 0) (t := Ioi 0) (IntervalIntegrable.refl : IntervalIntegrable gZ volume 0 0)
        hgZ_meas ((hgZ_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)).const_add Z₀
      refine hI.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun s hs ↦
        hZ_eq_int s hs) (hZ_eq_int 0 le_rfl)
    · exact (hZ_deriv_pos t ht_pos).hasDerivWithinAt
  have hZ_cd : ContDiffOn ℝ 1 Z (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hZ_deriv_within t ht).differentiableWithinAt,
      hgZ_cont.congr fun t ht ↦ (hZ_deriv_within t ht).derivWithin
        ((uniqueDiffOn_Ici 0) t ht)⟩
  -- Derivative and `C^1` regularity of `X` on `Ici 0`
  have hX_deriv_pos : ∀ t > 0, HasDerivAt X ((R / t) • (gradient ψStar (Z t) - X t)) t :=
    fun t ht ↦ amdStepX_hasDerivAt hψ hR hZc ht
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((continuousOn_grad_of_isMirrorSmoothOn hF).comp
      (hXc.mono Icc_subset_Ici_self) (fun s hs ↦ hX_mem s hs.1)).norm
  have hM_nn : 0 ≤ M := (norm_nonneg (gradient F (X 0))).trans
    (hM (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)))
  have hZ_quad : ∀ s ∈ Icc (0 : ℝ) 1, ‖Z s - Z₀‖ ≤ (M / (2 * R)) * s ^ 2 := fun s hs ↦ by
    rw [hZ_eq_int s hs.1, add_sub_cancel_left]
    have hg_int : IntervalIntegrable gZ volume 0 s :=
      (hgZ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1
    have hconst_int : IntervalIntegrable (fun u : ℝ ↦ (u / R) * M) volume 0 s :=
      ((continuousOn_id.div_const R).mul continuousOn_const).intervalIntegrable_of_Icc hs.1
    have hnorm_le : ‖∫ u in (0 : ℝ)..s, gZ u‖ ≤ ∫ u in (0 : ℝ)..s, (u / R) * M := by
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      refine intervalIntegral.integral_mono_on hs.1 hg_int.norm hconst_int fun u hu ↦ ?_
      dsimp only [gZ]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hu.1 hR.le)]
      exact mul_le_mul_of_nonneg_left
        (hM (mem_image_of_mem _ ⟨hu.1, hu.2.trans hs.2⟩)) (div_nonneg hu.1 hR.le)
    have hint_val : ∫ u in (0 : ℝ)..s, (u / R) * M = (M / (2 * R)) * s ^ 2 := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ ↦ (M / (2 * R)) * x ^ 2) ((u / R) * M) u := fun u _ ↦ by
        have h1 := (hasDerivAt_pow 2 u).const_mul (M / (2 * R))
        refine h1.congr_deriv ?_
        have hRne : R ≠ 0 := hR.ne'
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.div_const R).mul continuous_const).intervalIntegrable 0 s)
      simpa using heq
    exact hnorm_le.trans_eq hint_val
  have hX_quad : ∀ t ∈ Icc (0 : ℝ) 1, ‖X t - X 0‖ ≤ Lψ * (M / (2 * R)) * t ^ 2 := fun t ht ↦ by
    have h1 : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t * v ^ (1 / R)))) volume 0 1 :=
      (amdStepX_integrand_continuousOn hψ hR ht.1
        (hZc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc zero_le_one
    have hconst : X 0 = ∫ _ in (0 : ℝ)..1, gradient ψStar Z₀ := by rw [hX0]; simp
    have hXt : X t = ∫ v in (0 : ℝ)..1, gradient ψStar (Z (t * v ^ (1 / R))) := rfl
    rw [show X t - X 0 = ∫ v in (0 : ℝ)..1,
        (gradient ψStar (Z (t * v ^ (1 / R))) - gradient ψStar Z₀) by
      rw [hXt, hconst, ← intervalIntegral.integral_sub h1 intervalIntegrable_const]]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hle : ∫ v in (0 : ℝ)..1, ‖gradient ψStar (Z (t * v ^ (1 / R))) - gradient ψStar Z₀‖ ≤
        ∫ _ in (0 : ℝ)..1, Lψ * (M / (2 * R)) * t ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (h1.sub intervalIntegrable_const).norm intervalIntegrable_const fun v hv ↦ ?_
      have hmem : t * v ^ (1 / R) ∈ Icc 0 t := mul_rpow_mem_Icc hR ht.1 hv
      have hsq : (t * v ^ (1 / R)) ^ 2 ≤ t ^ 2 :=
        sq_le_sq' (by linarith [hmem.1, ht.1]) hmem.2
      calc ‖gradient ψStar (Z (t * v ^ (1 / R))) - gradient ψStar Z₀‖
          ≤ Lψ * ‖Z (t * v ^ (1 / R)) - Z₀‖ := hψ.lipschitz _ _
        _ ≤ Lψ * ((M / (2 * R)) * (t * v ^ (1 / R)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hZ_quad _ (Icc_subset_Icc_right ht.2 hmem)) hψ.nonneg
        _ ≤ Lψ * ((M / (2 * R)) * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (div_nonneg hM_nn (by positivity))) hψ.nonneg
        _ = Lψ * (M / (2 * R)) * t ^ 2 := (mul_assoc _ _ _).symm
    simpa using hle
  have hX_deriv_zero : HasDerivWithinAt X 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hIci_diff : (Ici (0 : ℝ) \ {0}) = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hIci_diff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ (Lψ * (M / (2 * R))) * t)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_module, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le]
      calc t⁻¹ * ‖X t - X 0‖ ≤ t⁻¹ * (Lψ * (M / (2 * R)) * t ^ 2) :=
            mul_le_mul_of_nonneg_left (hX_quad t (Ioo_subset_Icc_self ht))
              (inv_nonneg.mpr ht.1.le)
        _ = (Lψ * (M / (2 * R))) * t := by
            have htne : t ≠ 0 := ht.1.ne'
            field_simp
    · have hc : Continuous (fun t : ℝ ↦ (Lψ * (M / (2 * R))) * t) :=
        continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  let gX : ℝ → E := fun t ↦ if t = 0 then 0 else (R / t) • (gradient ψStar (Z t) - X t)
  have hgX_lim0 : Tendsto gX (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ (Lψ * M) * t)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      dsimp only [gX]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht.1.ne'), norm_smul,
        Real.norm_of_nonneg (div_nonneg hR.le ht.1.le)]
      have htri : ‖gradient ψStar (Z t) - X t‖ ≤
          ‖gradient ψStar (Z t) - gradient ψStar Z₀‖ + ‖X 0 - X t‖ := by
        simpa [hX0] using norm_sub_le_norm_sub_add_norm_sub (gradient ψStar (Z t))
          (gradient ψStar Z₀) (X t)
      have h1 : ‖gradient ψStar (Z t) - gradient ψStar Z₀‖ ≤ Lψ * (M / (2 * R)) * t ^ 2 :=
        (hψ.lipschitz _ _).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hZ_quad t (Ioo_subset_Icc_self ht))
            hψ.nonneg)
      have h2 : ‖X 0 - X t‖ ≤ Lψ * (M / (2 * R)) * t ^ 2 := by
        rw [norm_sub_rev]; exact hX_quad t (Ioo_subset_Icc_self ht)
      have hsum : ‖gradient ψStar (Z t) - X t‖ ≤ (2 * Lψ * (M / (2 * R))) * t ^ 2 := by linarith
      calc (R / t) * ‖gradient ψStar (Z t) - X t‖
          ≤ (R / t) * ((2 * Lψ * (M / (2 * R))) * t ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hR.le ht.1.le)
        _ = (Lψ * M) * t := by
            have htne : t ≠ 0 := ht.1.ne'
            have hRne : R ≠ 0 := hR.ne'
            field_simp
    · have hc : Continuous (fun t : ℝ ↦ (Lψ * M) * t) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hgX_cont : ContinuousOn gX (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · have hins : (Ici (0 : ℝ)) = insert 0 (Ioi 0) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [ContinuousWithinAt, hins, nhdsWithin_insert, tendsto_sup]
      exact ⟨tendsto_pure_nhds gX 0, by simpa [gX] using hgX_lim0⟩
    · have hgX_Ioi : ContinuousOn (fun s ↦ (R / s) • (gradient ψStar (Z s) - X s)) (Ioi 0) :=
        (continuousOn_const.div continuousOn_id fun s hs ↦ (mem_Ioi.mp hs).ne').smul
          ((hψ.continuous_grad.comp_continuousOn (hZc.mono Ioi_subset_Ici_self)).sub
            (hXc.mono Ioi_subset_Ici_self))
      have hcong : ContinuousOn gX (Ioi 0) := hgX_Ioi.congr fun s hs ↦ by
        simp [gX, (mem_Ioi.mp hs).ne']
      exact (hcong.continuousAt (isOpen_Ioi.mem_nhds ht_pos)).continuousWithinAt
  have hX_deriv_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (gX t) (Ici 0) t := fun t ht ↦ by
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · simpa [gX] using hX_deriv_zero
    · simpa [gX, ht_pos.ne'] using (hX_deriv_pos t ht_pos).hasDerivWithinAt
  have hX_cd : ContDiffOn ℝ 1 X (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hX_deriv_within t ht).differentiableWithinAt,
      hgX_cont.congr fun t ht ↦ (hX_deriv_within t ht).derivWithin
        ((uniqueDiffOn_Ici 0) t ht)⟩
  rw [isAmdSol_iff]
  exact ⟨hX_cd, hZ_cd, hZ0, hX0, hX_mem, hX_deriv_pos, hZ_deriv_pos⟩

/-- Every `IsAmdSol` satisfies the integral representation `Z(t) = Z₀ - ∫_0^t (s/R) ∇F(X(s)) ds`
for all `t ≥ 0`. -/
theorem IsAmdSol.z_eq_integral {LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hsol : IsAmdSol ψStar F R Z₀ X Z) {t : ℝ} (ht : 0 ≤ t) :
    Z t = Z₀ - ∫ s in (0 : ℝ)..t, (s / R) • gradient F (X s) := by
  rcases isAmdSol_iff.mp hsol with ⟨hX_cd, hZ_cd, hZ0, _, hX_mem, _, hZd⟩
  let g : ℝ → E := fun s ↦ -(s / R) • gradient F (X s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_id.div_const R).neg).smul
      ((continuousOn_grad_of_isMirrorSmoothOn hF).comp
        (hX_cd.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦ hX_mem s hs.1)
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hZ_cd.continuousOn.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self))
    (fun s hs ↦ by
      rw [min_eq_left ht] at hs
      exact (hZd s hs.1).hasDerivWithinAt)
    (hg_cont.intervalIntegrable_of_Icc ht)
  rw [hZ0] at hint
  have hneg : ∫ s in (0 : ℝ)..t, g s = -∫ s in (0 : ℝ)..t, (s / R) • gradient F (X s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [g, neg_smul]
  rw [hneg] at hint
  rw [sub_eq_add_neg]
  exact sub_eq_iff_eq_add'.mp hint.symm

/-- Every `IsAmdSol` satisfies the unit-interval representation
`X(t) = ∫_{0}^{1} ∇ψ⋆(Z(t v^{1/R})) dv` for all `t ≥ 0`. -/
theorem IsAmdSol.x_eq_integral_unit {R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    {Lψ : ℝ} (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R)
    (hsol : IsAmdSol ψStar F R Z₀ X Z) {t : ℝ} (ht : 0 ≤ t) :
    X t = ∫ v in (0 : ℝ)..1, gradient ψStar (Z (t * v ^ (1 / R))) := by
  rcases isAmdSol_iff.mp hsol with ⟨hX_cd, hZ_cd, hZ0, hX0, _, hXd, _⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hX0, hZ0]
  let φ : ℝ → E := fun v ↦ v • X (t * v ^ (1 / R))
  have hφ_cont : ContinuousOn φ (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_id.smul (hX_cd.continuousOn.comp ?_ fun v hv ↦
      (mul_rpow_mem_Icc hR ht_pos.le hv).1)
    exact (continuous_const.mul (continuous_rpow_inv hR)).continuousOn
  have hφ_deriv : ∀ v ∈ Ioo (min 0 1) (max 0 1),
      HasDerivWithinAt φ (gradient ψStar (Z (t * v ^ (1 / R)))) (Ioi v) v := fun v hv ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hv
    have hv_pos : 0 < v := hv.1
    let u : ℝ → ℝ := fun w ↦ t * w ^ (1 / R)
    let u' : ℝ → ℝ := fun w ↦ (t / R) * w ^ (1 / R - 1)
    have hu_pos : 0 < u v := mul_pos ht_pos (Real.rpow_pos_of_pos hv_pos _)
    have hu_deriv : HasDerivAt u (u' v) v := by
      have hd := (Real.hasDerivAt_rpow_const (p := 1 / R) (Or.inl hv_pos.ne')).const_mul t
      exact hd.congr_deriv (by dsimp [u']; ring)
    have hXu_deriv : HasDerivAt (fun w ↦ X (u w))
        (u' v • ((R / u v) • (gradient ψStar (Z (u v)) - X (u v)))) v :=
      (hXd (u v) hu_pos).scomp v hu_deriv
    have hprod := (hasDerivAt_id v).smul hXu_deriv
    refine (hprod.congr_deriv ?_).hasDerivWithinAt
    have hcoef : v * (u' v * (R / u v)) = 1 := by
      dsimp only [u, u']
      have hRne : R ≠ 0 := hR.ne'
      have htne : t ≠ 0 := ht_pos.ne'
      have hvrne : v ^ (1 / R) ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
      have hpow : v * v ^ (1 / R - 1) = v ^ (1 / R) := by
        nth_rw 1 [← Real.rpow_one v]
        rw [← Real.rpow_add hv_pos, add_sub_cancel]
      calc v * ((t / R) * v ^ (1 / R - 1) * (R / (t * v ^ (1 / R))))
          = ((v * v ^ (1 / R - 1)) / v ^ (1 / R)) * (t / t) * (R / R) := by ring
        _ = 1 * 1 * 1 := by rw [hpow, div_self hvrne, div_self htne, div_self hRne]
        _ = 1 := by ring
    rw [id_eq, one_smul, smul_smul, smul_smul, mul_assoc, hcoef, one_smul]
    abel
  have hint : IntervalIntegrable (fun v ↦ gradient ψStar (Z (t * v ^ (1 / R)))) volume 0 1 :=
    (amdStepX_integrand_continuousOn hψ hR ht_pos.le
      (hZ_cd.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont hφ_deriv hint
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = X t := by simp [φ]
  rw [hφ1, hφ0, sub_zero] at hftc
  exact hftc.symm

/-- Every `IsAmdSol` satisfies the cleared-denominator weighted-average identity
`t^R X(t) = ∫_0^t R s^{R-1} ∇ψ⋆(Z(s)) ds` for all `t ≥ 0`. -/
theorem IsAmdSol.rpow_smul_x_eq_integral {Lψ R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) (hsol : IsAmdSol ψStar F R Z₀ X Z)
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ R • X t = ∫ s in (0 : ℝ)..t, (R * s ^ (R - 1)) • gradient ψStar (Z s) := by
  rw [hsol.x_eq_integral_unit hψ hR ht]
  exact amdStepX_rpow_smul_eq_integral hψ hR ht
    ((isAmdSol_iff.mp hsol).2.1.continuousOn.mono Icc_subset_Ici_self)

/-- Weighted-average integral formula `X(t) = (R / t^R) • ∫_0^t s^{R-1} ∇ψ⋆(Z(s)) ds`
for `t > 0`. -/
theorem IsAmdSol.x_eq_integral {Lψ R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hR : 0 < R) (hsol : IsAmdSol ψStar F R Z₀ X Z)
    {t : ℝ} (ht : 0 < t) :
    X t = (R / t ^ R) • ∫ s in (0 : ℝ)..t, s ^ (R - 1) • gradient ψStar (Z s) := by
  have hsmul := hsol.rpow_smul_x_eq_integral hψ hR ht.le
  have hint_mul : ∫ s in (0 : ℝ)..t, (R * s ^ (R - 1)) • gradient ψStar (Z s) =
      R • ∫ s in (0 : ℝ)..t, s ^ (R - 1) • gradient ψStar (Z s) := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ (smul_smul R (s ^ (R - 1)) _).symm
  rw [hint_mul] at hsmul
  have htr : t ^ R ≠ 0 := (Real.rpow_pos_of_pos ht R).ne'
  calc X t = (1 / t ^ R) • (t ^ R • X t) := by rw [smul_smul, one_div_mul_cancel htr, one_smul]
    _ = (1 / t ^ R) • (R • ∫ s in (0 : ℝ)..t, s ^ (R - 1) • gradient ψStar (Z s)) := by rw [hsmul]
    _ = (R / t ^ R) • ∫ s in (0 : ℝ)..t, s ^ (R - 1) • gradient ψStar (Z s) := by
      rw [smul_smul, one_div_mul_eq_div]

/-- Uniqueness on `[0, ∞)` of solutions to the accelerated mirror descent ODE. -/
theorem eqOn_of_isAmdSol {Lψ LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X₁ Z₁ X₂ Z₂ : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (h1 : IsAmdSol ψStar F R Z₀ X₁ Z₁) (h2 : IsAmdSol ψStar F R Z₀ X₂ Z₂) :
    EqOn X₁ X₂ (Ici 0) ∧ EqOn Z₁ Z₂ (Ici 0) := by
  have hz_eq : EqOn Z₁ Z₂ (Ici 0) := by
    intro t ht
    let T : ℝ := max t 1
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have hfix1 : EqOn Z₁ (amdIntegralStep ψStar F R Z₀ Z₁) (Icc 0 T) := fun s hs ↦ by
      rw [h1.z_eq_integral hF hs.1, amdIntegralStep]
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      rw [h1.x_eq_integral_unit hψ hR hu.1]
      rfl
    have hfix2 : EqOn Z₂ (amdIntegralStep ψStar F R Z₀ Z₂) (Icc 0 T) := fun s hs ↦ by
      rw [h2.z_eq_integral hF hs.1, amdIntegralStep]
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      rw [h2.x_eq_integral_unit hψ hR hu.1]
      rfl
    have heq1 := eqOn_fixedZ hψ hF hR Z₀ T hT
      ((isAmdSol_iff.mp h1).2.1.continuousOn.mono Icc_subset_Ici_self) hfix1
    have heq2 := eqOn_fixedZ hψ hF hR Z₀ T hT
      ((isAmdSol_iff.mp h2).2.1.continuousOn.mono Icc_subset_Ici_self) hfix2
    exact (heq1 ⟨ht, le_max_left t 1⟩).trans (heq2 ⟨ht, le_max_left t 1⟩).symm
  refine ⟨fun t ht ↦ ?_, hz_eq⟩
  rw [h1.x_eq_integral_unit hψ hR ht, h2.x_eq_integral_unit hψ hR ht]
  exact amdStepX_congr_on_Icc hR ht (hz_eq.mono Icc_subset_Ici_self) ψStar

/-- **Existence and uniqueness for the accelerated mirror descent ODE (`\label{eqn:AMF}`,
Krichene–Bayen–Bartlett Theorem 1)**: for every `R > 0`, `ψStar ∈ IsSmoothConvex`, `F` mirror
smooth on `dualDomain ψStar`, and `Z₀ : E`, there exists a `C^1([0, ∞))` solution `(X, Z)`
unique on `[0, ∞)`. -/
theorem existsUnique_isAmdSol {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) :
    ∃ X Z : ℝ → E, IsAmdSol ψStar F R Z₀ X Z ∧
      ∀ X' Z' : ℝ → E, IsAmdSol ψStar F R Z₀ X' Z' →
        EqOn X' X (Ici 0) ∧ EqOn Z' Z (Ici 0) :=
  ⟨amdStepX ψStar R (globalZ hψ hF hR Z₀), globalZ hψ hF hR Z₀,
    isAmdSol_global hψ hF hR Z₀,
    fun _ _ h' ↦ eqOn_of_isAmdSol hψ hF hR h' (isAmdSol_global hψ hF hR Z₀)⟩

/-- Canonical primal trajectory `X(t)` of the accelerated mirror descent ODE. -/
def amdX (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ p : (ℝ → E) × (ℝ → E), IsAmdSol ψStar F R Z₀ p.1 p.2
    then h.choose.1 t else 0

/-- Defining expression for `amdX`. -/
theorem amdX_def (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (t : ℝ) :
    amdX ψStar F R Z₀ t =
      @dite E (∃ p : (ℝ → E) × (ℝ → E), IsAmdSol ψStar F R Z₀ p.1 p.2)
        (Classical.propDecidable _) (fun h ↦ h.choose.1 t) (fun _ ↦ 0) := by
  rfl

/-- Canonical dual trajectory `Z(t)` of the accelerated mirror descent ODE. -/
def amdZ (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ p : (ℝ → E) × (ℝ → E), IsAmdSol ψStar F R Z₀ p.1 p.2
    then h.choose.2 t else 0

/-- Defining expression for `amdZ`. -/
theorem amdZ_def (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (t : ℝ) :
    amdZ ψStar F R Z₀ t =
      @dite E (∃ p : (ℝ → E) × (ℝ → E), IsAmdSol ψStar F R Z₀ p.1 p.2)
        (Classical.propDecidable _) (fun h ↦ h.choose.2 t) (fun _ ↦ 0) := by
  rfl

/-- `(amdX, amdZ)` solves the accelerated mirror descent ODE. -/
theorem isAmdSol_amd {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) :
    IsAmdSol ψStar F R Z₀ (amdX ψStar F R Z₀) (amdZ ψStar F R Z₀) := by
  classical
  obtain ⟨X, Z, hsol, _⟩ := existsUnique_isAmdSol hψ hF hR Z₀
  have hex : ∃ p : (ℝ → E) × (ℝ → E), IsAmdSol ψStar F R Z₀ p.1 p.2 := ⟨(X, Z), hsol⟩
  have hX : amdX ψStar F R Z₀ = hex.choose.1 := funext fun t ↦ by rw [amdX_def, dite_eq_left hex]
  have hZ : amdZ ψStar F R Z₀ = hex.choose.2 := funext fun t ↦ by rw [amdZ_def, dite_eq_left hex]
  rw [hX, hZ]
  exact hex.choose_spec

/-- Weighted-average integral representation for `amdX` on `[0, t]` (`t > 0`). -/
theorem amdX_eq_integral {Lψ LF R : ℝ} {ψStar F : E → ℝ}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (Z₀ : E) {t : ℝ} (ht : 0 < t) :
    amdX ψStar F R Z₀ t =
      (R / t ^ R) • ∫ s in (0 : ℝ)..t, s ^ (R - 1) • gradient ψStar (amdZ ψStar F R Z₀ s) :=
  (isAmdSol_amd hψ hF hR Z₀).x_eq_integral hψ hR ht

end ExistenceUniqueness

/-! ### Continuous AMD Energy, Derivative Identity, and Rate (`dfn:Lyapunov`, `prop:AMF_value`) -/

section AmdEnergyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isAmdSol_hasDerivWithinAt_z {LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F) (_hR : 0 < R)
    (hsol : IsAmdSol ψStar F R Z₀ X Z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt Z (-(t / R) • gradient F (X t)) (Ici 0) t := by
  rcases isAmdSol_iff.mp hsol with ⟨hX_cd, hZ_cd, _, _, hX_mem, _, hZd⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hZ_diff : DifferentiableOn ℝ Z (Ici 0) := hZ_cd.differentiableOn (by simp)
    have hZ'_cont : ContinuousOn (derivWithin Z (Ici 0)) (Ici 0) :=
      hZ_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
    let gZ : ℝ → E := fun s ↦ -(s / R) • gradient F (X s)
    have hgZ_cont : ContinuousOn gZ (Ici 0) :=
      ((continuousOn_id.div_const R).neg).smul
        ((continuousOn_grad_of_isMirrorSmoothOn hF).comp
          hX_cd.continuousOn fun s hs ↦ hX_mem s hs)
    have hlim_Z' : Tendsto (derivWithin Z (Ici 0)) (𝓝[>] 0) (𝓝 (derivWithin Z (Ici 0) 0)) :=
      (hZ'_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlim_gZ : Tendsto gZ (𝓝[>] 0) (𝓝 (gZ 0)) :=
      (hgZ_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have heq_Ioi : (derivWithin Z (Ici 0)) =ᶠ[𝓝[>] 0] gZ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      exact (hZd s hs_pos).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) s hs_pos.le)
    have h0_eq : derivWithin Z (Ici 0) 0 = gZ 0 :=
      tendsto_nhds_unique (hlim_Z'.congr' heq_Ioi) hlim_gZ
    simpa [gZ, h0_eq] using (hZ_diff 0 self_mem_Ici).hasDerivWithinAt
  · exact (hZd t ht_pos).hasDerivWithinAt

/-- **Time derivative of the continuous AMD energy function**:
for every `w ∈ dualDomain ψStar` and `t ≥ 0` (including `t = 0`),
`V_w'(t) = ((2 - R) t / R) (F(X(t)) - F(w)) + t (F(X(t)) - F(w) + ⟪∇F(X(t)), w - X(t)⟫)`. -/
theorem hasDerivWithinAt_amdEnergy {Lψ LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 0 < R) (hsol : IsAmdSol ψStar F R Z₀ X Z) {w : E} (_hw : w ∈ dualDomain ψStar)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (amdEnergy ψStar F R X Z w)
      (((2 - R) * t / R) * (F (X t) - F w) +
        t * (F (X t) - F w + ⟪gradient F (X t), w - X t⟫_ℝ))
      (Ici 0) t := by
  rcases isAmdSol_iff.mp hsol with ⟨hX_cd, _, _, _, hX_mem, hXd, _⟩
  have hZ_d := isAmdSol_hasDerivWithinAt_z hF hR hsol ht
  have hdual_d : HasDerivWithinAt (fun s ↦ R * dualDivReal ψStar (Z s) w)
      (R * ⟪gradient ψStar (Z t) - w, -(t / R) • gradient F (X t)⟫_ℝ) (Ici 0) t := by
    have hψZ : HasDerivWithinAt (fun s ↦ ψStar (Z s))
        ⟪gradient ψStar (Z t), -(t / R) • gradient F (X t)⟫_ℝ (Ici 0) t :=
      ((hψ.hasFDerivAt (Z t)).comp_hasDerivWithinAt t hZ_d).congr_deriv (by simp)
    have hinnerZ : HasDerivWithinAt (fun s ↦ ⟪w, Z s⟫_ℝ)
        ⟪w, -(t / R) • gradient F (X t)⟫_ℝ (Ici 0) t :=
      ((innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t hZ_d).congr_deriv (by simp)
    have hdiv_d := (hψZ.add_const
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ψStar z : EReal)) w).toReal).sub hinnerZ
    refine ((hdiv_d.const_mul R).congr
      (fun s _ ↦ congrArg (R * ·) (dualDivReal_def ψStar (Z s) w))
      (congrArg (R * ·) (dualDivReal_def ψStar (Z t) w))).congr_deriv ?_
    rw [inner_sub_left]
  have hpow_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / R) (2 * t / R) (Ici 0) t := by
    simpa using (((hasDerivAt_pow 2 t).div_const R).hasDerivWithinAt).congr_deriv (by ring)
  have hRne : R ≠ 0 := hR.ne'
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hX_diff : DifferentiableWithinAt ℝ X (Ici 0) 0 :=
      (hX_cd.differentiableOn (by simp)) 0 self_mem_Ici
    have hFX_d : HasDerivWithinAt (fun s ↦ F (X s) - F w)
        ⟪gradient F (X 0), derivWithin X (Ici 0) 0⟫_ℝ (Ici 0) 0 := by
      have hfd := (isMirrorSmoothOn_hasFDerivAt hF (hX_mem 0 le_rfl)).comp_hasDerivWithinAt 0
        hX_diff.hasDerivWithinAt
      simpa using hfd.sub_const (F w)
    have hmul_d := hpow_d.mul hFX_d
    have hsum_d := hmul_d.add hdual_d
    refine (hsum_d.congr (fun s _ ↦ amdEnergy_def ψStar F R X Z w s)
      (amdEnergy_def ψStar F R X Z w 0)).congr_deriv ?_
    simp
  · have hFX_d : HasDerivWithinAt (fun s ↦ F (X s) - F w)
        ((R / t) * ⟪gradient F (X t), gradient ψStar (Z t) - X t⟫_ℝ) (Ici 0) t := by
      have hfd := (isMirrorSmoothOn_hasFDerivAt hF (hX_mem t ht_pos.le)).comp_hasDerivWithinAt t
        ((hXd t ht_pos).hasDerivWithinAt (s := Ici 0))
      simpa [real_inner_smul_right] using hfd.sub_const (F w)
    have hmul_d := hpow_d.mul hFX_d
    have hsum_d := hmul_d.add hdual_d
    refine (hsum_d.congr (fun s _ ↦ amdEnergy_def ψStar F R X Z w s)
      (amdEnergy_def ψStar F R X Z w t)).congr_deriv ?_
    have htne : t ≠ 0 := ht_pos.ne'
    rw [real_inner_smul_right, real_inner_comm (gradient F (X t)),
      inner_sub_right (gradient F (X t)), inner_sub_right (gradient F (X t)),
      inner_sub_right (gradient F (X t))]
    field_simp
    ring

/-- **Monotonicity of the AMD Lyapunov energy** (`\label{dfn:Lyapunov}`, `R ≥ 2`): if `xStar`
minimizes `F` on `dualDomain ψStar`, then `amdEnergy ψStar F R X Z xStar` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_amdEnergy {Lψ LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 2 ≤ R) (hsol : IsAmdSol ψStar F R Z₀ X Z) {xStar : E}
    (hxStar : xStar ∈ dualDomain ψStar) (hmin : IsMinOn F (dualDomain ψStar) xStar) :
    AntitoneOn (amdEnergy ψStar F R X Z xStar) (Ici 0) := by
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos hR
  let f' : ℝ → ℝ := fun t ↦ ((2 - R) * t / R) * (F (X t) - F xStar) +
    t * (F (X t) - F xStar + ⟪gradient F (X t), xStar - X t⟫_ℝ)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (amdEnergy ψStar F R X Z xStar) (f' t)
      (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_amdEnergy hψ hF hR_pos hsol hxStar ht
  have hcont : ContinuousOn (amdEnergy ψStar F R X Z xStar) (Ici 0) := fun t ht ↦
    (hderiv t ht).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont (f' := f')
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hderiv t ht.le).mono interior_subset
  · rw [interior_Ici] at ht
    have ht_nn : 0 ≤ t := ht.le
    have hX_mem : X t ∈ dualDomain ψStar := (isAmdSol_iff.mp hsol).2.2.2.2.1 t ht_nn
    have hgap_nn : 0 ≤ F (X t) - F xStar := sub_nonneg.mpr (hmin hX_mem)
    have hc_np : (2 - R) * t / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR) ht_nn) hR_pos.le
    have hconv_np : F (X t) - F xStar + ⟪gradient F (X t), xStar - X t⟫_ℝ ≤ 0 := by
      linarith [isMirrorSmoothOn_add_inner_le hF hX_mem hxStar]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hc_np hgap_nn)
      (mul_nonpos_of_nonneg_of_nonpos ht_nn hconv_np)

/-- **Function-value convergence rate for the AMD ODE (`\label{prop:AMF_value}`,
Krichene–Bayen–Bartlett Theorem 2)**: for `R ≥ 2` and a minimizer `xStar ∈ dualDomain ψStar`,
`F(X(t)) - F(xStar) ≤ R^2 D_{ψ⋆}(Z₀, xStar) / t^2` for all `t > 0`. -/
theorem amd_suboptimal_le {Lψ LF R : ℝ} {ψStar F : E → ℝ} {Z₀ : E} {X Z : ℝ → E}
    (hψ : IsSmoothConvex Lψ ψStar) (hF : IsMirrorSmoothOn LF (dualDomain ψStar) F)
    (hR : 2 ≤ R) (hsol : IsAmdSol ψStar F R Z₀ X Z) {xStar : E}
    (hxStar : xStar ∈ dualDomain ψStar) (hmin : IsMinOn F (dualDomain ψStar) xStar)
    {t : ℝ} (ht : 0 < t) :
    F (X t) - F xStar ≤ R ^ 2 * dualDivReal ψStar Z₀ xStar / t ^ 2 := by
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos hR
  have hanti := antitoneOn_amdEnergy hψ hF hR hsol hxStar hmin self_mem_Ici ht.le ht.le
  have h0 : amdEnergy ψStar F R X Z xStar 0 = R * dualDivReal ψStar Z₀ xStar := by
    rw [amdEnergy_def, (isAmdSol_iff.mp hsol).2.2.1]
    simp
  have hdiv_t_nn : 0 ≤ R * dualDivReal ψStar (Z t) xStar :=
    mul_nonneg hR_pos.le (dualDivReal_nonneg hxStar (Z t))
  rw [amdEnergy_def, h0] at hanti
  have hle : (t ^ 2 / R) * (F (X t) - F xStar) ≤ R * dualDivReal ψStar Z₀ xStar := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hR_pos.le (sq_nonneg t))
  have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
  have hRne : R ≠ 0 := hR_pos.ne'
  calc F (X t) - F xStar
      = (R / t ^ 2) * ((t ^ 2 / R) * (F (X t) - F xStar)) := by field_simp
    _ ≤ (R / t ^ 2) * (R * dualDivReal ψStar Z₀ xStar) := hmul
    _ = R ^ 2 * dualDivReal ψStar Z₀ xStar / t ^ 2 := by ring

end AmdEnergyAnalysis

/-! ### Euclidean Specialization: The NAG ODE (`eqn:NAGflow`) -/

section NagOdeSpecialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_half_norm_sq_local :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id := by
  ext x
  have hfd : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring)
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma isSmoothConvex_half_norm_sq_local :
    IsSmoothConvex (1 : ℝ) (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hfd : ∀ x : E, HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    fun x ↦ ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring)
  rw [isSmoothConvex_iff, gradient_half_norm_sq_local]
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa using TauCeti.convexOn_half_mul_norm_sq (H := E) (L := 1) zero_le_one
  · rw [TauCeti.hasLipschitzGrad_iff]
    exact ⟨zero_le_one, hfd, fun x y ↦ by simp⟩

/-- Pointwise evaluation `gradient (fun u ↦ (1 / 2) * ‖u‖ ^ 2) z = z`. -/
theorem gradient_half_norm_sq_apply (z : E) :
    gradient (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z = z := by
  rw [gradient_half_norm_sq_local, id_eq]

omit [CompleteSpace E] in
/-- Effective dual domain of `z ↦ (1 / 2) * ‖z‖ ^ 2` is `Set.univ`. -/
theorem dualDomain_half_norm_sq :
    dualDomain (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = univ := by
  ext y
  simp only [mem_dualDomain_iff, mem_univ, iff_true]
  have h := TauCeti.fenchelConjugate_half_mul_norm_sq (H := E) (L := 1) zero_lt_one y
  have heq : (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x : E ↦ ((((1 : ℝ) / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl
  rw [heq, h]
  exact EReal.coe_ne_top _

/-- Equivalence between `IsNagSol` and `IsAmdSol` for
the Euclidean distance-generating function `ψ⋆(u) = (1 / 2) * ‖u‖ ^ 2`. -/
theorem isNagSol_iff_isAmdSol (f : E → ℝ) (r : ℝ) (x₀ : E) (x z : ℝ → E) :
    IsNagSol f r x₀ x z ↔ IsAmdSol (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f r x₀ x z := by
  rw [isNagSol_iff, isAmdSol_iff]
  simp only [gradient_half_norm_sq_apply, dualDomain_half_norm_sq, mem_univ, implies_true,
    true_and]
  tauto

/-- Uniqueness on `[0, ∞)` of solutions to the NAG ODE. -/
theorem eqOn_of_isNagSol {L r : ℝ} {f : E → ℝ} {x₀ : E} {x₁ z₁ x₂ z₂ : ℝ → E}
    (hf : IsSmoothConvex L f) (hr : 0 < r)
    (h1 : IsNagSol f r x₀ x₁ z₁) (h2 : IsNagSol f r x₀ x₂ z₂) :
    EqOn x₁ x₂ (Ici 0) ∧ EqOn z₁ z₂ (Ici 0) := by
  have hF : IsMirrorSmoothOn L (dualDomain fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f := by
    rw [dualDomain_half_norm_sq]; exact hf.isMirrorSmoothOn_univ
  exact eqOn_of_isAmdSol isSmoothConvex_half_norm_sq_local hF hr
    ((isNagSol_iff_isAmdSol f r x₀ x₁ z₁).mp h1)
    ((isNagSol_iff_isAmdSol f r x₀ x₂ z₂).mp h2)

/-- Existence and uniqueness on `[0, ∞)` of global `C^1([0, ∞))` solutions to the NAG ODE for `f
∈ IsSmoothConvex L` and `r > 0`. -/
theorem existsUnique_isNagSol {L r : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hr : 0 < r) (x₀ : E) :
    ∃ x z : ℝ → E, IsNagSol f r x₀ x z ∧
      ∀ x' z' : ℝ → E, IsNagSol f r x₀ x' z' →
        EqOn x' x (Ici 0) ∧ EqOn z' z (Ici 0) := by
  have hF : IsMirrorSmoothOn L (dualDomain fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f := by
    rw [dualDomain_half_norm_sq]; exact hf.isMirrorSmoothOn_univ
  obtain ⟨x, z, hsol, huniq⟩ := existsUnique_isAmdSol isSmoothConvex_half_norm_sq_local hF hr x₀
  exact ⟨x, z, (isNagSol_iff_isAmdSol f r x₀ x z).mpr hsol,
    fun x' z' h' ↦ huniq x' z' ((isNagSol_iff_isAmdSol f r x₀ x' z').mp h')⟩

/-- Canonical `x`-trajectory of the NAG ODE. -/
def nagX (f : E → ℝ) (r : ℝ) (x₀ : E) (t : ℝ) : E :=
  amdX (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f r x₀ t

/-- Defining identity for `nagX`. -/
theorem nagX_def (f : E → ℝ) (r : ℝ) (x₀ : E) (t : ℝ) :
    nagX f r x₀ t = amdX (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f r x₀ t := by
  rfl

/-- Canonical `z`-trajectory of the NAG ODE. -/
def nagZ (f : E → ℝ) (r : ℝ) (x₀ : E) (t : ℝ) : E :=
  amdZ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f r x₀ t

/-- Defining identity for `nagZ`. -/
theorem nagZ_def (f : E → ℝ) (r : ℝ) (x₀ : E) (t : ℝ) :
    nagZ f r x₀ t = amdZ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f r x₀ t := by
  rfl

/-- `(nagX, nagZ)` solves the NAG ODE. -/
theorem isNagSol_nag {L r : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hr : 0 < r) (x₀ : E) :
    IsNagSol f r x₀ (nagX f r x₀) (nagZ f r x₀) := by
  have hF : IsMirrorSmoothOn L (dualDomain fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) f := by
    rw [dualDomain_half_norm_sq]; exact hf.isMirrorSmoothOn_univ
  exact (isNagSol_iff_isAmdSol f r x₀ _ _).mpr <|
    isAmdSol_amd isSmoothConvex_half_norm_sq_local hF hr x₀

end NagOdeSpecialization

end Papers.arxiv_2602_08618

end
