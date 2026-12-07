module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2606_14955.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Positive Invariance of Ω and Non-Existence of Periodic Orbits

This module formalizes Section 2.2 (Lemma 2.1) of
Blackwood, Nik, and Nik (`arXiv:2606.14955`):

1. **Exponential representation and coordinate positivity**: integral representations for `x(t)`
   and `y(t)` along trajectories of Eq. (2.5), ensuring `x(t) > 0` and `y(t) > 0`.
2. **Diagonal boundary exit flux inequality (Eq. (2.7))**: along `x + y = 1` with `y ≠ 1`,
   `dx/dt + dy/dt = -g - n x - m₀ y - d y^(δ + 1) < 0`.
3. **Positive invariance of `Ω`**: `ODE.IsPositivelyInvariant (planarField p) bioRegion` under
   standing assumptions `(GA)`.
4. **Bendixson–Dulac criterion**: `C¹` regularity on `Ω`, negative Dulac divergence with weight
   `ψ(x, y) = 1 / (x y)`, and non-existence of periodic orbits inside `Ω` via
   `ODE.not_simpleClosed_tangent_of_mul_div_neg`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Continuity and Exponential Integral Representation -/

/-- The macroalgal per-capita growth factor `F(x, y)` is continuous away from `y = 1`. -/
theorem continuousOn_macroFactor (p : ModelParams) :
    ContinuousOn (fun q : ℝ × ℝ ↦ macroFactor p q.1 q.2) {q : ℝ × ℝ | q.2 ≠ 1} := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦
      p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) {q : ℝ × ℝ | q.2 ≠ 1} :=
    ((continuous_const.mul (continuous_const.sub continuous_fst)).sub continuous_const).add
      (continuous_const.mul continuous_snd) |>.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ p.g / (1 - q.2)) {q : ℝ × ℝ | q.2 ≠ 1} :=
    continuousOn_const.div (continuous_const.sub continuous_snd).continuousOn fun q hq ↦
      sub_ne_zero.mpr (Ne.symm hq)
  exact h1.sub h2

/-- For `δ ≥ 0`, the coral per-capita growth factor `G(x, y)` is continuous everywhere. -/
theorem continuousOn_coralFactor {p : ModelParams} (hδ : 0 ≤ p.δ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ coralFactor p q.1 q.2) univ := by
  have hlin : Continuous (fun q : ℝ × ℝ ↦
      p.b - p.m₀ - (p.a + p.b) * q.1 - p.b * q.2) :=
    (((continuous_const.sub continuous_const).sub (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul continuous_snd))
  have hrpow : Continuous (fun q : ℝ × ℝ ↦ p.d * q.2 ^ p.δ) :=
    continuous_const.mul (continuous_snd.rpow_const fun _ ↦ Or.inr hδ)
  exact (hlin.sub hrpow).continuousOn

/-- For `δ ≥ 0`, the planar vector field `planarField p` is continuous away from `y = 1`. -/
theorem continuousOn_planarField {p : ModelParams} (hδ : 0 ≤ p.δ) :
    ContinuousOn (planarField p) {q : ℝ × ℝ | q.2 ≠ 1} :=
  (continuous_fst.continuousOn.mul (continuousOn_macroFactor p)).prodMk
    (continuous_snd.continuousOn.mul ((continuousOn_coralFactor hδ).mono (subset_univ _)))

/-- Exponential representation for the macroalgal coordinate `x(t)` along a solution on `[0, T]`
avoiding `y = 1` (Lemma 2.1(i)). -/
theorem eq_mul_exp_integral_macro_of_hasDerivWithinAt {p : ModelParams} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hy1 : ∀ t ∈ Icc 0 T, (γ t).2 ≠ 1)
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (planarField p (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      (γ t).1 = (γ 0).1 * Real.exp (∫ s in 0..t, macroFactor p (γ s).1 (γ s).2) := by
  intro t ht
  have hg : ContinuousOn (fun s ↦ macroFactor p (γ s).1 (γ s).2) (Icc 0 T) :=
    (continuousOn_macroFactor p).comp hγ_cont hy1
  have hP : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (γ s).1)
        (macroFactor p (γ u).1 (γ u).2 • (γ u).1) (Icc 0 T) u := by
    intro u hu
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hγ_deriv u hu)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', planarField_def,
      smul_eq_mul, mul_comm] using hd
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hP
    ⟨le_rfl, hT⟩ ht
  simpa only [smul_eq_mul, mul_comm] using hsol

/-- Exponential representation for `x(t)` from pointwise differentiability on `[0, T]`. -/
theorem eq_mul_exp_integral_macro {p : ModelParams} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → ℝ × ℝ} (hy1 : ∀ t ∈ Icc 0 T, (γ t).2 ≠ 1)
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ (planarField p (γ t)) t) :
    ∀ t ∈ Icc 0 T,
      (γ t).1 = (γ 0).1 * Real.exp (∫ s in 0..t, macroFactor p (γ s).1 (γ s).2) :=
  eq_mul_exp_integral_macro_of_hasDerivWithinAt hT
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt) hy1
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt)

/-- Exponential representation for the coral coordinate `y(t)` along a solution on `[0, T]` when
`δ ≥ 0` (Lemma 2.1(i)). -/
theorem eq_mul_exp_integral_coral_of_hasDerivWithinAt {p : ModelParams} (hδ : 0 ≤ p.δ)
    {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → ℝ × ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (planarField p (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      (γ t).2 = (γ 0).2 * Real.exp (∫ s in 0..t, coralFactor p (γ s).1 (γ s).2) := by
  intro t ht
  have hg : ContinuousOn (fun s ↦ coralFactor p (γ s).1 (γ s).2) (Icc 0 T) :=
    (continuousOn_coralFactor hδ).comp hγ_cont fun _ _ ↦ mem_univ _
  have hP : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (γ s).2)
        (coralFactor p (γ u).1 (γ u).2 • (γ u).2) (Icc 0 T) u := by
    intro u hu
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hγ_deriv u hu)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', planarField_def,
      smul_eq_mul, mul_comm] using hd
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hP
    ⟨le_rfl, hT⟩ ht
  simpa only [smul_eq_mul, mul_comm] using hsol

/-- Exponential representation for `y(t)` from pointwise differentiability on `[0, T]`. -/
theorem eq_mul_exp_integral_coral {p : ModelParams} (hδ : 0 ≤ p.δ) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → ℝ × ℝ} (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ (planarField p (γ t)) t) :
    ∀ t ∈ Icc 0 T,
      (γ t).2 = (γ 0).2 * Real.exp (∫ s in 0..t, coralFactor p (γ s).1 (γ s).2) :=
  eq_mul_exp_integral_coral_of_hasDerivWithinAt hδ hT
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt)

/-- Strict positivity of both coordinates on `[0, T]` when `x(0) > 0`, `y(0) > 0`, and `y(s) < 1`
on `[0, T]`. -/
theorem pos_of_planarField_sol_on_Icc {p : ModelParams} (hδ : 0 ≤ p.δ) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (planarField p (γ t)) (Icc 0 T) t)
    (hx0 : 0 < (γ 0).1) (hy0 : 0 < (γ 0).2) (hy1 : ∀ s ∈ Icc 0 T, (γ s).2 < 1) :
    ∀ t ∈ Icc 0 T, 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  intro t ht
  have hx := eq_mul_exp_integral_macro_of_hasDerivWithinAt hT hγ_cont
    (fun s hs ↦ (hy1 s hs).ne) hγ_deriv t ht
  have hy := eq_mul_exp_integral_coral_of_hasDerivWithinAt hδ hT hγ_cont hγ_deriv t ht
  exact ⟨hx ▸ mul_pos hx0 (Real.exp_pos _), hy ▸ mul_pos hy0 (Real.exp_pos _)⟩

/-! ### 2. Boundary Exit Flux Inequality (Eq. (2.7)) -/

/-- Exact formula for `dx/dt + dy/dt` along the diagonal boundary `x + y = 1` with `y ≠ 1`
(Eq. (2.7)). -/
theorem planarField_sum_eq_on_diag {p : ModelParams} {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≠ 1) (hxy : x + y = 1) (hδ : 0 ≤ p.δ) :
    (planarField p (x, y)).1 + (planarField p (x, y)).2 =
      -p.g - p.n * x - p.m₀ * y - p.d * y ^ (p.δ + 1) := by
  have hx_eq : x = 1 - y := by linarith
  have h1y_ne : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hpow : y * y ^ p.δ = y ^ (p.δ + 1) := by
    have hne : p.δ + 1 ≠ 0 := by linarith
    rw [Real.rpow_add_one' hy0 hne, mul_comm]
  simp only [planarField_apply, macroFactor_apply, coralFactor_apply]
  have hterm1 : x * (p.g / (1 - y)) = p.g := by
    rw [hx_eq]
    exact mul_div_cancel₀ p.g h1y_ne
  calc x * (p.γ * (1 - x) - p.n + (p.a - p.γ) * y - p.g / (1 - y)) +
        y * (p.b - p.m₀ - (p.a + p.b) * x - p.b * y - p.d * y ^ p.δ)
      = x * (p.γ * (1 - x) - p.n + (p.a - p.γ) * y) - x * (p.g / (1 - y)) +
          y * (p.b * (1 - x - y) - p.m₀ - p.a * x) - p.d * (y * y ^ p.δ) := by ring
    _ = x * (p.γ * y - p.n + (p.a - p.γ) * y) - p.g +
          y * (p.b * 0 - p.m₀ - p.a * x) - p.d * y ^ (p.δ + 1) := by
        rw [hterm1, hpow, show 1 - x - y = 0 by linarith, show 1 - x = y by linarith]
    _ = -p.g - p.n * x - p.m₀ * y - p.d * y ^ (p.δ + 1) := by ring

/-- Strict inward flux inequality `dx/dt + dy/dt < 0` on the diagonal segment `x + y = 1` with
`x ≥ 0`, `y ≥ 0`, and `y ≠ 1` under `(GA)` (Eq. (2.7)). -/
theorem planarField_sum_neg_on_diag {p : ModelParams} (h : GeneralAssumptions p) {x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≠ 1) (hxy : x + y = 1) :
    (planarField p (x, y)).1 + (planarField p (x, y)).2 < 0 := by
  rw [planarField_sum_eq_on_diag hy0 hy1 hxy h.δ_pos.le]
  have h1 : 0 ≤ p.n * x := mul_nonneg h.n_pos.le hx0
  have h2 : 0 ≤ p.m₀ * y := mul_nonneg h.m₀_pos.le hy0
  have h3 : 0 ≤ p.d * y ^ (p.δ + 1) := mul_nonneg h.d_pos.le (Real.rpow_nonneg hy0 _)
  linarith [h.g_pos]

/-! ### 3. Positive Invariance of `Ω` (Lemma 2.1(i)) -/

/-- Any solution of Eq. (2.5) on `[0, T]` starting in `Ω` remains in `Ω` for all
`t ∈ [0, T]` under `(GA)` (Lemma 2.1(i)). -/
theorem mem_bioRegion_of_hasDerivWithinAt_Icc {p : ModelParams} (h : GeneralAssumptions p)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 ∈ bioRegion)
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (planarField p (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, γ t ∈ bioRegion := by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Icc 0 T | γ t ∉ bioRegion}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hnt⟩ := hnot
    exact ⟨t, ht, hnt⟩
  have hS_closed : IsClosed S :=
    hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_bioRegion.isClosed_compl
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0
    rw [h0] at ht₀_mem
    exact ht₀_mem.2 hγ0
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 ht₀_ne0.symm
  have hbefore : ∀ s ∈ Ico 0 t₀, γ s ∈ bioRegion := by
    intro s hs
    by_contra hns
    exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hns⟩)
  have ht₀_clos : γ t₀ ∈ closedBioRegion := by
    rw [← closure_bioRegion_eq]
    have ht₀_in_clos : t₀ ∈ closure (Ico 0 t₀) := by
      rw [closure_Ico ht₀_pos.ne]
      exact right_mem_Icc.mpr ht₀_pos.le
    have hcont_clos : ContinuousOn γ (closure (Ico 0 t₀)) := by
      rw [closure_Ico ht₀_pos.ne]
      exact hγ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2)
    have himg : γ '' closure (Ico 0 t₀) ⊆ closure (γ '' Ico 0 t₀) := hcont_clos.image_closure
    refine closure_mono ?_ (himg ⟨t₀, ht₀_in_clos, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact hbefore s hs
  have hy_lt_one : (γ t₀).2 < 1 := by
    refine lt_of_le_of_ne (by linarith [ht₀_clos.1, ht₀_clos.2.2]) ?_
    intro hy_eq1
    let g₂ : ℝ → ℝ := fun s ↦ (planarField p (γ s)).2
    have hg₂_cont : ContinuousOn g₂ (Icc 0 t₀) :=
      (continuous_snd.comp_continuousOn (hγ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2))).mul
        ((continuousOn_coralFactor h.δ_pos.le).comp
          (hγ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2)) fun _ _ ↦ mem_univ _)
    have hg₂_t₀ : g₂ t₀ < 0 := by
      simp only [g₂, planarField_def, coralFactor_apply, hy_eq1, Real.one_rpow, mul_one, one_mul]
      have hnonneg : 0 ≤ (p.a + p.b) * (γ t₀).1 :=
        mul_nonneg (add_pos h.a_pos h.b_pos).le ht₀_clos.1
      linarith [h.m₀_pos, h.d_pos]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hg₂_cont.continuousWithinAt ⟨ht₀_pos.le, le_rfl⟩) (-g₂ t₀) (neg_pos.mpr hg₂_t₀)
    let t₁ : ℝ := max 0 (t₀ - δ / 2)
    have ht₁_pos : 0 ≤ t₁ := le_max_left _ _
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₀_sub_t₁ : t₀ - t₁ ≤ δ / 2 := by
      have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
      linarith
    have hant : AntitoneOn (fun s ↦ (γ s).2) (Icc t₁ t₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g₂) (convex_Icc t₁ t₀)
        (continuous_snd.comp_continuousOn
          (hγ_cont.mono (Icc_subset_Icc ht₁_pos ht₀_mem.1.2)))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hs_icc : s ∈ Icc 0 T := ⟨ht₁_pos.trans hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩
        have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ_deriv s hs_icc)
        exact hd.mono (interior_subset.trans (Icc_subset_Icc ht₁_pos ht₀_mem.1.2))
      · rw [interior_Icc] at hs
        have hs_sub : s ∈ Icc 0 t₀ := ⟨ht₁_pos.trans hs.1.le, hs.2.le⟩
        have hdist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith [hs.1]
        have habs := abs_lt.mp (hδ_ball hs_sub hdist)
        linarith
    have hle := hant ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
    have ht₁_bio := hbefore t₁ ⟨ht₁_pos, ht₁_lt⟩
    linarith [ht₁_bio.1, ht₁_bio.2.2]
  have hy_lt_one_Icc : ∀ s ∈ Icc 0 t₀, (γ s).2 < 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hy_lt_one
    · exact by linarith [(hbefore s ⟨hs.1, hlt⟩).1, (hbefore s ⟨hs.1, hlt⟩).2.2]
  have hpos_t₀ := pos_of_planarField_sol_on_Icc h.δ_pos.le ht₀_pos.le
    (hγ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2))
    (fun s hs ↦ (hγ_deriv s (Icc_subset_Icc_right ht₀_mem.1.2 hs)).mono
      (Icc_subset_Icc_right ht₀_mem.1.2))
    hγ0.1 hγ0.2.1 hy_lt_one_Icc t₀ ⟨ht₀_pos.le, le_rfl⟩
  have hsum_eq1 : (γ t₀).1 + (γ t₀).2 = 1 := by
    refine le_antisymm ht₀_clos.2.2 ?_
    by_contra hlt
    push Not at hlt
    exact ht₀_mem.2 ⟨hpos_t₀.1, hpos_t₀.2, hlt⟩
  let z : ℝ → ℝ := fun s ↦ (γ s).1 + (γ s).2
  let gz : ℝ → ℝ := fun s ↦ (planarField p (γ s)).1 + (planarField p (γ s)).2
  have hgz_cont : ContinuousOn gz (Icc 0 t₀) := by
    have hpf := (continuousOn_planarField h.δ_pos.le).comp
      (hγ_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2))
      fun s hs ↦ (hy_lt_one_Icc s hs).ne
    exact (continuous_fst.comp_continuousOn hpf).add (continuous_snd.comp_continuousOn hpf)
  have hgz_t₀ : gz t₀ < 0 :=
    planarField_sum_neg_on_diag h hpos_t₀.1.le hpos_t₀.2.le hy_lt_one.ne hsum_eq1
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hgz_cont.continuousWithinAt ⟨ht₀_pos.le, le_rfl⟩) (-gz t₀) (neg_pos.mpr hgz_t₀)
  let t₁ : ℝ := max 0 (t₀ - δ / 2)
  have ht₁_pos : 0 ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
  have ht₀_sub_t₁ : t₀ - t₁ ≤ δ / 2 := by
    have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
    linarith
  have hant_z : AntitoneOn z (Icc t₁ t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := gz) (convex_Icc t₁ t₀)
      ((continuous_fst.comp_continuousOn
          (hγ_cont.mono (Icc_subset_Icc ht₁_pos ht₀_mem.1.2))).add
        (continuous_snd.comp_continuousOn
          (hγ_cont.mono (Icc_subset_Icc ht₁_pos ht₀_mem.1.2))))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hs_icc : s ∈ Icc 0 T := ⟨ht₁_pos.trans hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ_deriv s hs_icc)
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ_deriv s hs_icc)
      exact (hd1.add hd2).mono (interior_subset.trans (Icc_subset_Icc ht₁_pos ht₀_mem.1.2))
    · rw [interior_Icc] at hs
      have hs_sub : s ∈ Icc 0 t₀ := ⟨ht₁_pos.trans hs.1.le, hs.2.le⟩
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        linarith [hs.1]
      have habs := abs_lt.mp (hδ_ball hs_sub hdist)
      linarith
  have hle_z := hant_z ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
  have ht₁_bio := hbefore t₁ ⟨ht₁_pos, ht₁_lt⟩
  linarith [ht₁_bio.2.2, show z t₀ = 1 from hsum_eq1]

/-- Pointwise-differentiable version of `mem_bioRegion_of_hasDerivWithinAt_Icc`. -/
theorem mem_bioRegion_of_hasDerivAt_Icc {p : ModelParams} (h : GeneralAssumptions p)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 ∈ bioRegion)
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ (planarField p (γ t)) t) :
    ∀ t ∈ Icc 0 T, γ t ∈ bioRegion :=
  mem_bioRegion_of_hasDerivWithinAt_Icc h hγ0
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt)

/-- Positive invariance of `Ω` (`bioRegion`) under `(GA)` (Lemma 2.1(i)). -/
theorem isPositivelyInvariant_bioRegion {p : ModelParams} (h : GeneralAssumptions p) :
    ODE.IsPositivelyInvariant (planarField p) bioRegion := by
  intro x hx hx0 t ht
  have hloc := hx.restrict_Icc ht
  exact mem_bioRegion_of_hasDerivWithinAt_Icc h hx0 hloc.continuousOn
    (fun s hs ↦ hloc.hasDerivWithinAt hs) t ⟨ht, le_rfl⟩

/-! ### 4. Dulac Divergence and Non-Existence of Periodic Orbits (Lemma 2.1(ii)) -/

/-- Exact divergence of the Dulac-rescaled field `(1/(x y)) V(x, y)` on `Ω`
(Lemma 2.1(ii)). -/
theorem dulac_divergence_eq (p : ModelParams) {x y : ℝ} (hq : (x, y) ∈ bioRegion) :
    deriv (fun s ↦ (1 / (s * y)) * (planarField p (s, y)).1) x +
      deriv (fun t ↦ (1 / (x * t)) * (planarField p (x, t)).2) y =
      -p.γ / y - (p.b + p.δ * p.d * y ^ (p.δ - 1)) / x := by
  obtain ⟨hx0, hy0, _⟩ := hq
  have hd1 : HasDerivAt (fun s ↦ (1 / (s * y)) * (planarField p (s, y)).1) (-p.γ / y) x := by
    have hev : (fun s ↦ (1 / (s * y)) * (planarField p (s, y)).1) =ᶠ[𝓝 x]
        (fun s ↦ (p.γ * (1 - s) - p.n + (p.a - p.γ) * y - p.g / (1 - y)) / y) := by
      filter_upwards [eventually_ne_nhds hx0.ne'] with s hs
      simp only [planarField_apply, macroFactor_apply]
      field_simp [hs, hy0.ne']
    have hd_lin : HasDerivAt
        (fun s ↦ (p.γ * (1 - s) - p.n + (p.a - p.γ) * y - p.g / (1 - y)) / y)
        (-p.γ / y) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ p.γ * (1 - s)) (-p.γ) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul p.γ
      have h2 : HasDerivAt (fun s : ℝ ↦ p.γ * (1 - s) - p.n + (p.a - p.γ) * y - p.g / (1 - y))
          (-p.γ) x :=
        ((h1.sub_const p.n).add_const ((p.a - p.γ) * y)).sub_const (p.g / (1 - y))
      exact h2.div_const y
    exact hd_lin.congr_of_eventuallyEq hev
  have hd2 : HasDerivAt (fun t ↦ (1 / (x * t)) * (planarField p (x, t)).2)
      (-(p.b + p.δ * p.d * y ^ (p.δ - 1)) / x) y := by
    have hev : (fun t ↦ (1 / (x * t)) * (planarField p (x, t)).2) =ᶠ[𝓝 y]
        (fun t ↦ (p.b - p.m₀ - (p.a + p.b) * x - p.b * t - p.d * t ^ p.δ) / x) := by
      filter_upwards [eventually_ne_nhds hy0.ne'] with t ht
      simp only [planarField_apply, coralFactor_apply]
      field_simp [hx0.ne', ht]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ p.d * t ^ p.δ) (p.d * (p.δ * y ^ (p.δ - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul p.d
    have hd_tot : HasDerivAt
        (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * x - p.b * t - p.d * t ^ p.δ)
        (-(p.b + p.δ * p.d * y ^ (p.δ - 1))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * x - p.b * t) (-p.b) y := by
        simpa [sub_eq_add_neg] using
          (((hasDerivAt_id y).const_mul (-p.b)).add_const (p.b - p.m₀ - (p.a + p.b) * x))
      refine (hlin.sub hd_pow).congr_deriv ?_
      ring
    exact (hd_tot.div_const x).congr_of_eventuallyEq hev
  rw [hd1.deriv, hd2.deriv]
  ring

/-- Strict negativity of the Dulac divergence on `Ω` under `(GA)` (Lemma 2.1(ii)). -/
theorem dulac_divergence_neg {p : ModelParams} (h : GeneralAssumptions p) {x y : ℝ}
    (hq : (x, y) ∈ bioRegion) :
    deriv (fun s ↦ (1 / (s * y)) * (planarField p (s, y)).1) x +
      deriv (fun t ↦ (1 / (x * t)) * (planarField p (x, t)).2) y < 0 := by
  rw [dulac_divergence_eq p hq, neg_div]
  obtain ⟨hx0, hy0, _⟩ := hq
  have h1 : 0 < p.γ / y := div_pos h.γ_pos hy0
  have hpow : 0 < y ^ (p.δ - 1) := Real.rpow_pos_of_pos hy0 _
  have h2 : 0 < (p.b + p.δ * p.d * y ^ (p.δ - 1)) / x := by
    refine div_pos ?_ hx0
    have : 0 < p.δ * p.d * y ^ (p.δ - 1) := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
    linarith [h.b_pos]
  linarith

/-- The planar vector field `planarField p` is `C¹` on `Ω` (Lemma 2.1(ii)). -/
theorem contDiffOn_planarField_bioRegion (p : ModelParams) :
    ContDiffOn ℝ 1 (planarField p) bioRegion := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (planarField p q).1) bioRegion := by
    simp only [planarField_def, macroFactor_apply]
    refine contDiff_fst.contDiffOn.mul ?_
    have hpoly : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) bioRegion :=
      (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const).add
        (contDiff_const.mul contDiff_snd)).contDiffOn
    have hdiv : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ p.g / (1 - q.2)) bioRegion :=
      contDiffOn_const.div (contDiff_const.sub contDiff_snd).contDiffOn fun q hq ↦ by
        linarith [hq.1, hq.2.2]
    exact hpoly.sub hdiv
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (planarField p q).2) bioRegion := by
    simp only [planarField_def, coralFactor_apply]
    refine contDiff_snd.contDiffOn.mul ?_
    have hpoly : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        p.b - p.m₀ - (p.a + p.b) * q.1 - p.b * q.2) bioRegion :=
      (((contDiff_const.sub contDiff_const).sub (contDiff_const.mul contDiff_fst)).sub
        (contDiff_const.mul contDiff_snd)).contDiffOn
    have hrpow : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ p.d * q.2 ^ p.δ) bioRegion := fun q hq ↦
      (contDiffAt_const.mul
        ((Real.contDiffAt_rpow_const_of_ne (n := 1) hq.2.1.ne').comp q
          contDiff_snd.contDiffAt)).contDiffWithinAt
    exact hpoly.sub hrpow
  exact h1.prodMk h2

/-- The Dulac weight `ψ(x, y) = 1 / (x y)` is `C¹` on `Ω` (Lemma 2.1(ii)). -/
theorem contDiffOn_dulacWeight_bioRegion :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ 1 / (q.1 * q.2)) bioRegion :=
  contDiffOn_const.div (contDiff_fst.mul contDiff_snd).contDiffOn fun _ hq ↦
    mul_ne_zero hq.1.ne' hq.2.1.ne'

private def complexBioRegion : Set ℂ :=
  {z : ℂ | (z.re, z.im) ∈ bioRegion}

private lemma isOpen_complexBioRegion : IsOpen complexBioRegion :=
  isOpen_bioRegion.preimage (Complex.continuous_re.prodMk Complex.continuous_im)

private lemma filledHull_complexBioRegion_eq :
    filledHull complexBioRegion = complexBioRegion := by
  refine TauCeti.filledHull_eq_self ?_ ?_
  · let H₁ : Set ℂ := {z : ℂ | z.re ≤ 0}
    let H₂ : Set ℂ := {z : ℂ | z.im ≤ 0}
    let H₃ : Set ℂ := {z : ℂ | 1 ≤ z.re + z.im}
    have hcompl : complexBioRegionᶜ = (H₁ ∪ H₂) ∪ H₃ := by
      ext z
      simp only [complexBioRegion, mem_compl_iff, mem_bioRegion_iff, mem_union, mem_ofPred_eq,
        H₁, H₂, H₃]
      constructor
      · intro h
        by_cases h1 : z.re ≤ 0
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : z.im ≤ 0
          · exact Or.inl (Or.inr h2)
          · right
            by_contra h3
            exact h ⟨not_le.mp h1, not_le.mp h2, not_le.mp h3⟩
      · rintro ((h1 | h2) | h3) ⟨hx, hy, hxy⟩ <;> linarith
    have hH₁ : IsPreconnected H₁ := by
      refine Convex.isPreconnected ?_
      rintro u hu v hv a b ha hb _
      simp only [H₁, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hu hv ⊢
      nlinarith
    have hH₂ : IsPreconnected H₂ := by
      refine Convex.isPreconnected ?_
      rintro u hu v hv a b ha hb _
      simp only [H₂, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hu hv ⊢
      nlinarith
    have hH₃ : IsPreconnected H₃ := by
      refine Convex.isPreconnected ?_
      rintro u hu v hv a b ha hb _
      simp only [H₃, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero] at hu hv ⊢
      nlinarith
    rw [hcompl]
    refine (hH₁.union (0 : ℂ) (by simp [H₁]) (by simp [H₂]) hH₂).union (⟨-1, 2⟩ : ℂ)
      (Or.inl (by simp [H₁])) (by simp [H₃]; norm_num) hH₃
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    let n : ℕ := Nat.floor (max R 0) + 1
    have hn_mem : (-(n : ℝ) : ℂ) ∈ complexBioRegionᶜ := by
      simp only [complexBioRegion, mem_compl_iff, mem_bioRegion_iff, mem_ofPred_eq]
      rintro ⟨hlt, _⟩
      have hre : ((-(n : ℝ) : ℂ)).re = -(n : ℝ) := by simp
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdist := hR hn_mem
    have hnorm : ‖(-(n : ℝ) : ℂ)‖ = (n : ℝ) := by simp
    rw [Metric.mem_closedBall, dist_zero_right, hnorm] at hdist
    have hle : max R 0 < (n : ℝ) := by
      simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max R 0)
    linarith [le_max_left R 0]

private lemma fderiv_re_eq_deriv (f : ℂ → ℝ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z 1 = deriv (fun s : ℝ ↦ f ⟨s, z.im⟩) z.re := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + ((s - z.re : ℝ) : ℂ)) 1 z.re := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((s - z.re : ℝ) : ℂ)) 1 z.re := by
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re
        ((hasDerivAt_id z.re).sub_const z.re) using 1
      · funext s
        simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    simpa using h1.const_add z
  have hcomp : HasDerivAt (fun s : ℝ ↦ f ⟨s, z.im⟩) (fderiv ℝ f z 1) z.re := by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq z.re hline (by simp)
    convert h using 2
    congr 1
    apply Complex.ext <;> simp
  exact hcomp.deriv.symm

private lemma fderiv_I_eq_deriv (f : ℂ → ℝ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z Complex.I = deriv (fun t : ℝ ↦ f ⟨z.re, t⟩) z.im := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + ((t - z.im : ℝ) : ℂ) * Complex.I) Complex.I z.im := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t - z.im : ℝ) : ℂ) * Complex.I) Complex.I z.im := by
      convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im
        ((hasDerivAt_id z.im).sub_const z.im)).mul_const Complex.I using 1
      · funext t
        simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    simpa using h1.const_add z
  have hcomp : HasDerivAt (fun t : ℝ ↦ f ⟨z.re, t⟩) (fderiv ℝ f z Complex.I) z.im := by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq z.im hline (by simp)
    convert h using 2
    congr 1
    apply Complex.ext <;> simp
  exact hcomp.deriv.symm

/-- Non-existence of periodic orbits of Eq. (2.5) inside `Ω` under `(GA)`
(Lemma 2.1(ii)). -/
theorem no_periodic_orbit_in_bioRegion {p : ModelParams} (h : GeneralAssumptions p)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) (hsol : ∀ t, HasDerivAt γ (planarField p (γ t)) t) :
    ¬ ∀ t, γ t ∈ bioRegion := by
  intro hmem
  let toProd : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let B : ℂ → ℝ := fun z ↦ 1 / (z.re * z.im)
  let X : ℂ → ℝ := fun z ↦ (planarField p (z.re, z.im)).1
  let Y : ℂ → ℝ := fun z ↦ (planarField p (z.re, z.im)).2
  have hB : ContDiffOn ℝ 1 B complexBioRegion :=
    contDiffOn_dulacWeight_bioRegion.comp toProd.contDiff.contDiffOn fun _ hz ↦ hz
  have hV_c1 : ContDiffOn ℝ 1 (fun z : ℂ ↦ planarField p (z.re, z.im)) complexBioRegion :=
    (contDiffOn_planarField_bioRegion p).comp toProd.contDiff.contDiffOn fun _ hz ↦ hz
  have hX : ContDiffOn ℝ 1 X complexBioRegion :=
    contDiff_fst.contDiffOn.comp hV_c1 fun _ _ ↦ mem_univ _
  have hY : ContDiffOn ℝ 1 Y complexBioRegion :=
    contDiff_snd.contDiffOn.comp hV_c1 fun _ _ ↦ mem_univ _
  have hdiv : ∀ z ∈ complexBioRegion,
      fderiv ℝ (fun w ↦ B w * X w) z 1 + fderiv ℝ (fun w ↦ B w * Y w) z Complex.I < 0 := by
    intro z hz
    have hd1 : DifferentiableAt ℝ (fun w ↦ B w * X w) z :=
      ((hB.mul hX).differentiableOn (by decide)).differentiableAt
        (isOpen_complexBioRegion.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ (fun w ↦ B w * Y w) z :=
      ((hB.mul hY).differentiableOn (by decide)).differentiableAt
        (isOpen_complexBioRegion.mem_nhds hz)
    rw [fderiv_re_eq_deriv _ z hd1, fderiv_I_eq_deriv _ z hd2]
    exact dulac_divergence_neg h hz
  let γℂ : ℝ → ℂ := fun t ↦ ⟨(γ t).1, (γ t).2⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hpf_cont : Continuous (fun t ↦ planarField p (γ t)) :=
    (continuousOn_planarField h.δ_pos.le).comp_continuous hγ_cont fun t ↦ by
      obtain ⟨hx, _, hxy⟩ := hmem t
      intro hy1
      linarith
  have hγℂ_ac : AbsolutelyContinuousOnInterval γℂ 0 T :=
    ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hT.le
      (fun t _ ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)⟩)
      (continuous_fst.comp hpf_cont).continuousOn
      (continuous_snd.comp hpf_cont).continuousOn
  have hclosed : γℂ 0 = γℂ T := by
    have hp0 := hper 0
    rw [zero_add] at hp0
    simp [γℂ, hp0]
  have hinjℂ : InjOn γℂ (Ico 0 T) := fun s hs t ht heq ↦
    hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq))
  have hregion : filledHull (γℂ '' uIcc 0 T) ⊆ complexBioRegion := by
    rw [← filledHull_complexBioRegion_eq]
    exact TauCeti.filledHull_mono fun _ ⟨t, _, hqt⟩ ↦ hqt ▸ hmem t
  refine ODE.not_simpleClosed_tangent_of_mul_div_neg isOpen_complexBioRegion hB hX hY hdiv
    hT hγℂ_ac hclosed hinjℂ hregion ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t _ ↦ ?_
  have hd_re : HasDerivAt (fun s ↦ (γ s).1) (X (γℂ t)) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
  have hd_im : HasDerivAt (fun s ↦ (γ s).2) (Y (γℂ t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
  have hd_c : HasDerivAt γℂ ⟨X (γℂ t), Y (γℂ t)⟩ t := by
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_re).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_im).mul_const Complex.I)
    convert hsum using 2
    · funext s
      apply Complex.ext <;> simp [γℂ, Complex.ofRealCLM_apply]
    · simp [Complex.ofRealCLM_apply]
    · simp [Complex.ofRealCLM_apply]
  rw [hd_c.deriv]
  ring

/-- **Lemma 2.1**: Under `(GA)`, the biologically relevant region `Ω` is
positively invariant for Eq. (2.5) and contains no periodic orbit of the system. -/
theorem lem_dulac {p : ModelParams} (h : GeneralAssumptions p) :
    ODE.IsPositivelyInvariant (planarField p) bioRegion ∧
      ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T → InjOn γ (Ico 0 T) →
        (∀ t, HasDerivAt γ (planarField p (γ t)) t) → ¬ ∀ t, γ t ∈ bioRegion :=
  ⟨isPositivelyInvariant_bioRegion h, fun _ _ hT hper hinj hsol ↦
    no_periodic_orbit_in_bioRegion h hT hper hinj hsol⟩

end

end Papers.arxiv_2606_14955
