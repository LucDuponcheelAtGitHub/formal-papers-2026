module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17097.F1InvariantF3Linear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# `F₁`-Invariant `F₃`-Solitons: Phase Portraits and Theorem 6.5 (Section 6)

This module formalizes the second half of Section 6 of Belli–López (`arXiv:2605.17097`):

* **Extrinsic `F₃`-soliton phase systems Eqs. (29) and (30)**:
  equivalence (`extrinsic_f3_iff_fase2`), desingularization (`fase3_reparam_of_fase2`),
  equilibria `P₁ = (0, π/2)`, `P₂ = (0, -π/2)` (`fase3Field_eq_zero_iff`), Jacobian matrix
  `fase3Jacobian` (`hasFDerivAt_fase3Field`, `fase3Jacobian_P1`, `fase3Jacobian_P2`).
* **Intrinsic `F₃`-soliton phase systems Eqs. (31) and (32)**:
  equivalence (`thm_f1_inv_f3_intrinsic_iff_fase4`), equilibria `Q₁ = (1, π/2)`,
  `Q₂ = (-1, -π/2)` (`fase5Field_eq_zero_iff`), Jacobian matrix `fase5Jacobian`
  (`hasFDerivAt_fase5Field`, `fase5Jacobian_Q1`, `fase5Jacobian_Q2`), non-geometricity of
  `Q₁, Q₂` (`fase5_equilibria_not_geometric`), and vertical-tangency identity
  (`intrinsic_f3_vertical_tangency_u_eq`).
* **Theorem 6.5**: global ODE existence for Eq. (32) (`exists_global_solution_fase5`),
  no horizontal plane solutions (`thm_f1_inv_f3_intrinsic_no_horizontal_plane`), existence of
  generating curves reaching a non-extendable vertical tangency in finite arc length
  (`thm_f1_inv_f3_intrinsic_finite_vertical_tangency`), existence of entire graph solutions
  over the `y`-axis (`thm_f1_inv_f3_intrinsic_entire_graph`), and the combined Theorem 6.5
  statement (`thm_f1_inv_f3_intrinsic_classification`).

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Real Set Filter
open scoped Topology NNReal

namespace Papers.arxiv_2605_17097

/-! ### Auxiliary calculus and ODE helpers -/

private theorem hasDerivAt_scaled_u {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ y r * exp (-z r))
      (cos (θ s) - y s * exp (-z s) * sin (θ s)) s := by
  obtain ⟨_, hy, hz, _⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have h1 := (hy s hs).mul (hz s hs).neg.exp
  have hc : exp (z s) * exp (-z s) = 1 := by rw [← exp_add]; simp
  convert h1 using 1
  linear_combination -(cos (θ s) * hc)

private theorem eq_const_of_hasDerivAt_zero'' {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ :=
  hI_conv.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [fderivWithin_of_isOpen hI_open hs, (hf s hs).hasFDerivAt.fderiv]
      ext
      simp)
    hs₁ hs₂

private theorem le_const_of_deriv_neg_at_eq {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ τ : ℝ, DifferentiableAt ℝ f τ) (h0 : f 0 ≤ c)
    (hneg : ∀ τ : ℝ, 0 ≤ τ → f τ = c → deriv f τ < 0) :
    ∀ τ : ℝ, 0 ≤ τ → f τ ≤ c := by
  intro τ hτ
  by_contra hlt
  push Not at hlt
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  let A : Set ℝ := {t ∈ Icc 0 τ | f t ≤ c}
  have hA_bdd : BddAbove A := ⟨τ, fun t ht ↦ ht.1.2⟩
  have ht₀_mem : sSup A ∈ A :=
    (isClosed_Icc.inter (isClosed_le hcont continuous_const)).csSup_mem ⟨0, ⟨le_rfl, hτ⟩, h0⟩ hA_bdd
  set t₀ : ℝ := sSup A
  have ht₀_lt : t₀ < τ := lt_of_le_of_ne ht₀_mem.1.2 (fun heq ↦ by linarith [ht₀_mem.2, heq ▸ hlt])
  have hgt : ∀ t ∈ Ioc t₀ τ, c < f t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    linarith [le_csSup hA_bdd (⟨⟨le_trans ht₀_mem.1.1 ht.1.le, ht.2⟩, hle⟩ : t ∈ A), ht.1]
  have hft₀ : f t₀ = c := by
    refine le_antisymm ht₀_mem.2 ?_
    by_contra hlt'
    push Not at hlt'
    have hmem : ∀ᶠ t in 𝓝[>] t₀, t ∈ Ioc t₀ τ ∧ f t < c :=
      Filter.inter_mem (Ioc_mem_nhdsGT ht₀_lt)
        (nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds hlt')))
    obtain ⟨t, ht1, ht2⟩ := hmem.exists
    linarith [hgt t ht1]
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (τ - t₀) ∧ slope f t₀ (t₀ + t) < 0 := by
    have h2 := (hf t₀).hasDerivAt.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (hneg t₀ ht₀_mem.1.1 hft₀))
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀_lt), h2] with t ht1 ht2
    refine ⟨ht1, ?_⟩
    rw [slope_def_field]
    simpa [smul_eq_mul, add_sub_cancel_left, div_eq_inv_mul] using ht2
  obtain ⟨t, ht1, ht2⟩ := hev_neg.exists
  rw [slope_def_field, add_sub_cancel_left, div_lt_iff₀ ht1.1, zero_mul] at ht2
  linarith [hgt (t₀ + t) ⟨by linarith [ht1.1], by linarith [ht1.2]⟩, hft₀]

private theorem hasDerivAt_integral_cos {θ : ℝ → ℝ} (hθ : Continuous θ) (τ : ℝ) :
    HasDerivAt (fun t ↦ ∫ r in (0 : ℝ)..t, cos (θ r)) (cos (θ τ)) τ :=
  intervalIntegral.integral_hasDerivAt_right
    ((Real.continuous_cos.comp hθ).intervalIntegrable 0 τ)
    ((Real.continuous_cos.comp hθ).stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 τ))
    (Real.continuous_cos.comp hθ).continuousAt

private theorem hasDerivAt_integral_sin_mul_cos {θ : ℝ → ℝ} (hθ : Continuous θ) (τ : ℝ) :
    HasDerivAt (fun t ↦ ∫ r in (0 : ℝ)..t, sin (θ r) * cos (θ r)) (sin (θ τ) * cos (θ τ)) τ :=
  intervalIntegral.integral_hasDerivAt_right
    (((Real.continuous_sin.comp hθ).mul (Real.continuous_cos.comp hθ)).intervalIntegrable 0 τ)
    (((Real.continuous_sin.comp hθ).mul (Real.continuous_cos.comp hθ)).stronglyMeasurableAtFilter
      MeasureTheory.volume (𝓝 τ))
    ((Real.continuous_sin.comp hθ).mul (Real.continuous_cos.comp hθ)).continuousAt

private theorem surjective_of_deriv_ge_pos {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ τ : ℝ, HasDerivAt f (f' τ) τ) (hge : ∀ τ : ℝ, c ≤ f' τ) :
    Function.Surjective f := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun τ ↦ (hf τ).continuousAt
  have hg_mono : Monotone (fun τ ↦ f τ - c * τ) := monotone_of_deriv_nonneg
    (fun τ ↦ ((hf τ).fun_sub ((hasDerivAt_id' τ).const_mul c)).differentiableAt)
    (fun τ ↦ by
      have hd : HasDerivAt (fun r ↦ f r - c * r) (f' τ - c) τ := by
        simpa using (hf τ).fun_sub ((hasDerivAt_id' τ).const_mul c)
      rw [hd.deriv]; linarith [hge τ])
  intro r
  let M : ℝ := (|r - f 0| + 1) / c
  have hM : 0 < M := by positivity
  have h1 : f (-M) ≤ r := by
    have hle := hg_mono (neg_nonpos.mpr hM.le)
    have hM_mul : c * M = |r - f 0| + 1 := mul_div_cancel₀ _ hc.ne'
    have := neg_abs_le (r - f 0)
    linarith
  have h2 : r ≤ f M := by
    have hle := hg_mono hM.le
    have hM_mul : c * M = |r - f 0| + 1 := mul_div_cancel₀ _ hc.ne'
    have := le_abs_self (r - f 0)
    linarith
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨h1, h2⟩
  exact ⟨τ, hτ⟩

/-! ### Part A: Extrinsic `F₃`-soliton dynamical systems Eqs. (29) and (30) -/

/-- The autonomous planar vector field of Eq. (29) for extrinsic `F₁`-invariant
`F₃`-solitons: `(u', θ') = (cos θ - u sin θ, u tan θ - 1 - cos θ)`. -/
def fase2Field (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos p.2 - p.1 * sin p.2, p.1 * tan p.2 - 1 - cos p.2)

theorem fase2Field_def :
    fase2Field = fun p ↦ (cos p.2 - p.1 * sin p.2, p.1 * tan p.2 - 1 - cos p.2) := by rfl

@[simp] theorem fase2Field_apply (u θ : ℝ) :
    fase2Field (u, θ) = (cos θ - u * sin θ, u * tan θ - 1 - cos θ) := by rfl

/-- The desingularized planar vector field of Eq. (30) obtained from Eq. (29)
via `dτ = ds / cos θ`. -/
def fase3Field (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2, p.1 * sin p.2 - cos p.2 - cos p.2 ^ 2)

theorem fase3Field_def :
    fase3Field = fun p ↦
      (cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2, p.1 * sin p.2 - cos p.2 - cos p.2 ^ 2) := by rfl

@[simp] theorem fase3Field_apply (u θ : ℝ) :
    fase3Field (u, θ) = (cos θ ^ 2 - u * sin θ * cos θ, u * sin θ - cos θ - cos θ ^ 2) := by rfl

/-- Away from vertical tangencies (`cos (θ s) ≠ 0`), an `F₁`-invariant surface is an extrinsic
`F₃`-soliton iff `(u, θ)` with `u(s) = y(s) e^{-z(s)}` solves Eq. (29). -/
theorem extrinsic_f3_iff_fase2 {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) (hcos : ∀ s ∈ I, cos (θ s) ≠ 0) :
    IsExtrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) ↔
      ∀ s ∈ I,
        HasDerivAt (fun r ↦ y r * exp (-z r)) (fase2Field (y s * exp (-z s), θ s)).1 s ∧
        HasDerivAt θ (fase2Field (y s * exp (-z s), θ s)).2 s := by
  rw [prop_f1_inv_f3_extrinsic_iff h]
  obtain ⟨_, _, _, hθ⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  constructor
  · intro hode s hs
    refine ⟨by simpa [fase2Field_apply] using hasDerivAt_scaled_u h hs, ?_⟩
    have hc := hcos s hs
    have hd : deriv θ s = y s * exp (-z s) * tan (θ s) - 1 - cos (θ s) := by
      rw [tan_eq_sin_div_cos]
      apply mul_right_cancel₀ hc
      have h1 := hode s hs
      field_simp [hc]
      linarith
    simpa [fase2Field_apply, hd] using (hθ s hs).hasDerivAt
  · intro hsys s hs
    have hc := hcos s hs
    have h2 := (hsys s hs).2.deriv
    simp only [fase2Field_apply, tan_eq_sin_div_cos] at h2
    rw [h2]
    field_simp [hc]

/-- Desingularization of Eq. (29) by Eq. (30): if `τ ↦ (u τ, θ τ)` solves
Eq. (30) on `J` and `s'(τ) = cos (θ τ) ≠ 0`, then reparametrizing by a local inverse
`τinv : I → J` of `s` yields a solution of Eq. (29) on `I`. -/
theorem fase3_reparam_of_fase2 {J I : Set ℝ} {u θ s τinv : ℝ → ℝ}
    (hI_open : IsOpen I)
    (hu : ∀ τ ∈ J, HasDerivAt u (fase3Field (u τ, θ τ)).1 τ)
    (hθ : ∀ τ ∈ J, HasDerivAt θ (fase3Field (u τ, θ τ)).2 τ)
    (hs : ∀ τ ∈ J, HasDerivAt s (cos (θ τ)) τ)
    (hcos : ∀ τ ∈ J, cos (θ τ) ≠ 0)
    (hinv_mem : ∀ r ∈ I, τinv r ∈ J)
    (hinv_cont : ∀ r ∈ I, ContinuousAt τinv r)
    (hinv_right : ∀ r ∈ I, s (τinv r) = r) :
    ∀ r ∈ I,
      HasDerivAt (u ∘ τinv) (fase2Field (u (τinv r), θ (τinv r))).1 r ∧
      HasDerivAt (θ ∘ τinv) (fase2Field (u (τinv r), θ (τinv r))).2 r := by
  intro r hr
  have hmem := hinv_mem r hr
  have hc := hcos (τinv r) hmem
  have hfg : ∀ᶠ r' in 𝓝 r, s (τinv r') = r' := by
    filter_upwards [hI_open.mem_nhds hr] with r' hr'
    exact hinv_right r' hr'
  have hτinv : HasDerivAt τinv (cos (θ (τinv r)))⁻¹ r :=
    (hs (τinv r) hmem).of_local_left_inverse (hinv_cont r hr) hc hfg
  constructor
  · have hcomp := (hu (τinv r) hmem).comp r hτinv
    simp only [fase3Field_apply] at hcomp
    simp only [fase2Field_apply]
    convert hcomp using 1
    field_simp [hc]
  · have hcomp := (hθ (τinv r) hmem).comp r hτinv
    simp only [fase3Field_apply] at hcomp
    simp only [fase2Field_apply, tan_eq_sin_div_cos]
    convert hcomp using 1
    field_simp [hc]

/-- The equilibrium points of Eq. (30) are precisely `(0, θ)` with `cos θ = 0`
(i.e. `P₁ = (0, π/2)`, `P₂ = (0, -π/2)`, and their `2π`-shifts in `θ`). -/
theorem fase3Field_eq_zero_iff (u θ : ℝ) :
    fase3Field (u, θ) = (0, 0) ↔ u = 0 ∧ cos θ = 0 := by
  simp only [fase3Field_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hc : cos θ = 0
    · have hsin : sin θ ≠ 0 := fun hs0 ↦ by
        have htrig := sin_sq_add_cos_sq θ; rw [hs0, hc] at htrig; norm_num at htrig
      rw [hc] at h2
      exact ⟨(mul_eq_zero.mp (by linarith : u * sin θ = 0)).resolve_right hsin, hc⟩
    · have husin : u * sin θ = cos θ := by
        linarith [(mul_eq_zero.mp (by linarith : cos θ * (cos θ - u * sin θ) = 0)).resolve_left hc]
      exact absurd (sq_eq_zero_iff.mp (by linarith : cos θ ^ 2 = 0)) hc
  · rintro ⟨rfl, hc⟩
    simp [hc]

/-- Jacobian matrix of Eq. (30) at `(u, θ)`. -/
def fase3Jacobian (u θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sin θ * cos θ, -2 * sin θ * cos θ - u * (cos θ ^ 2 - sin θ ^ 2);
     sin θ, u * cos θ + sin θ + 2 * cos θ * sin θ]

theorem fase3Jacobian_def (u θ : ℝ) :
    fase3Jacobian u θ =
      !![-sin θ * cos θ, -2 * sin θ * cos θ - u * (cos θ ^ 2 - sin θ ^ 2);
         sin θ, u * cos θ + sin θ + 2 * cos θ * sin θ] := by rfl

/-- The Fréchet derivative of `fase3Field` at `(u, θ)` is represented by `fase3Jacobian u θ`. -/
theorem hasFDerivAt_fase3Field (u θ : ℝ) :
    HasFDerivAt fase3Field
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 0 0) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 0 1)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 1 0) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 1 1))) (u, θ) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, θ) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, θ) :=
    hasFDerivAt_snd
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ sin p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos θ)) (u, θ) := by
    have hd := (Real.hasDerivAt_sin θ).comp_hasFDerivAt (u, θ) h2
    have heq : cos θ • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos θ) :=
      ContinuousLinearMap.ext fun ⟨_, dθ⟩ ↦ by simp [mul_comm]
    rwa [heq] at hd
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ cos p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-sin θ)) (u, θ) := by
    have hd := (Real.hasDerivAt_cos θ).comp_hasFDerivAt (u, θ) h2
    have heq : (-sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-sin θ) :=
      ContinuousLinearMap.ext fun ⟨_, dθ⟩ ↦ by simp [mul_comm]
    rwa [heq] at hd
  have hc1 : HasFDerivAt (fun p : ℝ × ℝ ↦ cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 0 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 0 1)) (u, θ) := by
    have hd := (hcos.pow 2).fun_sub ((h1.fun_mul hsin).fun_mul hcos)
    convert hd using 1
    exact ContinuousLinearMap.ext fun ⟨du, dθ⟩ ↦ by simp [fase3Jacobian_def]; ring
  have hc2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * sin p.2 - cos p.2 - cos p.2 ^ 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 1 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase3Jacobian u θ 1 1)) (u, θ) := by
    have hd := ((h1.fun_mul hsin).fun_sub hcos).fun_sub (hcos.pow 2)
    convert hd using 1
    exact ContinuousLinearMap.ext fun ⟨du, dθ⟩ ↦ by simp [fase3Jacobian_def]; ring
  simpa [fase3Field_def] using hc1.prodMk hc2

/-- Jacobian of Eq. (30) at `P₁ = (0, π/2)`: `!![0, 0; 1, 1]`, with trace `1`,
determinant `0`, and eigenvalues `0` and `1`. -/
theorem fase3Jacobian_P1 :
    fase3Jacobian 0 (Real.pi / 2) = !![0, 0; 1, 1] ∧
      (fase3Jacobian 0 (Real.pi / 2)).trace = 1 ∧
      (fase3Jacobian 0 (Real.pi / 2)).det = 0 ∧
      (fase3Jacobian 0 (Real.pi / 2)).mulVec ![1, -1] = (0 : ℝ) • ![1, -1] ∧
      (fase3Jacobian 0 (Real.pi / 2)).mulVec ![0, 1] = (1 : ℝ) • ![0, 1] := by
  have hM : fase3Jacobian 0 (Real.pi / 2) = !![0, 0; 1, 1] := by
    rw [fase3Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · rw [hM, Matrix.trace_fin_two]; norm_num
  · rw [hM, Matrix.det_fin_two]; norm_num
  · rw [hM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [hM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Jacobian of Eq. (30) at `P₂ = (0, -π/2)`: `!![0, 0; -1, -1]`, with trace `-1`,
determinant `0`, and eigenvalues `0` and `-1`. -/
theorem fase3Jacobian_P2 :
    fase3Jacobian 0 (-(Real.pi / 2)) = !![0, 0; -1, -1] ∧
      (fase3Jacobian 0 (-(Real.pi / 2))).trace = -1 ∧
      (fase3Jacobian 0 (-(Real.pi / 2))).det = 0 ∧
      (fase3Jacobian 0 (-(Real.pi / 2))).mulVec ![1, -1] = (0 : ℝ) • ![1, -1] ∧
      (fase3Jacobian 0 (-(Real.pi / 2))).mulVec ![0, 1] = (-1 : ℝ) • ![0, 1] := by
  have hM : fase3Jacobian 0 (-(Real.pi / 2)) = !![0, 0; -1, -1] := by
    rw [fase3Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · rw [hM, Matrix.trace_fin_two]; norm_num
  · rw [hM, Matrix.det_fin_two]; norm_num
  · rw [hM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [hM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-! ### Part B: Intrinsic `F₃`-soliton dynamical systems Eqs. (31) and (32) -/

/-- The autonomous planar vector field of Eq. (31) for intrinsic `F₁`-invariant
`F₃`-solitons: `(u', θ') = (cos θ - u sin θ, u tan θ - 1 - sin θ tan θ)`. -/
def fase4Field (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos p.2 - p.1 * sin p.2, p.1 * tan p.2 - 1 - sin p.2 * tan p.2)

theorem fase4Field_def :
    fase4Field = fun p ↦ (cos p.2 - p.1 * sin p.2, p.1 * tan p.2 - 1 - sin p.2 * tan p.2) := by rfl

@[simp] theorem fase4Field_apply (u θ : ℝ) :
    fase4Field (u, θ) = (cos θ - u * sin θ, u * tan θ - 1 - sin θ * tan θ) := by rfl

/-- The desingularized planar vector field of Eq. (32) obtained from Eq. (31)
via `dτ = ds / cos θ`. -/
def fase5Field (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2, p.1 * sin p.2 - cos p.2 - sin p.2 ^ 2)

theorem fase5Field_def :
    fase5Field = fun p ↦
      (cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2, p.1 * sin p.2 - cos p.2 - sin p.2 ^ 2) := by rfl

@[simp] theorem fase5Field_apply (u θ : ℝ) :
    fase5Field (u, θ) = (cos θ ^ 2 - u * sin θ * cos θ, u * sin θ - cos θ - sin θ ^ 2) := by rfl

/-- **Theorem 6.5 (system equivalence)**: Away from vertical tangencies (`cos (θ s) ≠ 0`), an
`F₁`-invariant surface is an intrinsic `F₃`-soliton iff `(u, θ)` with `u(s) = y(s) e^{-z(s)}`
solves Eq. (31). -/
theorem thm_f1_inv_f3_intrinsic_iff_fase4 {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) (hcos : ∀ s ∈ I, cos (θ s) ≠ 0) :
    IsIntrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) ↔
      ∀ s ∈ I,
        HasDerivAt (fun r ↦ y r * exp (-z r)) (fase4Field (y s * exp (-z s), θ s)).1 s ∧
        HasDerivAt θ (fase4Field (y s * exp (-z s), θ s)).2 s := by
  rw [prop_f1_inv_f3_intrinsic_iff h]
  obtain ⟨_, _, _, hθ⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  constructor
  · intro hode s hs
    refine ⟨by simpa [fase4Field_apply] using hasDerivAt_scaled_u h hs, ?_⟩
    have hc := hcos s hs
    have hd : deriv θ s = y s * exp (-z s) * tan (θ s) - 1 - sin (θ s) * tan (θ s) := by
      rw [tan_eq_sin_div_cos]
      apply mul_right_cancel₀ hc
      have h1 := hode s hs
      field_simp [hc]
      linarith
    simpa [fase4Field_apply, hd] using (hθ s hs).hasDerivAt
  · intro hsys s hs
    have hc := hcos s hs
    have h2 := (hsys s hs).2.deriv
    simp only [fase4Field_apply, tan_eq_sin_div_cos] at h2
    rw [h2]
    field_simp [hc]

/-- The equilibrium points of Eq. (32) are precisely `(sin θ, θ)` with `cos θ = 0`
(i.e. `Q₁ = (1, π/2)`, `Q₂ = (-1, -π/2)`, and their `2π`-shifts in `θ`). -/
theorem fase5Field_eq_zero_iff (u θ : ℝ) :
    fase5Field (u, θ) = (0, 0) ↔ cos θ = 0 ∧ u = sin θ := by
  simp only [fase5Field_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hc : cos θ = 0
    · have hsin : sin θ ≠ 0 := fun hs0 ↦ by
        have htrig := sin_sq_add_cos_sq θ; rw [hs0, hc] at htrig; norm_num at htrig
      rw [hc] at h2
      have := (mul_eq_zero.mp (by linarith : (u - sin θ) * sin θ = 0)).resolve_right hsin
      exact ⟨hc, by linarith⟩
    · have husin : u * sin θ = cos θ := by
        linarith [(mul_eq_zero.mp (by linarith : cos θ * (cos θ - u * sin θ) = 0)).resolve_left hc]
      have hsin0 : sin θ = 0 := sq_eq_zero_iff.mp (by linarith : sin θ ^ 2 = 0)
      rw [hsin0, mul_zero] at husin
      exact absurd husin.symm hc
  · rintro ⟨hc, rfl⟩
    simp [hc, sq]

/-- Jacobian matrix of Eq. (32) at `(u, θ)`. -/
def fase5Jacobian (u θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sin θ * cos θ, -2 * sin θ * cos θ - u * (cos θ ^ 2 - sin θ ^ 2);
     sin θ, u * cos θ + sin θ - 2 * sin θ * cos θ]

theorem fase5Jacobian_def (u θ : ℝ) :
    fase5Jacobian u θ =
      !![-sin θ * cos θ, -2 * sin θ * cos θ - u * (cos θ ^ 2 - sin θ ^ 2);
         sin θ, u * cos θ + sin θ - 2 * sin θ * cos θ] := by rfl

/-- The Fréchet derivative of `fase5Field` at `(u, θ)` is represented by `fase5Jacobian u θ`. -/
theorem hasFDerivAt_fase5Field (u θ : ℝ) :
    HasFDerivAt fase5Field
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 0 0) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 0 1)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 1 0) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 1 1))) (u, θ) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, θ) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, θ) :=
    hasFDerivAt_snd
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ sin p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos θ)) (u, θ) := by
    have hd := (Real.hasDerivAt_sin θ).comp_hasFDerivAt (u, θ) h2
    have heq : cos θ • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos θ) :=
      ContinuousLinearMap.ext fun ⟨_, dθ⟩ ↦ by simp [mul_comm]
    rwa [heq] at hd
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ cos p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-sin θ)) (u, θ) := by
    have hd := (Real.hasDerivAt_cos θ).comp_hasFDerivAt (u, θ) h2
    have heq : (-sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-sin θ) :=
      ContinuousLinearMap.ext fun ⟨_, dθ⟩ ↦ by simp [mul_comm]
    rwa [heq] at hd
  have hc1 : HasFDerivAt (fun p : ℝ × ℝ ↦ cos p.2 ^ 2 - p.1 * sin p.2 * cos p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 0 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 0 1)) (u, θ) := by
    have hd := (hcos.pow 2).fun_sub ((h1.fun_mul hsin).fun_mul hcos)
    convert hd using 1
    exact ContinuousLinearMap.ext fun ⟨du, dθ⟩ ↦ by simp [fase5Jacobian_def]; ring
  have hc2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * sin p.2 - cos p.2 - sin p.2 ^ 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 1 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fase5Jacobian u θ 1 1)) (u, θ) := by
    have hd := ((h1.fun_mul hsin).fun_sub hcos).fun_sub (hsin.pow 2)
    convert hd using 1
    exact ContinuousLinearMap.ext fun ⟨du, dθ⟩ ↦ by simp [fase5Jacobian_def]; ring
  simpa [fase5Field_def] using hc1.prodMk hc2

/-- Jacobian of Eq. (32) at `Q₁ = (1, π/2)`: `!![0, 1; 1, 1]`, with determinant `-1 < 0`
and real eigenvalues `(1 ± √5) / 2` of opposite signs (hyperbolic saddle point). -/
theorem fase5Jacobian_Q1 :
    fase5Jacobian 1 (Real.pi / 2) = !![0, 1; 1, 1] ∧
      (fase5Jacobian 1 (Real.pi / 2)).det = -1 ∧
      (fase5Jacobian 1 (Real.pi / 2)).mulVec ![1, (1 + √5) / 2] =
        ((1 + √5) / 2) • ![1, (1 + √5) / 2] ∧
      (fase5Jacobian 1 (Real.pi / 2)).mulVec ![1, (1 - √5) / 2] =
        ((1 - √5) / 2) • ![1, (1 - √5) / 2] ∧
      0 < (1 + √5) / 2 ∧ (1 - √5) / 2 < 0 := by
  have hM : fase5Jacobian 1 (Real.pi / 2) = !![0, 1; 1, 1] := by
    rw [fase5Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlt : (1 : ℝ) < √5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hM, by rw [hM, Matrix.det_fin_two]; norm_num, ?_, ?_, by linarith, by linarith⟩
  · rw [hM]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]; nlinarith
  · rw [hM]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]; nlinarith

/-- Jacobian of Eq. (32) at `Q₂ = (-1, -π/2)`: `!![0, -1; -1, -1]`, with determinant
`-1 < 0` and real eigenvalues `(-1 ± √5) / 2` of opposite signs (hyperbolic saddle point). -/
theorem fase5Jacobian_Q2 :
    fase5Jacobian (-1) (-(Real.pi / 2)) = !![0, -1; -1, -1] ∧
      (fase5Jacobian (-1) (-(Real.pi / 2))).det = -1 ∧
      (fase5Jacobian (-1) (-(Real.pi / 2))).mulVec ![1, (1 + √5) / 2] =
        ((-1 - √5) / 2) • ![1, (1 + √5) / 2] ∧
      (fase5Jacobian (-1) (-(Real.pi / 2))).mulVec ![1, (1 - √5) / 2] =
        ((-1 + √5) / 2) • ![1, (1 - √5) / 2] ∧
      (-1 - √5) / 2 < 0 ∧ 0 < (-1 + √5) / 2 := by
  have hM : fase5Jacobian (-1) (-(Real.pi / 2)) = !![0, -1; -1, -1] := by
    rw [fase5Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlt : (1 : ℝ) < √5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hM, by rw [hM, Matrix.det_fin_two]; norm_num, ?_, ?_, by linarith, by linarith⟩
  · rw [hM]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct]; ring
    · simp [Matrix.mulVec, dotProduct]; nlinarith
  · rw [hM]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct]; ring
    · simp [Matrix.mulVec, dotProduct]; nlinarith

private theorem fase5_equilibrium_not_geometric_aux {I : Set ℝ} {y z θ : ℝ → ℝ} {c : ℝ}
    (hI_ne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ)
    (hcos : cos c = 0) (hQ : ∀ s ∈ I, θ s = c ∧ y s * exp (-z s) = sin c) : False := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  obtain ⟨hopen, hy, hz, _⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have hsin_sq : sin c ^ 2 = 1 := by
    have := sin_sq_add_cos_sq c; rw [hcos] at this; linarith
  have hy_eq : ∀ s ∈ I, y s = sin c * exp (z s) := fun s hs ↦ by
    have hc : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
    calc
      y s = (y s * exp (-z s)) * exp (z s) := by rw [mul_assoc, hc, mul_one]
      _ = sin c * exp (z s) := by rw [(hQ s hs).2]
  have h1 : HasDerivAt y 0 s₀ := by
    simpa [(hQ s₀ hs₀).1, hcos] using hy s₀ hs₀
  have h2 : HasDerivAt y (exp (z s₀)) s₀ := by
    have hzs := hz s₀ hs₀
    rw [(hQ s₀ hs₀).1] at hzs
    have hd : HasDerivAt (fun s ↦ sin c * exp (z s)) (exp (z s₀)) s₀ := by
      convert hzs.exp.const_mul (sin c) using 1
      linear_combination -(exp (z s₀) * hsin_sq)
    have hev : (fun s ↦ sin c * exp (z s)) =ᶠ[𝓝 s₀] y := by
      filter_upwards [hopen.mem_nhds hs₀] with s hs
      exact (hy_eq s hs).symm
    exact hd.congr_of_eventuallyEq hev.symm
  exact (exp_pos (z s₀)).ne' (h2.unique h1)

/-- Neither equilibrium `Q₁ = (1, π/2)` nor `Q₂ = (-1, -π/2)` of Eq. (32) corresponds
to an exact geometric `F₁`-invariant curve: `y' = 0` contradicts `(±e^z)' = e^z ≠ 0`. -/
theorem fase5_equilibria_not_geometric {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hI_ne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ) :
    (¬ ∀ s ∈ I, θ s = Real.pi / 2 ∧ y s * exp (-z s) = 1) ∧
      (¬ ∀ s ∈ I, θ s = -(Real.pi / 2) ∧ y s * exp (-z s) = -1) :=
  ⟨fun hQ ↦ fase5_equilibrium_not_geometric_aux hI_ne h cos_pi_div_two
      (fun s hs ↦ by simpa [sin_pi_div_two] using hQ s hs),
    fun hQ ↦ fase5_equilibrium_not_geometric_aux (c := -(Real.pi / 2)) hI_ne h
      (by simp [cos_neg, cos_pi_div_two])
      (fun s hs ↦ by simpa [sin_neg, sin_pi_div_two] using hQ s hs)⟩

/-- At any vertical tangency (`cos (θ s) = 0`) of an `F₁`-invariant intrinsic `F₃`-soliton,
Eq. (28) forces `y(s) e^{-z(s)} = sin (θ s)` (hence `±1`). -/
theorem intrinsic_f3_vertical_tangency_u_eq {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) (hcos : cos (θ s) = 0) :
    y s * exp (-z s) = sin (θ s) := by
  have hode := (prop_f1_inv_f3_intrinsic_iff h).mp hsol s hs
  rw [hcos, mul_zero, sub_zero] at hode
  have hsin : sin (θ s) ≠ 0 := fun hs0 ↦ by
    have htrig := sin_sq_add_cos_sq (θ s); rw [hs0, hcos] at htrig; norm_num at htrig
  linarith [(mul_eq_zero.mp (by linarith :
    (y s * exp (-z s) - sin (θ s)) * sin (θ s) = 0)).resolve_right hsin]

/-! ### Part C: Theorem 6.5 (1), global existence for Eq. (32), (2), and (3) -/

/-- **Theorem 6.5 (1)**: An `F₁`-invariant intrinsic `F₃`-soliton on a convex nonempty open
interval `I` cannot be a horizontal plane `z(s) = z₀`. -/
theorem thm_f1_inv_f3_intrinsic_no_horizontal_plane {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ)) :
    ¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀ := by
  rintro ⟨z₀, hz_const⟩
  obtain ⟨hopen, _, hz, hθ⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have hsin0 : ∀ s ∈ I, sin (θ s) = 0 := fun s hs ↦ by
    have heq : z =ᶠ[𝓝 s] fun _ ↦ z₀ := by
      filter_upwards [hopen.mem_nhds hs] with r hr; exact hz_const r hr
    exact (hz s hs).unique ((hasDerivAt_const s z₀).congr_of_eventuallyEq heq)
  have hθ0 : ∀ s ∈ I, HasDerivAt θ 0 s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r ↦ sin (θ r)) (cos (θ s) * deriv θ s) s :=
      HasDerivAt.sin (hθ s hs).hasDerivAt
    have heq : (fun r ↦ sin (θ r)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hs] with r hr; exact hsin0 r hr
    have hcos_ne : cos (θ s) ≠ 0 := fun hc ↦ by
      have htrig := sin_sq_add_cos_sq (θ s); rw [hsin0 s hs, hc] at htrig; norm_num at htrig
    have hd0 : deriv θ s = 0 := (mul_eq_zero.mp
      (h1.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq))).resolve_left hcos_ne
    simpa [hd0] using (hθ s hs).hasDerivAt
  obtain ⟨s₀, hs₀⟩ := hI_ne
  exact thm_f1_inv_f3_soliton_const_angle_intrinsic ⟨s₀, hs₀⟩ h
    (fun s hs ↦ eq_const_of_hasDerivAt_zero'' hopen hI_conv hθ0 hs hs₀) hsol

/-! #### Global existence and uniqueness for Eq. (32) -/

private theorem fase5Field_norm_le {R : ℝ} (hR : 0 ≤ R) {p : ℝ × ℝ} (hp : |p.1| ≤ R) :
    ‖fase5Field p‖ ≤ R + 2 := by
  rcases p with ⟨u, θ⟩
  dsimp only at hp
  rw [fase5Field_apply, Prod.norm_def, max_le_iff]
  have hsc := abs_sin_le_one θ
  have hcc := abs_cos_le_one θ
  constructor
  · rw [Real.norm_eq_abs]
    calc
      |cos θ ^ 2 - u * sin θ * cos θ|
        ≤ |cos θ ^ 2| + |u * sin θ * cos θ| := abs_sub _ _
      _ = |cos θ| ^ 2 + |u| * |sin θ| * |cos θ| := by simp [abs_mul, abs_pow]
      _ ≤ 1 ^ 2 + R * 1 * 1 := by gcongr
      _ ≤ R + 2 := by linarith
  · rw [Real.norm_eq_abs]
    calc
      |u * sin θ - cos θ - sin θ ^ 2|
        ≤ |u * sin θ - cos θ| + |sin θ ^ 2| := abs_sub _ _
      _ ≤ |u * sin θ| + |cos θ| + |sin θ ^ 2| := by gcongr; exact abs_sub _ _
      _ = |u| * |sin θ| + |cos θ| + |sin θ| ^ 2 := by simp [abs_mul, abs_pow]
      _ ≤ R * 1 + 1 + 1 ^ 2 := by gcongr
      _ = R + 2 := by ring

private theorem fase5Field_lipschitzOn {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨2 * R + 4, by positivity⟩ fase5Field {p : ℝ × ℝ | |p.1| ≤ R} := by
  refine LipschitzOnWith.of_dist_le_mul fun ⟨u₁, θ₁⟩ hp₁ ⟨u₂, θ₂⟩ hp₂ ↦ ?_
  change |u₁| ≤ R at hp₁; change |u₂| ≤ R at hp₂
  have hd1 : |u₁ - u₂| ≤ dist (u₁, θ₁) (u₂, θ₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |θ₁ - θ₂| ≤ dist (u₁, θ₁) (u₂, θ₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hdsin : |sin θ₁ - sin θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
  have hdcos : |cos θ₁ - cos θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
  have hs1 := abs_sin_le_one θ₁; have hs2 := abs_sin_le_one θ₂
  have hc1 := abs_cos_le_one θ₁; have hc2 := abs_cos_le_one θ₂
  have hcos_sq : |cos θ₁ ^ 2 - cos θ₂ ^ 2| ≤ 2 * |θ₁ - θ₂| := by
    rw [show cos θ₁ ^ 2 - cos θ₂ ^ 2 = (cos θ₁ + cos θ₂) * (cos θ₁ - cos θ₂) by ring, abs_mul]
    calc
      |cos θ₁ + cos θ₂| * |cos θ₁ - cos θ₂|
        ≤ (|cos θ₁| + |cos θ₂|) * |θ₁ - θ₂| := by gcongr; exact abs_add_le _ _
      _ ≤ (1 + 1) * |θ₁ - θ₂| := by gcongr
      _ = 2 * |θ₁ - θ₂| := by ring
  have hsin_sq : |sin θ₁ ^ 2 - sin θ₂ ^ 2| ≤ 2 * |θ₁ - θ₂| := by
    rw [show sin θ₁ ^ 2 - sin θ₂ ^ 2 = (sin θ₁ + sin θ₂) * (sin θ₁ - sin θ₂) by ring, abs_mul]
    calc
      |sin θ₁ + sin θ₂| * |sin θ₁ - sin θ₂|
        ≤ (|sin θ₁| + |sin θ₂|) * |θ₁ - θ₂| := by gcongr; exact abs_add_le _ _
      _ ≤ (1 + 1) * |θ₁ - θ₂| := by gcongr
      _ = 2 * |θ₁ - θ₂| := by ring
  have husin : |u₁ * sin θ₁ - u₂ * sin θ₂| ≤ |u₁ - u₂| + R * |θ₁ - θ₂| := by
    rw [show u₁ * sin θ₁ - u₂ * sin θ₂ = (u₁ - u₂) * sin θ₁ + u₂ * (sin θ₁ - sin θ₂) by ring]
    calc
      |(u₁ - u₂) * sin θ₁ + u₂ * (sin θ₁ - sin θ₂)|
        ≤ |u₁ - u₂| * |sin θ₁| + |u₂| * |sin θ₁ - sin θ₂| := by
          simpa [abs_mul] using abs_add_le ((u₁ - u₂) * sin θ₁) (u₂ * (sin θ₁ - sin θ₂))
      _ ≤ |u₁ - u₂| * 1 + R * |θ₁ - θ₂| := by gcongr
      _ = |u₁ - u₂| + R * |θ₁ - θ₂| := by ring
  have husincos : |u₁ * sin θ₁ * cos θ₁ - u₂ * sin θ₂ * cos θ₂| ≤
      |u₁ - u₂| + 2 * R * |θ₁ - θ₂| := by
    rw [show u₁ * sin θ₁ * cos θ₁ - u₂ * sin θ₂ * cos θ₂ =
        (u₁ - u₂) * (sin θ₁ * cos θ₁) + u₂ * (sin θ₁ - sin θ₂) * cos θ₁ +
          u₂ * sin θ₂ * (cos θ₁ - cos θ₂) by ring]
    calc
      |(u₁ - u₂) * (sin θ₁ * cos θ₁) + u₂ * (sin θ₁ - sin θ₂) * cos θ₁ +
          u₂ * sin θ₂ * (cos θ₁ - cos θ₂)|
        ≤ |(u₁ - u₂) * (sin θ₁ * cos θ₁) + u₂ * (sin θ₁ - sin θ₂) * cos θ₁| +
            |u₂ * sin θ₂ * (cos θ₁ - cos θ₂)| := abs_add_le _ _
      _ ≤ |u₁ - u₂| * (|sin θ₁| * |cos θ₁|) + |u₂| * |sin θ₁ - sin θ₂| * |cos θ₁| +
            |u₂| * |sin θ₂| * |cos θ₁ - cos θ₂| := by
          have h1 := abs_add_le ((u₁ - u₂) * (sin θ₁ * cos θ₁)) (u₂ * (sin θ₁ - sin θ₂) * cos θ₁)
          simp only [abs_mul] at h1 ⊢
          linarith
      _ ≤ |u₁ - u₂| * (1 * 1) + R * |θ₁ - θ₂| * 1 + R * 1 * |θ₁ - θ₂| := by gcongr
      _ = |u₁ - u₂| + 2 * R * |θ₁ - θ₂| := by ring
  rw [fase5Field_apply, fase5Field_apply, Prod.dist_eq, max_le_iff]
  change _ ≤ (2 * R + 4) * dist (u₁, θ₁) (u₂, θ₂) ∧ _ ≤ (2 * R + 4) * dist (u₁, θ₁) (u₂, θ₂)
  constructor
  · rw [Real.dist_eq, show (cos θ₁ ^ 2 - u₁ * sin θ₁ * cos θ₁) -
        (cos θ₂ ^ 2 - u₂ * sin θ₂ * cos θ₂) =
        (cos θ₁ ^ 2 - cos θ₂ ^ 2) - (u₁ * sin θ₁ * cos θ₁ - u₂ * sin θ₂ * cos θ₂) by ring]
    have h1 := abs_sub (cos θ₁ ^ 2 - cos θ₂ ^ 2) (u₁ * sin θ₁ * cos θ₁ - u₂ * sin θ₂ * cos θ₂)
    nlinarith [dist_nonneg (x := (u₁, θ₁)) (y := (u₂, θ₂))]
  · rw [Real.dist_eq, show (u₁ * sin θ₁ - cos θ₁ - sin θ₁ ^ 2) -
        (u₂ * sin θ₂ - cos θ₂ - sin θ₂ ^ 2) =
        (u₁ * sin θ₁ - u₂ * sin θ₂) - (cos θ₁ - cos θ₂) - (sin θ₁ ^ 2 - sin θ₂ ^ 2) by ring]
    have h1 := abs_sub ((u₁ * sin θ₁ - u₂ * sin θ₂) - (cos θ₁ - cos θ₂)) (sin θ₁ ^ 2 - sin θ₂ ^ 2)
    have h2 := abs_sub (u₁ * sin θ₁ - u₂ * sin θ₂) (cos θ₁ - cos θ₂)
    nlinarith [dist_nonneg (x := (u₁, θ₁)) (y := (u₂, θ₂))]

private theorem fase5_apriori_right {a b : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (fase5Field (p t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, (p t).1 ^ 2 + 1 ≤ ((p a).1 ^ 2 + 1) * exp (2 * (t - a)) := by
  intro t ht
  let g : ℝ → ℝ := fun r ↦ ((p r).1 ^ 2 + 1) * exp (-2 * (r - a))
  have hp_cont : ContinuousOn p (Icc a b) := fun r hr ↦ (hp r hr).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((hp_cont.fst.pow 2).add continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg_deriv : ∀ r ∈ Ioo a b, HasDerivAt g
      ((2 * (p r).1 * (fase5Field (p r)).1 - 2 * ((p r).1 ^ 2 + 1)) *
        exp (-2 * (r - a))) r := fun r hr ↦ by
    have hu : HasDerivAt (fun x ↦ (p x).1) (fase5Field (p r)).1 r :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
        ((hp r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    have hpoly : HasDerivAt (fun x ↦ (p x).1 ^ 2 + 1) (2 * (p r).1 * (fase5Field (p r)).1) r := by
      convert (hu.pow 2).add_const (1 : ℝ) using 1; ring
    have hexp : HasDerivAt (fun x ↦ exp (-2 * (x - a))) (exp (-2 * (r - a)) * (-2)) r :=
      (by simpa using ((hasDerivAt_id' r).sub_const a).const_mul (-2) :
        HasDerivAt (fun x ↦ -2 * (x - a)) (-2) r).exp
    convert hpoly.mul hexp using 1; ring
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont
      (fun r hr ↦
        (hg_deriv r (by simpa [interior_Icc] using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_)
    rw [(hg_deriv r (by simpa [interior_Icc] using hr)).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    rw [fase5Field_apply]
    have htrig := sin_sq_add_cos_sq (p r).2
    have h1 := sq_nonneg ((p r).1 - cos (p r).2 ^ 2)
    have h2 : 0 ≤ 1 - cos (p r).2 ^ 4 := by
      have hc : cos (p r).2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin (p r).2)]
      nlinarith [sq_nonneg (cos (p r).2)]
    have h3 : 0 ≤ (p r).1 ^ 2 * (sin (p r).2 + cos (p r).2) ^ 2 := by positivity
    nlinarith
  have hle := hg_anti ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
  dsimp only [g] at hle
  rw [sub_self, mul_zero, exp_zero, mul_one] at hle
  have hcancel : exp (-2 * (t - a)) * exp (2 * (t - a)) = 1 := by rw [← exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (2 * (t - a))).le
  calc
    (p t).1 ^ 2 + 1 = ((p t).1 ^ 2 + 1) * exp (-2 * (t - a)) * exp (2 * (t - a)) := by
      rw [mul_assoc, hcancel, mul_one]
    _ ≤ ((p a).1 ^ 2 + 1) * exp (2 * (t - a)) := hmul

private theorem fase5_apriori_left {a b : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (fase5Field (p t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, (p t).1 ^ 2 + 1 ≤ ((p b).1 ^ 2 + 1) * exp (2 * (b - t)) := by
  intro t ht
  let g : ℝ → ℝ := fun r ↦ ((p r).1 ^ 2 + 1) * exp (2 * (r - b))
  have hp_cont : ContinuousOn p (Icc a b) := fun r hr ↦ (hp r hr).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((hp_cont.fst.pow 2).add continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg_deriv : ∀ r ∈ Ioo a b, HasDerivAt g
      ((2 * (p r).1 * (fase5Field (p r)).1 + 2 * ((p r).1 ^ 2 + 1)) *
        exp (2 * (r - b))) r := fun r hr ↦ by
    have hu : HasDerivAt (fun x ↦ (p x).1) (fase5Field (p r)).1 r :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
        ((hp r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    have hpoly : HasDerivAt (fun x ↦ (p x).1 ^ 2 + 1) (2 * (p r).1 * (fase5Field (p r)).1) r := by
      convert (hu.pow 2).add_const (1 : ℝ) using 1; ring
    have hexp : HasDerivAt (fun x ↦ exp (2 * (x - b))) (exp (2 * (r - b)) * 2) r :=
      (by simpa using ((hasDerivAt_id' r).sub_const b).const_mul 2 :
        HasDerivAt (fun x ↦ 2 * (x - b)) 2 r).exp
    convert hpoly.mul hexp using 1; ring
  have hg_mono : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont
      (fun r hr ↦
        (hg_deriv r (by simpa [interior_Icc] using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_)
    rw [(hg_deriv r (by simpa [interior_Icc] using hr)).deriv]
    refine mul_nonneg ?_ (exp_pos _).le
    rw [fase5Field_apply]
    have htrig := sin_sq_add_cos_sq (p r).2
    have h1 := sq_nonneg ((p r).1 + cos (p r).2 ^ 2)
    have h2 : 0 ≤ 1 - cos (p r).2 ^ 4 := by
      have hc : cos (p r).2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin (p r).2)]
      nlinarith [sq_nonneg (cos (p r).2)]
    have h3 : 0 ≤ (p r).1 ^ 2 * (sin (p r).2 - cos (p r).2) ^ 2 := by positivity
    nlinarith
  have hle := hg_mono ht ⟨le_trans ht.1 ht.2, le_rfl⟩ ht.2
  dsimp only [g] at hle
  rw [sub_self, mul_zero, exp_zero, mul_one] at hle
  have hcancel : exp (2 * (t - b)) * exp (2 * (b - t)) = 1 := by
    rw [← exp_add, show 2 * (t - b) + 2 * (b - t) = 0 by ring, exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (2 * (b - t))).le
  calc
    (p t).1 ^ 2 + 1 = ((p t).1 ^ 2 + 1) * exp (2 * (t - b)) * exp (2 * (b - t)) := by
      rw [mul_assoc, hcancel, mul_one]
    _ ≤ ((p b).1 ^ 2 + 1) * exp (2 * (b - t)) := hmul

private theorem abs_le_of_sq_add_one_le {x y T : ℝ}
    (h : x ^ 2 + 1 ≤ (y ^ 2 + 1) * exp (2 * T)) :
    |x| ≤ (|y| + 1) * exp T := by
  have hsq : |x| ^ 2 ≤ ((|y| + 1) * exp T) ^ 2 := by
    rw [sq_abs, mul_pow, ← show exp (2 * T) = exp T ^ 2 by rw [two_mul, exp_add, sq]]
    have hy : y ^ 2 + 1 ≤ (|y| + 1) ^ 2 := by rw [add_sq, sq_abs]; nlinarith [abs_nonneg y]
    linarith [mul_le_mul_of_nonneg_right hy (exp_pos (2 * T)).le]
  have hpos : 0 ≤ (|y| + 1) * exp T := by positivity
  nlinarith [abs_nonneg x]

private theorem fase5_glue_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {p₁ p₂ : ℝ → ℝ × ℝ}
    (hp₁ : ∀ t ∈ Icc a b, HasDerivWithinAt p₁ (fase5Field (p₁ t)) (Icc a b) t)
    (hp₂ : ∀ t ∈ Icc b c, HasDerivWithinAt p₂ (fase5Field (p₂ t)) (Icc b c) t)
    (hmatch : p₁ b = p₂ b) :
    ∃ p : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc a b, p t = p₁ t) ∧
      (∀ t ∈ Icc b c, p t = p₂ t) ∧
      (∀ t ∈ Icc a c, HasDerivWithinAt p (fase5Field (p t)) (Icc a c) t) := by
  classical
  let p : ℝ → ℝ × ℝ := fun t ↦ if t ≤ b then p₁ t else p₂ t
  have hp_left : ∀ t ∈ Icc a b, p t = p₁ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hp_right : ∀ t ∈ Icc b c, p t = p₂ t := fun t ht ↦ by
    dsimp only [p]
    split_ifs with h
    · rw [le_antisymm h ht.1, hmatch]
    · rfl
  refine ⟨p, hp_left, hp_right, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t b with hlt | htb | hgt
  · have h1 : HasDerivWithinAt p (fase5Field (p t)) (Icc a b) t := by
      rw [hp_left t ⟨ht.1, hlt.le⟩]
      exact (hp₁ t ⟨ht.1, hlt.le⟩).congr hp_left (hp_left t ⟨ht.1, hlt.le⟩)
    exact h1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, hlt, fun r ⟨hr1, hr2⟩ ↦ ⟨hr2.1, hr1.le⟩⟩)
  · subst htb
    have h1 : HasDerivWithinAt p (fase5Field (p t)) (Icc a t) t := by
      rw [hp_left t ⟨hab, le_rfl⟩]
      exact (hp₁ t ⟨hab, le_rfl⟩).congr hp_left (hp_left t ⟨hab, le_rfl⟩)
    have h2 : HasDerivWithinAt p (fase5Field (p t)) (Icc t c) t := by
      rw [hp_right t ⟨le_rfl, hbc⟩]
      exact (hp₂ t ⟨le_rfl, hbc⟩).congr hp_right (hp_right t ⟨le_rfl, hbc⟩)
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact h1.union h2
  · have h2 : HasDerivWithinAt p (fase5Field (p t)) (Icc b c) t := by
      rw [hp_right t ⟨hgt.le, ht.2⟩]
      exact (hp₂ t ⟨hgt.le, ht.2⟩).congr hp_right (hp_right t ⟨hgt.le, ht.2⟩)
    exact h2.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi b, isOpen_Ioi, hgt, fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.le, hr2.2⟩⟩)

private theorem fase5_local_step {R : ℝ} (hR : 0 ≤ R) {x₀ : ℝ × ℝ} (hx₀ : |x₀.1| ≤ R)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hlen : b - a ≤ 1 / (R + 3)) :
    ∃ p : ℝ → ℝ × ℝ, p t₀ = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt p (fase5Field (p t)) (Icc a b) t := by
  have hsub : Metric.closedBall x₀ (1 : ℝ≥0) ⊆ {p : ℝ × ℝ | |p.1| ≤ R + 1} := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, NNReal.coe_one] at hp
    change |p.1| ≤ R + 1
    linarith [abs_sub_abs_le_abs_sub p.1 x₀.1, hp.1]
  have hpl : IsPicardLindelof (fun _ ↦ fase5Field) ⟨t₀, ht₀⟩ x₀ 1 0
      ⟨R + 3, by positivity⟩ ⟨2 * (R + 1) + 4, by positivity⟩ := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      change ‖fase5Field x‖ ≤ R + 3
      linarith [fase5Field_norm_le (by linarith : 0 ≤ R + 1) (hsub hx)]
    · exact (fase5Field_lipschitzOn (by linarith : 0 ≤ R + 1)).mono hsub
    · change (R + 3) * max (b - t₀) (t₀ - a) ≤ (1 : ℝ) - 0
      have hmax : max (b - t₀) (t₀ - a) ≤ b - a :=
        max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      calc
        (R + 3) * max (b - t₀) (t₀ - a) ≤ (R + 3) * (b - a) := by gcongr
        _ ≤ (R + 3) * (1 / (R + 3)) := by gcongr
        _ = 1 - 0 := by field_simp [show (R + 3 : ℝ) ≠ 0 by positivity]; ring
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem fase5_exists_Icc_symm (x₀ : ℝ × ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ p : ℝ → ℝ × ℝ, p 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt p (fase5Field (p t)) (Icc (-T) T) t := by
  set R : ℝ := (|x₀.1| + 1) * exp T
  have hR : 0 ≤ R := by positivity
  set δ : ℝ := 1 / (R + 3)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ n : ℕ, ∃ p : ℝ → ℝ × ℝ, p 0 = x₀ ∧
      ∀ t ∈ Icc (-min (n * δ) T) (min (n * δ) T),
        HasDerivWithinAt p (fase5Field (p t)) (Icc (-min (n * δ) T) (min (n * δ) T)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT, neg_zero, Icc_self,
        mem_singleton_iff] at ht ⊢
      subst ht
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ n ih =>
      obtain ⟨pm, hpm0, hpm⟩ := ih
      set a := min ((n : ℝ) * δ) T
      set b := min (((n + 1 : ℕ) : ℝ) * δ) T
      have ha0 : 0 ≤ a := le_min (by positivity) hT
      have hab : a ≤ b := min_le_min_right T (by push_cast; linarith)
      have hba : b - a ≤ δ := by
        rcases le_total ((n : ℝ) * δ) T with h1 | h1
        · have hb_le : b ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_left _ _
          rw [show a = (n : ℝ) * δ from min_eq_left h1]; push_cast at hb_le; linarith
        · rw [show a = T from min_eq_right h1,
            show b = T from min_eq_right (by push_cast; linarith)]; linarith
      have ha_le_T : a ≤ T := min_le_right _ _
      have hpr_bound : |(pm a).1| ≤ R := by
        have hpm_r : ∀ t ∈ Icc 0 a, HasDerivWithinAt pm (fase5Field (pm t)) (Icc 0 a) t :=
          fun t ht ↦ (hpm t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc_left (by linarith))
        have hsq := fase5_apriori_right hpm_r a ⟨ha0, le_rfl⟩
        rw [hpm0, sub_zero] at hsq
        exact le_trans (abs_le_of_sq_add_one_le hsq)
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha_le_T) (by positivity))
      have hpl_bound : |(pm (-a)).1| ≤ R := by
        have hpm_l : ∀ t ∈ Icc (-a) 0, HasDerivWithinAt pm (fase5Field (pm t)) (Icc (-a) 0) t :=
          fun t ht ↦ (hpm t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc_right ha0)
        have hsq := fase5_apriori_left hpm_l (-a) ⟨le_rfl, neg_nonpos.mpr ha0⟩
        rw [hpm0, zero_sub, neg_neg] at hsq
        exact le_trans (abs_le_of_sq_add_one_le hsq)
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha_le_T) (by positivity))
      obtain ⟨pR, hpRa, hpR⟩ := fase5_local_step hR hpr_bound ⟨le_rfl, hab⟩ hba
      obtain ⟨pL, hpLa, hpL⟩ := fase5_local_step hR hpl_bound ⟨neg_le_neg hab, le_rfl⟩
        (by linarith : -a - (-b) ≤ δ)
      obtain ⟨p₁, hp₁l, _, hp₁⟩ := fase5_glue_Icc (by linarith : -a ≤ a) hab hpm hpR hpRa.symm
      obtain ⟨p, _, hpr, hp⟩ := fase5_glue_Icc (neg_le_neg hab) (by linarith : -a ≤ b)
        hpL hp₁ (by rw [hp₁l (-a) ⟨le_rfl, by linarith⟩, hpLa])
      refine ⟨p, ?_, hp⟩
      rw [hpr 0 ⟨by linarith, by linarith⟩, hp₁l 0 ⟨by linarith, ha0⟩, hpm0]
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hNT : T ≤ N * δ := by linarith [(div_lt_iff₀ hδ).mp hN]
  obtain ⟨p, hp0, hp⟩ := hstep N
  rw [min_eq_right hNT] at hp
  exact ⟨p, hp0, hp⟩

private theorem fase5_unique_on_Icc {a b t₀ : ℝ} {p₁ p₂ : ℝ → ℝ × ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hp₁ : ∀ t ∈ Icc a b, HasDerivWithinAt p₁ (fase5Field (p₁ t)) (Icc a b) t)
    (hp₂ : ∀ t ∈ Icc a b, HasDerivWithinAt p₂ (fase5Field (p₂ t)) (Icc a b) t)
    (heq : p₁ t₀ = p₂ t₀) :
    EqOn p₁ p₂ (Icc a b) := by
  have hc₁ : ContinuousOn p₁ (Icc a b) := fun t ht ↦ (hp₁ t ht).continuousWithinAt
  have hc₂ : ContinuousOn p₂ (Icc a b) := fun t ht ↦ (hp₂ t ht).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁.fst
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂.fst
  set R : ℝ := max 0 (max R₁ R₂)
  have hlip := fase5Field_lipschitzOn (le_max_left 0 (max R₁ R₂))
  have hm₁ : ∀ t ∈ Icc a b, p₁ t ∈ {p : ℝ × ℝ | |p.1| ≤ R} := fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hR₁ t ht)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm₂ : ∀ t ∈ Icc a b, p₂ t ∈ {p : ℝ × ℝ | |p.1| ≤ R} := fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hR₂ t ht)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hright : EqOn p₁ p₂ (Icc t₀ b) := ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip)
    (hc₁.mono (Icc_subset_Icc_left ht₀.1))
    (fun t ht ↦ (hp₁ t ⟨le_trans ht₀.1 ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, ht.2, fun r ⟨hr1, hr2⟩ ↦ ⟨le_trans ht₀.1 (le_trans ht.1 hr2), hr1.le⟩⟩))
    (fun t ht ↦ hm₁ t ⟨le_trans ht₀.1 ht.1, ht.2.le⟩)
    (hc₂.mono (Icc_subset_Icc_left ht₀.1))
    (fun t ht ↦ (hp₂ t ⟨le_trans ht₀.1 ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, ht.2, fun r ⟨hr1, hr2⟩ ↦ ⟨le_trans ht₀.1 (le_trans ht.1 hr2), hr1.le⟩⟩))
    (fun t ht ↦ hm₂ t ⟨le_trans ht₀.1 ht.1, ht.2.le⟩) heq
  have hleft : EqOn p₁ p₂ (Icc a t₀) := ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hlip)
    (hc₁.mono (Icc_subset_Icc_right ht₀.2))
    (fun t ht ↦ (hp₁ t ⟨ht.1.le, le_trans ht.2 ht₀.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi a, isOpen_Ioi, ht.1, fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.le, le_trans hr2 (le_trans ht.2 ht₀.2)⟩⟩))
    (fun t ht ↦ hm₁ t ⟨ht.1.le, le_trans ht.2 ht₀.2⟩)
    (hc₂.mono (Icc_subset_Icc_right ht₀.2))
    (fun t ht ↦ (hp₂ t ⟨ht.1.le, le_trans ht.2 ht₀.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi a, isOpen_Ioi, ht.1, fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.le, le_trans hr2 (le_trans ht.2 ht₀.2)⟩⟩))
    (fun t ht ↦ hm₂ t ⟨ht.1.le, le_trans ht.2 ht₀.2⟩) heq
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  exact hleft.union hright

private theorem fase5_solution_unique {p₁ p₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hp₁ : ∀ τ : ℝ, HasDerivAt p₁ (fase5Field (p₁ τ)) τ)
    (hp₂ : ∀ τ : ℝ, HasDerivAt p₂ (fase5Field (p₂ τ)) τ)
    (heq : p₁ t₀ = p₂ t₀) :
    p₁ = p₂ := by
  funext τ
  exact fase5_unique_on_Icc (a := min t₀ τ) (b := max t₀ τ) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun t _ ↦ (hp₁ t).hasDerivWithinAt) (fun t _ ↦ (hp₂ t).hasDerivWithinAt) heq
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Global existence of smooth solutions for the desingularized intrinsic `F₃`-soliton system
Eq. (32): for every initial state `(u₀, θ₀) ∈ ℝ²`, there is a global solution on all
of `ℝ`. -/
theorem exists_global_solution_fase5 (u₀ θ₀ : ℝ) :
    ∃ (u θ : ℝ → ℝ), u 0 = u₀ ∧ θ 0 = θ₀ ∧
      ∀ τ : ℝ, HasDerivAt (fun r ↦ (u r, θ r)) (fase5Field (u τ, θ τ)) τ := by
  choose pN hpN0 hpN using fun N : ℕ ↦ fase5_exists_Icc_symm (u₀, θ₀) (Nat.cast_nonneg N)
  have hcompat : ∀ M N : ℕ, M ≤ N → EqOn (pN M) (pN N) (Icc (-(M : ℝ)) (M : ℝ)) := by
    intro M N hMN
    have hle : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    refine fase5_unique_on_Icc ⟨neg_nonpos.mpr (Nat.cast_nonneg M), Nat.cast_nonneg M⟩ (hpN M)
      (fun t ht ↦ (hpN N t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono
        (Icc_subset_Icc (by linarith) hle))
      ((hpN0 M).trans (hpN0 N).symm)
  let P : ℝ → ℝ × ℝ := fun τ ↦ pN (Nat.ceil |τ| + 1) τ
  have hP0 : P 0 = (u₀, θ₀) := by simp [P, hpN0]
  refine ⟨fun τ ↦ (P τ).1, fun τ ↦ (P τ).2, congrArg Prod.fst hP0, congrArg Prod.snd hP0,
    fun τ ↦ ?_⟩
  set N : ℕ := Nat.ceil |τ| + 1
  have hτ_mem : τ ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp (by
    have := Nat.le_ceil |τ|; push_cast [N]; linarith)
  have hev : P =ᶠ[𝓝 τ] pN N := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ_mem] with r hr
    set M : ℕ := Nat.ceil |r| + 1
    have hr_M : r ∈ Icc (-(M : ℝ)) (M : ℝ) := abs_le.mp (by
      have := Nat.le_ceil |r|; push_cast [M]; linarith)
    rcases le_total M N with hMN | hNM
    · exact hcompat M N hMN hr_M
    · exact (hcompat N M hNM (Ioo_subset_Icc_self hr)).symm
  have hderivN : HasDerivAt (pN N) (fase5Field (pN N τ)) τ :=
    (hpN N τ (Ioo_subset_Icc_self hτ_mem)).hasDerivAt (Icc_mem_nhds hτ_mem.1 hτ_mem.2)
  simpa [hev.self_of_nhds] using hderivN.congr_of_eventuallyEq hev

/-! #### Integrating factor & reparametrization helpers for Eq. (32) -/

private theorem fase5_u_nonneg_of_zero {u θ : ℝ → ℝ} (hu0 : u 0 = 0)
    (hsol : ∀ τ : ℝ, HasDerivAt (fun r ↦ (u r, θ r)) (fase5Field (u τ, θ τ)) τ) :
    (∀ τ : ℝ, 0 ≤ τ → 0 ≤ u τ) ∧ (cos (θ 0) ≠ 0 → ∀ τ : ℝ, 0 < τ → 0 < u τ) := by
  have hu' : ∀ τ : ℝ, HasDerivAt u (cos (θ τ) ^ 2 - u τ * sin (θ τ) * cos (θ τ)) τ := fun τ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun τ ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)).continuousAt
  let Φ : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, sin (θ r) * cos (θ r)
  let W : ℝ → ℝ := fun τ ↦ u τ * exp (Φ τ)
  have hW : ∀ τ : ℝ, HasDerivAt W (cos (θ τ) ^ 2 * exp (Φ τ)) τ := fun τ ↦ by
    convert (hu' τ).mul (hasDerivAt_integral_sin_mul_cos hθ_cont τ).exp using 1; ring
  have hW_mono : Monotone W := monotone_of_deriv_nonneg
    (fun τ ↦ (hW τ).differentiableAt) (fun τ ↦ by rw [(hW τ).deriv]; positivity)
  have hW0 : W 0 = 0 := by simp [W, hu0]
  refine ⟨fun τ hτ ↦ nonneg_of_mul_nonneg_left (hW0 ▸ hW_mono hτ) (exp_pos _), fun hc0 τ hτ ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hW_zero : ∀ r ∈ Icc 0 τ, W r = 0 := fun r hr ↦
    le_antisymm (le_trans (hW_mono hr.2) (mul_nonpos_of_nonpos_of_nonneg hle (exp_pos _).le))
      (hW0 ▸ hW_mono hr.1)
  have hderiv_zero : HasDerivWithinAt W 0 (Ici 0) 0 :=
    ((hasDerivWithinAt_const 0 (Icc 0 τ) (0 : ℝ)).congr hW_zero hW0).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio τ, isOpen_Iio, hτ, fun r ⟨hr1, hr2⟩ ↦ ⟨hr2, hr1.le⟩⟩)
  have heq := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0)
    (hW 0).hasDerivWithinAt hderiv_zero
  linarith [mul_pos (sq_pos_of_ne_zero hc0) (exp_pos (Φ 0))]

private theorem fase5_reparam_intrinsic {u θ s z τinv : ℝ → ℝ} {J I : Set ℝ}
    (hI_open : IsOpen I)
    (hsol : ∀ τ : ℝ, HasDerivAt (fun r ↦ (u r, θ r)) (fase5Field (u τ, θ τ)) τ)
    (hs : ∀ τ : ℝ, HasDerivAt s (cos (θ τ)) τ)
    (hz : ∀ τ : ℝ, HasDerivAt z (sin (θ τ) * cos (θ τ)) τ)
    (hcos : ∀ τ ∈ J, cos (θ τ) ≠ 0)
    (hinv_mem : ∀ r ∈ I, τinv r ∈ J)
    (hinv_cont : ∀ r ∈ I, ContinuousAt τinv r)
    (hinv_right : ∀ r ∈ I, s (τinv r) = r) :
    IsF1ArcLengthOn I (fun r ↦ u (τinv r) * exp (z (τinv r))) (fun r ↦ z (τinv r))
      (fun r ↦ θ (τinv r)) ∧
      IsIntrinsicSoliton
        (psiF1 (fun r ↦ u (τinv r) * exp (z (τinv r))) (fun r ↦ z (τinv r))) F₃ (I ×ˢ univ) := by
  have hy : ∀ τ : ℝ, HasDerivAt (fun t ↦ u t * exp (z t)) (exp (z τ) * cos (θ τ) ^ 2) τ :=
    fun τ ↦ by
      have hu' : HasDerivAt u (cos (θ τ) ^ 2 - u τ * sin (θ τ) * cos (θ τ)) τ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
      convert hu'.mul (hz τ).exp using 1; ring
  have hθ' : ∀ τ : ℝ, HasDerivAt θ (u τ * sin (θ τ) - cos (θ τ) - sin (θ τ) ^ 2) τ := fun τ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
  have hτinv : ∀ r ∈ I, HasDerivAt τinv (cos (θ (τinv r)))⁻¹ r := fun r hr ↦
    (hs (τinv r)).of_local_left_inverse (hinv_cont r hr) (hcos _ (hinv_mem r hr))
      (by filter_upwards [hI_open.mem_nhds hr] with r' hr'; exact hinv_right r' hr')
  have hΘ_deriv : ∀ r ∈ I, HasDerivAt (fun t ↦ θ (τinv t))
      ((u (τinv r) * sin (θ (τinv r)) - cos (θ (τinv r)) - sin (θ (τinv r)) ^ 2) *
        (cos (θ (τinv r)))⁻¹) r := fun r hr ↦ (hθ' (τinv r)).comp r (hτinv r hr)
  have harc : IsF1ArcLengthOn I (fun r ↦ u (τinv r) * exp (z (τinv r))) (fun r ↦ z (τinv r))
      (fun r ↦ θ (τinv r)) := by
    rw [isF1ArcLengthOn_iff]
    refine ⟨hI_open, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ (hΘ_deriv r hr).differentiableAt⟩
    · have hc := hcos _ (hinv_mem r hr)
      have h1 : HasDerivAt (fun t ↦ u (τinv t) * exp (z (τinv t)))
          (exp (z (τinv r)) * cos (θ (τinv r)) ^ 2 * (cos (θ (τinv r)))⁻¹) r :=
        (hy (τinv r)).comp r (hτinv r hr)
      convert h1 using 1; field_simp [hc]
    · have hc := hcos _ (hinv_mem r hr)
      have h1 : HasDerivAt (fun t ↦ z (τinv t))
          (sin (θ (τinv r)) * cos (θ (τinv r)) * (cos (θ (τinv r)))⁻¹) r :=
        (hz (τinv r)).comp r (hτinv r hr)
      convert h1 using 1; field_simp [hc]
  refine ⟨harc, ?_⟩
  rw [prop_f1_inv_f3_intrinsic_iff harc]
  intro r hr
  have hc := hcos _ (hinv_mem r hr)
  rw [(hΘ_deriv r hr).deriv]
  have hexp : exp (z (τinv r)) * exp (-z (τinv r)) = 1 := by rw [← exp_add]; simp
  calc
    (u (τinv r) * sin (θ (τinv r)) - cos (θ (τinv r)) - sin (θ (τinv r)) ^ 2) *
        (cos (θ (τinv r)))⁻¹ * cos (θ (τinv r))
      = u (τinv r) * sin (θ (τinv r)) - cos (θ (τinv r)) - sin (θ (τinv r)) ^ 2 := by
        field_simp [hc]
    _ = u (τinv r) * exp (z (τinv r)) * sin (θ (τinv r)) * exp (-z (τinv r)) -
          cos (θ (τinv r)) - sin (θ (τinv r)) ^ 2 := by
        linear_combination -(u (τinv r) * sin (θ (τinv r)) * hexp)

/-! #### Theorem 6.5 (2): Finite arc-length vertical tangency and non-extendability -/

/-- **Theorem 6.5 (2)**: There exists an `F₁`-invariant intrinsic `F₃`-soliton generating curve
defined on a finite open arc-length interval `(s₀, s₁)` with `s₀ < 0 < s₁`, reaching a vertical
tangency `θ(s) → -π/2` as `s → s₁⁻`, which cannot be extended as an intrinsic `F₃`-soliton
past `s₁`. -/
theorem thm_f1_inv_f3_intrinsic_finite_vertical_tangency :
    ∃ (s₀ s₁ : ℝ) (Y Z Θ : ℝ → ℝ),
      s₀ < 0 ∧ 0 < s₁ ∧
      IsF1ArcLengthOn (Ioo s₀ s₁) Y Z Θ ∧
      IsIntrinsicSoliton (psiF1 Y Z) F₃ (Ioo s₀ s₁ ×ˢ univ) ∧
      Tendsto Θ (𝓝[<] s₁) (𝓝 (-(Real.pi / 2))) ∧
      ¬ ∃ (J : Set ℝ) (Y' Z' Θ' : ℝ → ℝ),
        IsOpen J ∧ Ioo s₀ s₁ ⊆ J ∧ s₁ ∈ J ∧
        IsF1ArcLengthOn J Y' Z' Θ' ∧
        IsIntrinsicSoliton (psiF1 Y' Z') F₃ (J ×ˢ univ) ∧
        ∀ s ∈ Ioo s₀ s₁, Y' s = Y s ∧ Z' s = Z s ∧ Θ' s = Θ s := by
  obtain ⟨u, θ, hu0, hθ0, hsol⟩ := exists_global_solution_fase5 0 0
  have hθ' : ∀ τ : ℝ, HasDerivAt θ (u τ * sin (θ τ) - cos (θ τ) - sin (θ τ) ^ 2) τ := fun τ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun τ ↦ (hθ' τ).continuousAt
  have ⟨hu_nonneg, hu_pos_of⟩ := fase5_u_nonneg_of_zero hu0 hsol
  have hu_pos : ∀ τ : ℝ, 0 < τ → 0 < u τ :=
    hu_pos_of (by rw [hθ0, cos_zero]; exact one_ne_zero)
  have hθ_nonpos : ∀ τ : ℝ, 0 ≤ τ → θ τ ≤ 0 :=
    le_const_of_deriv_neg_at_eq (fun τ ↦ (hθ' τ).differentiableAt) (by linarith) fun τ _ hτ0 ↦ by
      rw [(hθ' τ).deriv, hτ0, sin_zero, cos_zero]; norm_num
  have hθ'_le : ∀ τ : ℝ, 0 ≤ τ → -(Real.pi / 2) ≤ θ τ → deriv θ τ ≤ -1 := fun τ hτ hge ↦ by
    rw [(hθ' τ).deriv]
    have hsin_nonpos := sin_nonpos_of_nonpos_of_neg_pi_le (hθ_nonpos τ hτ)
      (by linarith [Real.pi_pos])
    have hcos_nonneg := cos_nonneg_of_mem_Icc
      ⟨hge, by linarith [hθ_nonpos τ hτ, Real.pi_pos]⟩
    have hcos_le := cos_le_one (θ τ)
    have husin := mul_nonpos_of_nonneg_of_nonpos (hu_nonneg τ hτ) hsin_nonpos
    have htrig := sin_sq_add_cos_sq (θ τ)
    nlinarith
  let S : Set ℝ := {τ ∈ Icc 0 (Real.pi / 2) | θ τ ≤ -(Real.pi / 2)}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ τ ∈ Icc 0 (Real.pi / 2), -(Real.pi / 2) < θ τ := fun τ hτ ↦ by
      by_contra hle; push Not at hle
      have hmem : τ ∈ S := ⟨hτ, hle⟩; rw [hemp] at hmem; exact hmem
    have hg_anti : AntitoneOn (fun τ ↦ θ τ + τ) (Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hθ_cont.add continuous_id).continuousOn
        (fun τ _ ↦ ((hθ' τ).fun_add (hasDerivAt_id' τ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ ?_)
      have hτ' : τ ∈ Icc 0 (Real.pi / 2) := interior_subset hτ
      rw [((hθ' τ).differentiableAt.hasDerivAt.fun_add (hasDerivAt_id' τ)).deriv]
      linarith [hθ'_le τ hτ'.1 (hall τ hτ').le]
    have hle := hg_anti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    linarith [hθ0, hall (Real.pi / 2) ⟨by positivity, le_rfl⟩]
  have hS_bdd : BddBelow S := ⟨0, fun τ hτ ↦ hτ.1.1⟩
  have hτ₁_mem : sInf S ∈ S :=
    (isClosed_Icc.inter (isClosed_le hθ_cont continuous_const)).csInf_mem hS_ne hS_bdd
  set τ₁ : ℝ := sInf S
  have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 (fun heq ↦ by
    have h0 := hτ₁_mem.2; rw [← heq, hθ0] at h0; linarith [Real.pi_pos])
  have hθ_gt_on : ∀ τ ∈ Ico 0 τ₁, -(Real.pi / 2) < θ τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    linarith [csInf_le hS_bdd (⟨⟨hτ.1, le_trans hτ.2.le hτ₁_mem.1.2⟩, hle⟩ : τ ∈ S), hτ.2]
  have hθτ₁ : θ τ₁ = -(Real.pi / 2) := by
    refine le_antisymm hτ₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    have hmem : ∀ᶠ τ in 𝓝[<] τ₁, τ ∈ Ico 0 τ₁ ∧ θ τ < -(Real.pi / 2) :=
      Filter.inter_mem (Ico_mem_nhdsLT hτ₁_pos)
        (nhdsWithin_le_nhds (hθ_cont.continuousAt.eventually (Iio_mem_nhds hlt)))
    obtain ⟨τ, h1, h2⟩ := hmem.exists
    linarith [hθ_gt_on τ h1]
  have hcos_at_0 : 0 < (cos ∘ θ) 0 := by simp [hθ0]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Real.continuous_cos.comp hθ_cont).continuousAt.eventually (Ioi_mem_nhds hcos_at_0))
  set τ₀ : ℝ := -(δ / 2) with hτ₀_def
  have hτ₀_neg : τ₀ < 0 := by linarith
  have hcos_pos : ∀ τ ∈ Ioo τ₀ τ₁, 0 < cos (θ τ) := fun τ hτ ↦ by
    rcases lt_or_ge τ 0 with hneg | hnn
    · refine hδ (?_ : dist τ 0 < δ)
      rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [hτ.1, hτ₀_def]
    · exact cos_pos_of_mem_Ioo ⟨hθ_gt_on τ ⟨hnn, hτ.2⟩,
        lt_of_le_of_lt (hθ_nonpos τ hnn) (by positivity)⟩
  let s : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, cos (θ r)
  let z : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, sin (θ r) * cos (θ r)
  have hs := hasDerivAt_integral_cos hθ_cont
  have hz := hasDerivAt_integral_sin_mul_cos hθ_cont
  have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun τ ↦ (hs τ).continuousAt
  have hs_mono : StrictMonoOn s (Icc τ₀ τ₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc τ₀ τ₁) hs_cont.continuousOn fun τ hτ ↦ by
      rw [(hs τ).deriv]; exact hcos_pos τ (by simpa [interior_Icc] using hτ)
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  set s₀ : ℝ := s τ₀
  set s₁ : ℝ := s τ₁
  have hs₀_neg : s₀ < 0 := hs0 ▸ hs_mono ⟨le_rfl, by linarith⟩ ⟨hτ₀_neg.le, hτ₁_pos.le⟩ hτ₀_neg
  have hs₁_pos : 0 < s₁ := hs0 ▸ hs_mono ⟨hτ₀_neg.le, hτ₁_pos.le⟩ ⟨by linarith, le_rfl⟩ hτ₁_pos
  have hmaps : MapsTo s (Icc τ₀ τ₁) (Icc s₀ s₁) := fun τ hτ ↦
    ⟨hs_mono.monotoneOn ⟨le_rfl, by linarith⟩ hτ hτ.1,
      hs_mono.monotoneOn hτ ⟨by linarith, le_rfl⟩ hτ.2⟩
  have hbij : BijOn s (Icc τ₀ τ₁) (Icc s₀ s₁) :=
    ⟨hmaps, hs_mono.injOn, intermediate_value_Icc (by linarith) hs_cont.continuousOn⟩
  let e : Icc τ₀ τ₁ ≃ₜ Icc s₀ s₁ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hmaps.restrict s _ _) hbij.bijective)
    (hs_cont.continuousOn.domRestrict.codRestrict _)
  classical
  let τinv : ℝ → ℝ := fun r ↦ if hr : r ∈ Icc s₀ s₁ then (e.symm ⟨r, hr⟩ : ℝ) else 0
  have hτinv_mem_Icc : ∀ r ∈ Icc s₀ s₁, τinv r ∈ Icc τ₀ τ₁ := fun r hr ↦ by
    dsimp only [τinv]; split_ifs; · exact (e.symm ⟨r, hr⟩).2
  have hτinv_right : ∀ r ∈ Icc s₀ s₁, s (τinv r) = r := fun r hr ↦ by
    dsimp only [τinv]; split_ifs; · exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
  have hτinv_left : ∀ τ ∈ Icc τ₀ τ₁, τinv (s τ) = τ := fun τ hτ ↦ by
    have hmem := hmaps hτ
    dsimp only [τinv]; split_ifs; · exact congrArg Subtype.val (e.symm_apply_apply ⟨τ, hτ⟩)
  have hτinv_mem_Ioo : ∀ r ∈ Ioo s₀ s₁, τinv r ∈ Ioo τ₀ τ₁ := fun r hr ↦ by
    have hm := hτinv_mem_Icc r (Ioo_subset_Icc_self hr)
    have hsr := hτinv_right r (Ioo_subset_Icc_self hr)
    refine ⟨lt_of_le_of_ne hm.1 (fun heq ↦ by rw [← heq] at hsr; linarith [hr.1]),
      lt_of_le_of_ne hm.2 (fun heq ↦ by rw [heq] at hsr; linarith [hr.2])⟩
  have hτinv_contOn : ContinuousOn τinv (Icc s₀ s₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun x ↦ by
      have hx := x.2
      dsimp only [Set.domRestrict, τinv]; split_ifs; · rfl
  have hτinv_tendsto : Tendsto τinv (𝓝[<] s₁) (𝓝 τ₁) := by
    have h1 : Tendsto τinv (𝓝[Icc s₀ s₁] s₁) (𝓝 (τinv s₁)) :=
      hτinv_contOn s₁ ⟨by linarith, le_rfl⟩
    rw [hτinv_left τ₁ ⟨by linarith, le_rfl⟩] at h1
    exact h1.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ico_mem_nhdsLT (by linarith : s₀ < s₁)) Ico_subset_Icc_self))
  obtain ⟨harc, hintr⟩ := fase5_reparam_intrinsic isOpen_Ioo hsol hs hz
    (fun τ hτ ↦ (hcos_pos τ hτ).ne') hτinv_mem_Ioo
    (fun r hr ↦ hτinv_contOn.continuousAt (Icc_mem_nhds hr.1 hr.2))
    (fun r hr ↦ hτinv_right r (Ioo_subset_Icc_self hr))
  refine ⟨s₀, s₁, fun r ↦ u (τinv r) * exp (z (τinv r)), fun r ↦ z (τinv r),
    fun r ↦ θ (τinv r), hs₀_neg, hs₁_pos, harc, hintr, ?_, ?_⟩
  · have := (hθ_cont.tendsto τ₁).comp hτinv_tendsto; rwa [hθτ₁] at this
  · rintro ⟨J, Y', Z', Θ', _, _, hs₁J, harc', hintr', hagree⟩
    obtain ⟨_, hY', hZ', hΘ'⟩ := (isF1ArcLengthOn_iff J Y' Z' Θ').mp harc'
    have hIoo_mem : Ioo s₀ s₁ ∈ 𝓝[<] s₁ := Ioo_mem_nhdsLT (by linarith)
    have hΘ_lim : Tendsto Θ' (𝓝[<] s₁) (𝓝 (-(Real.pi / 2))) := by
      have h1 : Tendsto (fun r ↦ θ (τinv r)) (𝓝[<] s₁) (𝓝 (-(Real.pi / 2))) := by
        have := (hθ_cont.tendsto τ₁).comp hτinv_tendsto; rwa [hθτ₁] at this
      exact h1.congr' (by filter_upwards [hIoo_mem] with r hr; exact (hagree r hr).2.2.symm)
    have hΘ's₁ : Θ' s₁ = -(Real.pi / 2) := tendsto_nhds_unique
      ((hΘ' s₁ hs₁J).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hΘ_lim
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun τ ↦
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)).continuousAt
    have hu'_lim : Tendsto (fun r ↦ Y' r * exp (-Z' r)) (𝓝[<] s₁)
        (𝓝 (Y' s₁ * exp (-Z' s₁))) :=
      (((hY' s₁ hs₁J).continuousAt.tendsto.mul
        ((Real.continuous_exp.tendsto (-Z' s₁)).comp
          (hZ' s₁ hs₁J).continuousAt.tendsto.neg))).mono_left nhdsWithin_le_nhds
    have hu_lim : Tendsto (fun r ↦ Y' r * exp (-Z' r)) (𝓝[<] s₁) (𝓝 (u τ₁)) := by
      refine ((hu_cont.tendsto τ₁).comp hτinv_tendsto).congr' ?_
      filter_upwards [hIoo_mem] with r hr
      rw [(hagree r hr).1, (hagree r hr).2.1]
      have hexp : exp (z (τinv r)) * exp (-z (τinv r)) = 1 := by rw [← exp_add]; simp
      dsimp only [Function.comp_apply]
      linear_combination -(u (τinv r) * hexp)
    have hu_eq : Y' s₁ * exp (-Z' s₁) = u τ₁ := tendsto_nhds_unique hu'_lim hu_lim
    have hver := intrinsic_f3_vertical_tangency_u_eq harc' hintr' hs₁J
      (by rw [hΘ's₁, cos_neg, cos_pi_div_two])
    rw [hΘ's₁, sin_neg, sin_pi_div_two, hu_eq] at hver
    linarith [hu_pos τ₁ hτ₁_pos]

/-! #### Theorem 6.5 (3): Entire graph solutions over the `y`-axis -/

/-- **Theorem 6.5 (3)**: There exists an `F₁`-invariant intrinsic `F₃`-soliton defined on all
of `ℝ` whose generating curve is an entire graph `z = f(y)` over the `y`-axis. -/
theorem thm_f1_inv_f3_intrinsic_entire_graph :
    ∃ (Y Z Θ : ℝ → ℝ) (f : ℝ → ℝ),
      IsF1ArcLengthOn univ Y Z Θ ∧
      IsIntrinsicSoliton (psiF1 Y Z) F₃ (univ ×ˢ univ) ∧
      StrictAnti Y ∧ Function.Surjective Y ∧
      ∀ s : ℝ, Z s = f (Y s) := by
  obtain ⟨u, θ, hu0, hθ0, hsol⟩ := exists_global_solution_fase5 0 Real.pi
  have hu' : ∀ τ : ℝ, HasDerivAt u (cos (θ τ) ^ 2 - u τ * sin (θ τ) * cos (θ τ)) τ := fun τ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
  have hθ' : ∀ τ : ℝ, HasDerivAt θ (u τ * sin (θ τ) - cos (θ τ) - sin (θ τ) ^ 2) τ := fun τ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun τ ↦ (hθ' τ).continuousAt
  have hsymm : ∀ τ : ℝ, u (-τ) = -u τ ∧ θ (-τ) = 2 * Real.pi - θ τ := by
    let Q : ℝ → ℝ × ℝ := fun τ ↦ (-u (-τ), 2 * Real.pi - θ (-τ))
    have hQ : ∀ τ : ℝ, HasDerivAt Q (fase5Field (Q τ)) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun r ↦ -u (-r)) (fase5Field (Q τ)).1 τ := by
        have hd : HasDerivAt (fun r ↦ -u (-r))
            (-((cos (θ (-τ)) ^ 2 - u (-τ) * sin (θ (-τ)) * cos (θ (-τ))) * -1)) τ :=
          ((hu' (-τ)).comp τ (hasDerivAt_neg τ)).fun_neg
        have hval : -((cos (θ (-τ)) ^ 2 - u (-τ) * sin (θ (-τ)) * cos (θ (-τ))) * -1) =
            (fase5Field (Q τ)).1 := by
          simp only [Q, fase5Field_apply, cos_two_pi_sub, sin_two_pi_sub]; ring
        rwa [hval] at hd
      have h2 : HasDerivAt (fun r ↦ 2 * Real.pi - θ (-r)) (fase5Field (Q τ)).2 τ := by
        have hd : HasDerivAt (fun r ↦ 2 * Real.pi - θ (-r))
            (-((u (-τ) * sin (θ (-τ)) - cos (θ (-τ)) - sin (θ (-τ)) ^ 2) * -1)) τ :=
          ((hθ' (-τ)).comp τ (hasDerivAt_neg τ)).const_sub (2 * Real.pi)
        have hval : -((u (-τ) * sin (θ (-τ)) - cos (θ (-τ)) - sin (θ (-τ)) ^ 2) * -1) =
            (fase5Field (Q τ)).2 := by
          simp only [Q, fase5Field_apply, cos_two_pi_sub, sin_two_pi_sub]; ring
        rwa [hval] at hd
      exact h1.prodMk h2
    have hQ0 : Q 0 = (u 0, θ 0) := by
      dsimp only [Q]; rw [neg_zero, hu0, hθ0]; ext <;> ring
    have heq := fase5_solution_unique hQ hsol hQ0
    intro τ
    have hτ := congrFun heq τ
    simp only [Q, Prod.mk.injEq] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hu_nonneg : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ u τ := (fase5_u_nonneg_of_zero hu0 hsol).1
  let ψ : ℝ → ℝ := fun τ ↦ θ τ - Real.pi
  have hψ0 : ψ 0 = 0 := by simp [ψ, hθ0]
  have hψ_odd : ∀ τ : ℝ, ψ (-τ) = -ψ τ := fun τ ↦ by dsimp only [ψ]; linarith [(hsymm τ).2]
  have hψ' : ∀ τ : ℝ, HasDerivAt ψ (cos (ψ τ) - sin (ψ τ) ^ 2 - u τ * sin (ψ τ)) τ := fun τ ↦ by
    have h1 := (hθ' τ).sub_const Real.pi
    have hθ_eq : θ τ = ψ τ + Real.pi := by simp [ψ]
    rw [hθ_eq, sin_add_pi, cos_add_pi] at h1
    convert h1 using 1; ring
  have hψ_nonneg : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ ψ τ := fun τ hτ ↦ by
    have hneg_le := le_const_of_deriv_neg_at_eq (f := fun r ↦ -ψ r) (c := 0)
      (fun r ↦ (hψ' r).fun_neg.differentiableAt) (by simp [hψ0]) fun r _ h0 ↦ by
        rw [(hψ' r).fun_neg.deriv, show ψ r = 0 by linarith, cos_zero, sin_zero]; norm_num
    linarith [hneg_le τ hτ]
  set α : ℝ := Real.arcsin (4 / 5)
  have hsin_α : sin α = 4 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_α : cos α = 3 / 5 := by
    rw [Real.cos_arcsin, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hα_nonneg : 0 ≤ α := Real.arcsin_nonneg.mpr (by norm_num)
  have hα_le_pi2 : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (4 / 5)
  have hψ_le_α : ∀ τ : ℝ, 0 ≤ τ → ψ τ ≤ α :=
    le_const_of_deriv_neg_at_eq (fun τ ↦ (hψ' τ).differentiableAt) (by linarith [hψ0, hα_nonneg])
      fun τ hτ hα ↦ by rw [(hψ' τ).deriv, hα, hcos_α, hsin_α]; nlinarith [hu_nonneg τ hτ]
  have hcos_θ_le : ∀ τ : ℝ, cos (θ τ) ≤ -(3 / 5) := fun τ ↦ by
    rw [show θ τ = ψ τ + Real.pi by simp [ψ], cos_add_pi]
    have habs : |ψ τ| ≤ α := by
      rcases le_total 0 τ with hnn | hnp
      · rw [abs_of_nonneg (hψ_nonneg τ hnn)]; exact hψ_le_α τ hnn
      · rw [abs_of_nonpos (by linarith [hψ_odd τ, hψ_nonneg (-τ) (neg_nonneg.mpr hnp)]),
          ← hψ_odd τ]
        exact hψ_le_α (-τ) (neg_nonneg.mpr hnp)
    have hcos_ge : cos α ≤ cos (ψ τ) := by
      rw [← cos_abs (ψ τ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (le_trans hα_le_pi2 (by linarith [Real.pi_pos])) habs
    linarith [hcos_α]
  let s : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, cos (θ r)
  let z : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, sin (θ r) * cos (θ r)
  let y : ℝ → ℝ := fun τ ↦ u τ * exp (z τ)
  have hs := hasDerivAt_integral_cos hθ_cont
  have hz := hasDerivAt_integral_sin_mul_cos hθ_cont
  have hs_anti : StrictAnti s := strictAnti_of_deriv_neg fun τ ↦ by
    rw [(hs τ).deriv]; linarith [hcos_θ_le τ]
  have hnegs_surj : Function.Surjective (fun τ ↦ -s τ) :=
    surjective_of_deriv_ge_pos (by norm_num : (0 : ℝ) < 3 / 5)
      (fun τ ↦ (hs τ).fun_neg) (fun τ ↦ by linarith [hcos_θ_le τ])
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun τ ↦ -s τ)
    (fun _ _ hab ↦ neg_lt_neg (hs_anti hab)) hnegs_surj
  let τinv : ℝ → ℝ := fun r ↦ e.symm (-r)
  have hτinv_right : ∀ r : ℝ, s (τinv r) = r := fun r ↦ by
    have h1 : -s (e.symm (-r)) = -r := e.apply_symm_apply (-r)
    linarith
  have hτinv_anti : StrictAnti τinv := fun _ _ hab ↦ e.symm.strictMono (neg_lt_neg hab)
  have hτinv_surj : Function.Surjective τinv := fun τ ↦
    ⟨s τ, by change e.symm (-s τ) = τ; exact e.symm_apply_apply τ⟩
  have hz_nonneg : ∀ τ : ℝ, 0 ≤ z τ := by
    have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun τ ↦ (hz τ).continuousAt
    have hz0 : z 0 = 0 := intervalIntegral.integral_same
    intro τ
    rcases le_total 0 τ with hnn | hnp
    · have hmono : MonotoneOn z (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hz_cont.continuousOn
          (fun r _ ↦ (hz r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
            have hr' : 0 ≤ r := interior_subset hr
            rw [(hz r).deriv, show θ r = ψ r + Real.pi by simp [ψ],
              sin_add_pi, cos_add_pi, neg_mul_neg]
            exact mul_nonneg
              (sin_nonneg_of_nonneg_of_le_pi (hψ_nonneg r hr')
                (le_trans (hψ_le_α r hr') (by linarith [Real.pi_pos])))
              (cos_nonneg_of_mem_Icc ⟨by linarith [hψ_nonneg r hr', Real.pi_pos],
                le_trans (hψ_le_α r hr') hα_le_pi2⟩)
      exact hz0 ▸ hmono le_rfl hnn hnn
    · have hanti : AntitoneOn z (Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0) hz_cont.continuousOn
          (fun r _ ↦ (hz r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
            have hr' : r ≤ 0 := interior_subset hr
            rw [(hz r).deriv, show θ r = ψ r + Real.pi by simp [ψ],
              sin_add_pi, cos_add_pi, neg_mul_neg]
            have hψ_le0 : ψ r ≤ 0 := by linarith [hψ_odd r, hψ_nonneg (-r) (neg_nonneg.mpr hr')]
            have hψ_ge : -α ≤ ψ r := by linarith [hψ_odd r, hψ_le_α (-r) (neg_nonneg.mpr hr')]
            exact mul_nonpos_of_nonpos_of_nonneg
              (sin_nonpos_of_nonpos_of_neg_pi_le hψ_le0 (by linarith [Real.pi_pos]))
              (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩)
      exact hz0 ▸ hanti hnp le_rfl hnp
  have hy : ∀ τ : ℝ, HasDerivAt y (exp (z τ) * cos (θ τ) ^ 2) τ := fun τ ↦ by
    convert (hu' τ).mul (hz τ).exp using 1; ring
  have hy'_ge : ∀ τ : ℝ, 9 / 25 ≤ exp (z τ) * cos (θ τ) ^ 2 := fun τ ↦ by
    have h1 : (1 : ℝ) ≤ exp (z τ) := one_le_exp (hz_nonneg τ)
    have h2 : (9 / 25 : ℝ) ≤ cos (θ τ) ^ 2 := by nlinarith [hcos_θ_le τ]
    nlinarith
  have hy_mono : StrictMono y := strictMono_of_deriv_pos fun τ ↦ by
    rw [(hy τ).deriv]; linarith [hy'_ge τ]
  have hy_surj : Function.Surjective y :=
    surjective_of_deriv_ge_pos (by norm_num : (0 : ℝ) < 9 / 25) hy hy'_ge
  obtain ⟨harc, hintr⟩ := fase5_reparam_intrinsic isOpen_univ hsol hs hz
    (fun τ _ ↦ by linarith [hcos_θ_le τ]) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ (e.symm.continuous.comp continuous_neg).continuousAt) (fun r _ ↦ hτinv_right r)
  have hY_anti : StrictAnti (fun r ↦ y (τinv r)) := fun _ _ hab ↦ hy_mono (hτinv_anti hab)
  have hY_surj : Function.Surjective (fun r ↦ y (τinv r)) := hy_surj.comp hτinv_surj
  let eY := Equiv.ofBijective (fun r ↦ y (τinv r)) ⟨hY_anti.injective, hY_surj⟩
  refine ⟨fun r ↦ y (τinv r), fun r ↦ z (τinv r), fun r ↦ θ (τinv r),
    fun r ↦ z (τinv (eY.symm r)), harc, hintr, hY_anti, hY_surj, fun r ↦ ?_⟩
  have hleft : eY.symm (y (τinv r)) = r := eY.symm_apply_apply r
  dsimp only
  rw [hleft]

/-! #### Combined Theorem 6.5 -/

/-- **Theorem 6.5** (combined classification of `F₁`-invariant intrinsic `F₃`-solitons):
1. Away from vertical tangencies, an `F₁`-invariant surface is an intrinsic `F₃`-soliton iff
   `(u, θ)` solves Eq. (31).
2. No `F₁`-invariant intrinsic `F₃`-soliton is a horizontal plane.
3. There exist generating curves reaching a non-extendable vertical tangency in finite arc length.
4. There exist entire graph solutions over the `y`-axis. -/
theorem thm_f1_inv_f3_intrinsic_classification {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ) :
    ((∀ s ∈ I, cos (θ s) ≠ 0) →
      (IsIntrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) ↔
        ∀ s ∈ I,
          HasDerivAt (fun r ↦ y r * exp (-z r)) (fase4Field (y s * exp (-z s), θ s)).1 s ∧
          HasDerivAt θ (fase4Field (y s * exp (-z s), θ s)).2 s)) ∧
      (IsIntrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) → ¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀) ∧
      (∃ (s₀ s₁ : ℝ) (Y Z Θ : ℝ → ℝ),
        s₀ < 0 ∧ 0 < s₁ ∧
        IsF1ArcLengthOn (Ioo s₀ s₁) Y Z Θ ∧
        IsIntrinsicSoliton (psiF1 Y Z) F₃ (Ioo s₀ s₁ ×ˢ univ) ∧
        Tendsto Θ (𝓝[<] s₁) (𝓝 (-(Real.pi / 2))) ∧
        ¬ ∃ (J : Set ℝ) (Y' Z' Θ' : ℝ → ℝ),
          IsOpen J ∧ Ioo s₀ s₁ ⊆ J ∧ s₁ ∈ J ∧
          IsF1ArcLengthOn J Y' Z' Θ' ∧
          IsIntrinsicSoliton (psiF1 Y' Z') F₃ (J ×ˢ univ) ∧
          ∀ s ∈ Ioo s₀ s₁, Y' s = Y s ∧ Z' s = Z s ∧ Θ' s = Θ s) ∧
      (∃ (Y Z Θ : ℝ → ℝ) (f : ℝ → ℝ),
        IsF1ArcLengthOn univ Y Z Θ ∧
        IsIntrinsicSoliton (psiF1 Y Z) F₃ (univ ×ˢ univ) ∧
        StrictAnti Y ∧ Function.Surjective Y ∧
        ∀ s : ℝ, Z s = f (Y s)) :=
  ⟨fun hcos ↦ thm_f1_inv_f3_intrinsic_iff_fase4 h hcos,
    fun hsol ↦ thm_f1_inv_f3_intrinsic_no_horizontal_plane hI_conv hI_ne h hsol,
    thm_f1_inv_f3_intrinsic_finite_vertical_tangency,
    thm_f1_inv_f3_intrinsic_entire_graph⟩

end Papers.arxiv_2605_17097
