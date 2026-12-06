module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2605_04660.MeshGeometry

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Edge Trapezoidal Asymptotic Expansion

Formalization of the straight-edge exact and trapezoidal normal velocity fluxes, the cubic-order
leading error coefficient `W(x, n)`, and the fifth-order remainder expansion
(Appendix A, eq. 2461) from Zhang, Wang, Shen, and Yang, *"A third-order
multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver"*
(`main.tex`, lines 2453–2482).

## Main declarations

- **Edge fluxes & leading coefficient**:
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeFlowRateExact`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeFlowRateTrap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeTrapLeadingCoeff`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeTrapLeadingCoeff_eq_hessian_inner`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edge_trap_asymptotic`.

## Source correspondence

- `main.tex`: Appendix A (lines 2453–2482).

## Formalization Notes

None (the cell-mass lower bound note is documented in `SpecificVolumeAccuracy.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Asymptotics Filter MeasureTheory Topology
open scoped Interval

/-! ### Edge Trapezoidal Asymptotic Expansion -/

section EdgeTrapezoidal

/-- Exact normal velocity flux `‖b - a‖ * ∫ s in 0..1, ⟪v ((1 - s) • a + s • b), n⟫` along
the straight edge `[a, b]`. -/
def edgeFlowRateExact (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖b - a‖ * ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • a + s • b)) n

/-- Trapezoidal normal velocity flux `(‖b - a‖ / 2) * (⟪v a, n⟫ + ⟪v b, n⟫)` along `[a, b]`. -/
def edgeFlowRateTrap (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖b - a‖ / 2) * (inner ℝ (v a) n + inner ℝ (v b) n)

/-- Cubic-order trapezoidal leading coefficient `W(x, n) = -(1 / 12) * ⟪D²v(x)(T n, T n), n⟫`
(`main.tex` lines 2457–2461), where `T = rot90`. -/
def edgeTrapLeadingCoeff (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 12 : ℝ) * inner ℝ (fderiv ℝ (fderiv ℝ v) x (rot90 n) (rot90 n)) n

theorem edgeFlowRateExact_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateExact v a b n =
      ‖b - a‖ * ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • a + s • b)) n := by rfl

theorem edgeFlowRateTrap_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateTrap v a b n = (‖b - a‖ / 2) * (inner ℝ (v a) n + inner ℝ (v b) n) := by rfl

theorem edgeTrapLeadingCoeff_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x n : EuclideanSpace ℝ (Fin 2)) :
    edgeTrapLeadingCoeff v x n =
      -(1 / 12 : ℝ) * inner ℝ (fderiv ℝ (fderiv ℝ v) x (rot90 n) (rot90 n)) n := by rfl

@[simp, grind =] theorem edgeFlowRateExact_self
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (a n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateExact v a a n = 0 := by simp [edgeFlowRateExact_def]

@[simp, grind =] theorem edgeFlowRateTrap_self
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (a n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateTrap v a a n = 0 := by simp [edgeFlowRateTrap_def]

@[simp, grind =] theorem edgeFlowRateExact_neg_normal
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateExact v a b (-n) = -edgeFlowRateExact v a b n := by
  simp only [edgeFlowRateExact_def, inner_neg_right, intervalIntegral.integral_neg]; ring

@[simp, grind =] theorem edgeFlowRateTrap_neg_normal
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateTrap v a b (-n) = -edgeFlowRateTrap v a b n := by
  simp only [edgeFlowRateTrap_def, inner_neg_right]; ring

@[simp, grind =] theorem edgeTrapLeadingCoeff_neg_normal
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x n : EuclideanSpace ℝ (Fin 2)) :
    edgeTrapLeadingCoeff v x (-n) = -edgeTrapLeadingCoeff v x n := by
  simp only [edgeTrapLeadingCoeff_def, rot90_neg, map_neg, neg_apply, neg_neg,
    inner_neg_right]; ring

/-- Coordinate Hessian expansion of `edgeTrapLeadingCoeff` (eq. 2457): for `v` of class `C^2`
at `x`, `W(x, n) = -(1 / 12) (n_y^2 ⟨v_{xx}, n⟩ - 2 n_x n_y ⟨v_{xy}, n⟩ + n_x^2 ⟨v_{yy}, n⟩)`.
-/
theorem edgeTrapLeadingCoeff_eq_hessian_inner
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 2 v x) (n : EuclideanSpace ℝ (Fin 2)) :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    edgeTrapLeadingCoeff v x n = -(1 / 12 : ℝ) *
      (n 1 ^ 2 * inner ℝ (fderiv ℝ (fderiv ℝ v) x e₀ e₀) n -
        2 * n 0 * n 1 * inner ℝ (fderiv ℝ (fderiv ℝ v) x e₀ e₁) n +
        n 0 ^ 2 * inner ℝ (fderiv ℝ (fderiv ℝ v) x e₁ e₁) n) := by
  intro e₀ e₁
  have hrot : rot90 n = (-n 1) • e₀ + (n 0) • e₁ := by
    ext i; fin_cases i <;> simp [rot90_def, e₀, e₁, EuclideanSpace.single]
  have hsymm : fderiv ℝ (fderiv ℝ v) x e₁ e₀ = fderiv ℝ (fderiv ℝ v) x e₀ e₁ :=
    (hv.isSymmSndFDerivAt (by simp)) e₁ e₀
  rw [edgeTrapLeadingCoeff_def, hrot]
  simp only [map_add, map_smul, add_apply, smul_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial, hsymm]
  ring

private lemma integral_peano_unit : ∫ s in (0 : ℝ)..1, s * (s - 1) = -(1 / 6 : ℝ) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - t ^ 2 / 2) (s * (s - 1)) s := fun s _ ↦ by
    convert ((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 2 s).div_const 2) using 1
    ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ s * (s - 1)) volume 0 1 :=
    (continuous_id.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; norm_num

private lemma integral_peano_midpoint_linear :
    ∫ s in (0 : ℝ)..1, s * (s - 1) * (s - 1 / 2) = 0 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 - t) ^ 2 / 4) (s * (s - 1) * (s - 1 / 2)) s :=
    fun s _ ↦ by
      have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * s - 1) s := by
        simpa using (hasDerivAt_pow 2 s).fun_sub (hasDerivAt_id s)
      convert ((h0.pow 2).div_const 4) using 1; simp only [Nat.cast_ofNat]; ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ s * (s - 1) * (s - 1 / 2)) volume 0 1 :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).mul
      (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; norm_num

/-- Edge trapezoidal asymptotic expansion (`main.tex` line 2461): along `[a h, b h]`
with `a h → p₀`, `b h - a h = O(h)`, `‖n h‖ ≤ 1`, and `b h - a h = ‖b h - a h‖ • rot90 (n h)`,
for `v` of class `C^4` at `p₀`,
`edgeFlowRateExact - edgeFlowRateTrap - L^3 * W(x_mid, n) = O(h^5)`. -/
theorem edge_trap_asymptotic
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 4 v p₀) {a b n : ℝ → EuclideanSpace ℝ (Fin 2)}
    (ha : Tendsto a (𝓝 (0 : ℝ)) (𝓝 p₀)) (hba : (fun h ↦ b h - a h) =O[𝓝 (0 : ℝ)] id)
    (hn_norm : ∀ᶠ h in 𝓝 (0 : ℝ), ‖n h‖ ≤ 1)
    (hrot : ∀ᶠ h in 𝓝 (0 : ℝ), b h - a h = ‖b h - a h‖ • rot90 (n h)) :
    (fun h ↦ edgeFlowRateExact v (a h) (b h) (n h) -
        edgeFlowRateTrap v (a h) (b h) (n h) -
        ‖b h - a h‖ ^ 3 *
          edgeTrapLeadingCoeff v ((1 / 2 : ℝ) • (a h + b h)) (n h)) =O[𝓝 (0 : ℝ)]
      (· ^ 5) := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hv
  let F := fderiv ℝ (fderiv ℝ v)
  have hFv : ContDiffOn ℝ 3 (fderiv ℝ v) (Metric.ball p₀ r) :=
    hball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hF : ContDiffOn ℝ 2 F (Metric.ball p₀ r) :=
    hFv.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) (Metric.ball p₀ r) :=
    hF.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hD2F : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ F) y‖) (Metric.ball p₀ r) :=
    (hDF.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
  let S := Metric.closedBall p₀ (r / 2)
  have hS_sub : S ⊆ Metric.ball p₀ r := Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p₀ (r / 2)).exists_bound_of_continuousOn
    (hD2F.mono hS_sub)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := fun z hz ↦ by
    have h1 := (hM₀ z hz).trans (le_max_left M₀ 0)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h1)
  have hb : Tendsto b (𝓝 0) (𝓝 p₀) := by
    have hsum : (fun h ↦ a h + (b h - a h)) = b := funext fun _ ↦ add_sub_cancel _ _
    simpa [hsum] using ha.add (hba.trans_tendsto (continuous_id.tendsto 0))
  have haS : ∀ᶠ h in 𝓝 0, a h ∈ S := ha.eventually (Metric.closedBall_mem_nhds p₀ (half_pos hr))
  have hbS : ∀ᶠ h in 𝓝 0, b h ∈ S := hb.eventually (Metric.closedBall_mem_nhds p₀ (half_pos hr))
  have hL5 : (fun h ↦ ‖b h - a h‖ ^ 5) =O[𝓝 (0 : ℝ)] (· ^ 5) :=
    (hba.norm_left.pow 5).congr_right fun h ↦ by simp
  refine IsBigO.trans ?_ hL5
  refine isBigO_iff.2 ⟨M / 2, ?_⟩
  filter_upwards [haS, hbS, hn_norm, hrot] with h ha_mem hb_mem hn1 hrot_h
  set Δ := b h - a h; set L := ‖Δ‖; set xMid := (1 / 2 : ℝ) • (a h + b h)
  have hS_conv : Convex ℝ S := convex_closedBall p₀ (r / 2)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 - s) • a h + s • b h
  have hγ_eq : ∀ s : ℝ, γ s = a h + s • Δ := fun s ↦ by dsimp [γ, Δ]; module
  have hγ_half : γ (1 / 2) = xMid := by dsimp [γ, xMid]; module
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ S := fun s hs ↦ by
    have hsum : (1 - s) + s = 1 := by ring
    exact hS_conv ha_mem hb_mem (sub_nonneg.mpr hs.2) hs.1 hsum
  have hxMid_mem : xMid ∈ S := hγ_half ▸ hγ_mem (1 / 2) ⟨by norm_num, by norm_num⟩
  have hγ_diff : ∀ s, HasDerivAt γ Δ s := fun s ↦ by
    rw [show γ = fun t ↦ a h + t • Δ from funext hγ_eq]
    simpa using ((hasDerivAt_id s).smul_const Δ).const_add (a h)
  let g : ℝ → ℝ := fun s ↦ inner ℝ (v (γ s)) (n h)
  let g' : ℝ → ℝ := fun s ↦ inner ℝ (fderiv ℝ v (γ s) Δ) (n h)
  let g'' : ℝ → ℝ := fun s ↦ inner ℝ (F (γ s) Δ Δ) (n h)
  have hg_diff : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs; have hmem := hS_sub (hγ_mem s hs)
    have hv_at := ((hball.differentiableOn (by norm_num) _ hmem).differentiableAt
      (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
    simpa [g, g'] using (hv_at.comp_hasDerivAt s (hγ_diff s)).inner ℝ (hasDerivAt_const s (n h))
  have hg'_diff : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g' (g'' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs; have hmem := hS_sub (hγ_mem s hs)
    have hdv_at := ((hFv.differentiableOn (by norm_num) _ hmem).differentiableAt
      (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
    simpa [g', g'', F] using ((hdv_at.comp_hasDerivAt s (hγ_diff s)).clm_apply
      (hasDerivAt_const s Δ)).inner ℝ (hasDerivAt_const s (n h))
  have hg''_cont : ContinuousOn g'' (Set.uIcc 0 1) :=
    (((hF.continuousOn.comp (by dsimp [γ]; fun_prop) fun s hs ↦
      hS_sub (hγ_mem s ((Set.uIcc_of_le (zero_le_one' ℝ)) ▸ hs))).clm_apply
      continuousOn_const).clm_apply continuousOn_const).inner continuousOn_const
  have hg''_int : IntervalIntegrable g'' volume 0 1 := hg''_cont.intervalIntegrable
  have hpeano := intervalIntegral.integral_sub_trapezoidalRule_eq_peano
    hg_diff hg'_diff hg''_int
  have htrap : L * intervalIntegral.trapezoidalRule g 0 1 =
      edgeFlowRateTrap v (a h) (b h) (n h) := by
    rw [intervalIntegral.trapezoidalRule_def, edgeFlowRateTrap_def]
    simp only [g, γ, sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self]; ring
  have hlead : L * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s * (s - 1) * g'' (1 / 2)) =
      L ^ 3 * edgeTrapLeadingCoeff v xMid (n h) := by
    rw [intervalIntegral.integral_mul_const, integral_peano_unit]
    have hg''_half : g'' (1 / 2) =
        L ^ 2 * inner ℝ (F xMid (rot90 (n h)) (rot90 (n h))) (n h) := by
      dsimp [g'']; rw [hγ_half, hrot_h]
      simp only [map_smul, smul_apply, smul_smul, inner_smul_left, starRingEnd_apply,
        star_trivial]; ring
    rw [hg''_half, edgeTrapLeadingCoeff_def]; dsimp [F]; ring
  let C₁ : ℝ := inner ℝ (fderiv ℝ F xMid Δ Δ Δ) (n h)
  let R : ℝ → ℝ := fun s ↦ g'' s - g'' (1 / 2) - (s - 1 / 2) * C₁
  have hlin : ∫ s in (0 : ℝ)..1, s * (s - 1) * ((s - 1 / 2) * C₁) = 0 := by
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_mul_const, integral_peano_midpoint_linear, zero_mul]
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s * (s - 1) * g'' (1 / 2)) volume 0 1 :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s * (s - 1) * ((s - 1 / 2) * C₁)) volume 0 1 :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).mul
      ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable 0 1
  have hR_cont : ContinuousOn R (Set.uIcc 0 1) :=
    (hg''_cont.sub continuousOn_const).sub
      ((continuous_id.sub continuous_const).mul continuous_const).continuousOn
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ s * (s - 1) * R s) volume 0 1 :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).continuousOn.mul
      hR_cont).intervalIntegrable
  have hsum_int : ∫ s in (0 : ℝ)..1, s * (s - 1) * g'' s =
      (∫ s in (0 : ℝ)..1, s * (s - 1) * g'' (1 / 2)) +
        (∫ s in (0 : ℝ)..1, s * (s - 1) * R s) := by
    have hdec : (fun s : ℝ ↦ s * (s - 1) * g'' s) =
        fun s : ℝ ↦ (s * (s - 1) * g'' (1 / 2) + s * (s - 1) * ((s - 1 / 2) * C₁)) +
          s * (s - 1) * R s := by ext s; dsimp [R]; ring
    rw [hdec, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, hlin, add_zero]
  have hmain_eq : edgeFlowRateExact v (a h) (b h) (n h) -
      edgeFlowRateTrap v (a h) (b h) (n h) - L ^ 3 * edgeTrapLeadingCoeff v xMid (n h) =
      (L / 2) * ∫ s in (0 : ℝ)..1, s * (s - 1) * R s := by
    rw [show edgeFlowRateExact v (a h) (b h) (n h) = L * ∫ s in (0 : ℝ)..1, g s from rfl,
      ← htrap, ← hlead, ← mul_sub, hpeano]
    simp only [sub_zero]
    rw [hsum_int]; ring
  have hR_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |R s| ≤ M * L ^ 4 := fun s hs ↦ by
    let ψ : ℝ → ℝ := fun t ↦ g'' t - g'' (1 / 2) - (t - 1 / 2) * C₁
    have hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ) (n h)) t := by
      intro t ht; have hmem := hS_sub (hγ_mem t ht)
      have hFt := ((hF.differentiableOn (by norm_num) _ hmem).differentiableAt
        (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
      have hdg'' : HasDerivAt g'' (inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ) (n h)) t := by
        simpa [g''] using (((hFt.comp_hasDerivAt t (hγ_diff t)).clm_apply
          (hasDerivAt_const t Δ)).clm_apply (hasDerivAt_const t Δ)).inner ℝ
            (hasDerivAt_const t (n h))
      have hdl : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) * C₁) C₁ t := by
        simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).mul_const C₁
      have heq_der : inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ) (n h) - C₁ =
          inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ) (n h) := by
        dsimp [C₁]; rw [inner_sub_left]
      rw [← heq_der]
      exact (hdg''.sub_const (g'' (1 / 2))).fun_sub hdl
    have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ) (n h)‖ ≤ M * L ^ 4 := by
      intro t ht
      have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hDF.differentiableOn (by norm_num) _ (hS_sub hw)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hS_sub hw)))
        hM hxMid_mem (hγ_mem t ht)
      have hzx : ‖γ t - xMid‖ ≤ L := by
        rw [show γ t - xMid = (t - 1 / 2) • Δ by rw [hγ_eq, ← hγ_half, hγ_eq]; module,
          norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hFdiff : ‖fderiv ℝ F (γ t) - fderiv ℝ F xMid‖ ≤ M * L :=
        hmvt.trans (mul_le_mul_of_nonneg_left hzx hM_nn)
      have h3 : ‖fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ‖ ≤ (M * L) * L * L * L := by
        have hs1 := (ContinuousLinearMap.le_opNorm _ Δ).trans
          (mul_le_mul_of_nonneg_right hFdiff (norm_nonneg _))
        have hs2 := (ContinuousLinearMap.le_opNorm _ Δ).trans
          (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _))
        exact (ContinuousLinearMap.le_opNorm _ Δ).trans
          (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _))
      calc ‖inner ℝ (fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ) (n h)‖
          ≤ ‖fderiv ℝ F (γ t) Δ Δ Δ - fderiv ℝ F xMid Δ Δ Δ‖ * ‖n h‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ((M * L) * L * L * L) * 1 := mul_le_mul h3 hn1 (norm_nonneg _) (by positivity)
        _ = M * L ^ 4 := by ring
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmvt_ψ := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hψ' t ht).hasDerivWithinAt) hψ_bound hhalf_mem hs
    have hψ_half : ψ (1 / 2) = 0 := by simp [ψ]
    have hdist : ‖s - (1 / 2 : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |R s| = ‖ψ s - ψ (1 / 2)‖ := by dsimp [R, ψ] at hψ_half ⊢; rw [hψ_half, sub_zero]
      _ ≤ (M * L ^ 4) * ‖s - (1 / 2 : ℝ)‖ := hmvt_ψ
      _ ≤ (M * L ^ 4) * 1 := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = M * L ^ 4 := mul_one _
  have hint_bound : |∫ s in (0 : ℝ)..1, s * (s - 1) * R s| ≤ M * L ^ 4 := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hmono : ∫ s in (0 : ℝ)..1, |s * (s - 1) * R s| ≤ ∫ s in (0 : ℝ)..1, M * L ^ 4 := by
      refine intervalIntegral.integral_mono_on zero_le_one hi3.abs intervalIntegrable_const ?_
      intro s hs
      have hss : |s * (s - 1)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hs.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        nlinarith [hs.1, hs.2]
      rw [abs_mul]
      calc |s * (s - 1)| * |R s| ≤ 1 * |R s| :=
            mul_le_mul_of_nonneg_right hss (abs_nonneg _)
        _ = |R s| := one_mul _
        _ ≤ M * L ^ 4 := hR_bound s hs
    exact hmono.trans_eq (by simp)
  rw [hmain_eq, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (norm_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (L / 2) * |∫ s in (0 : ℝ)..1, s * (s - 1) * R s|
      ≤ (L / 2) * (M * L ^ 4) := mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = M / 2 * ‖L ^ 5‖ := by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]; ring

end EdgeTrapezoidal

end LagrangianMCV

end Papers.arxiv_2605_04660

end
