module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs
import PaperLib.Analysis.ODE.IntegratingFactor
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_30515.ExactIdentities
import Papers.arxiv_2609_30515.ModelReduction
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Asymptotic WKB Pulse Analysis and Recovered Profiles (`arXiv:2609.30515v1`)

Formalizes §2.2 and Remarks 1–2 (`arxiv-submission-01.tex:327-399`) of Gomez and Plotkin:
1. the Liouville WKB transformation reducing the second-order traveling pulse equation for `i_e`
   to `ε² φ'' = Q φ` with `Q(u) = c₀² / 4 - g₁(u)`;
2. the quadratic Taylor expansion of the WKB phase integral around `u = 0` and the first three
   Gaussian moments of `infectedAsy`;
3. the asymptotic recovered ODE Eqs. (19a)–(19b), integrability, boundary decay at `±∞`,
   differentiation and verification of `recoveredAsy`, and backward-integrating-factor
   uniqueness;
4. equivalence between `g₁_asy(0) = 0`, `g₁_asy'(0) σ_asy² = c_asy` and `SolvesAsyClosureSystem`;
5. Remark 1 (`arxiv-submission-01.tex:379`): integrating the recovered ODE over `ℝ` to deduce
   `S_asy + I_asy + R_asy = 1`;
6. Remark 2 (`arxiv-submission-01.tex:383`): the explicit `erfc` formula for `r_asy(u)` on `u ≥ 0`,
   its value at `0` in terms of `erfcU`, and the rescaled IVP for `ρ(u) = r_asy(u) / r_asy(0)`.

## Formalization Note

In `arxiv-submission-01.tex:388` (Remark 2), the displayed expression for `r_asy(0)` prints
`m² σ² / (2 c_asy²)` with a missing `asy` subscript on `σ`; lines 391 and 395 consistently write
`σ_asy²`. The formalization uses `σ_asy²`.
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Liouville WKB Transformation -/

/-- WKB turning-point potential `Q(u) = c₀² / 4 - g₁(u)`. -/
noncomputable def wkbQ (c₀ : ℝ) (g₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c₀ ^ 2 / 4 - g₁ u

/-- Unfolding formula for `wkbQ`. -/
theorem wkbQ_def : wkbQ = fun c₀ g₁ u ↦ c₀ ^ 2 / 4 - g₁ u := by
  rfl

/-- Pointwise evaluation formula for `wkbQ`. -/
@[simp]
theorem wkbQ_apply (c₀ : ℝ) (g₁ : ℝ → ℝ) (u : ℝ) :
    wkbQ c₀ g₁ u = c₀ ^ 2 / 4 - g₁ u := by
  rfl

/-- Liouville WKB ansatz `i_e(u) = exp(-c₀ / (2 ε) * u) * φ(u)`. -/
noncomputable def wkbTransform (c₀ ε : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-c₀ / (2 * ε) * u) * φ u

/-- Unfolding formula for `wkbTransform`. -/
theorem wkbTransform_def :
    wkbTransform = fun c₀ ε φ u ↦ Real.exp (-c₀ / (2 * ε) * u) * φ u := by
  rfl

/-- Pointwise evaluation formula for `wkbTransform`. -/
@[simp]
theorem wkbTransform_apply (c₀ ε : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    wkbTransform c₀ ε φ u = Real.exp (-c₀ / (2 * ε) * u) * φ u := by
  rfl

/-- First derivative of the Liouville WKB transform `u ↦ exp(-c₀ / (2 ε) * u) * φ(u)`. -/
theorem hasDerivAt_wkbTransform {c₀ ε u φ'_u : ℝ} {φ : ℝ → ℝ}
    (hφ : HasDerivAt φ φ'_u u) :
    HasDerivAt (wkbTransform c₀ ε φ)
      (Real.exp (-c₀ / (2 * ε) * u) * (φ'_u - c₀ / (2 * ε) * φ u)) u := by
  have hexp : HasDerivAt (fun v ↦ Real.exp (-c₀ / (2 * ε) * v))
      (Real.exp (-c₀ / (2 * ε) * u) * (-c₀ / (2 * ε))) u :=
    (hasDerivAt_const_mul (-c₀ / (2 * ε))).exp
  refine (hexp.mul hφ).congr_deriv ?_
  ring

/-- Second derivative of the Liouville WKB transform. -/
theorem hasDerivAt_wkbTransform_deriv {c₀ ε u φ'_u φ''_u : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : HasDerivAt φ φ'_u u) (hφ' : HasDerivAt φ' φ''_u u) :
    HasDerivAt (fun v ↦ Real.exp (-c₀ / (2 * ε) * v) * (φ' v - c₀ / (2 * ε) * φ v))
      (Real.exp (-c₀ / (2 * ε) * u) *
        (φ''_u - c₀ / (2 * ε) * φ'_u - c₀ / (2 * ε) * φ' u + c₀ ^ 2 / (4 * ε ^ 2) * φ u))
      u := by
  have hexp : HasDerivAt (fun v ↦ Real.exp (-c₀ / (2 * ε) * v))
      (Real.exp (-c₀ / (2 * ε) * u) * (-c₀ / (2 * ε))) u :=
    (hasDerivAt_const_mul (-c₀ / (2 * ε))).exp
  have hinner : HasDerivAt (fun v ↦ φ' v - c₀ / (2 * ε) * φ v)
      (φ''_u - c₀ / (2 * ε) * φ'_u) u :=
    hφ'.sub (hφ.const_mul (c₀ / (2 * ε)))
  refine (hexp.mul hinner).congr_deriv ?_
  ring

/-- Liouville WKB ODE identity:
`ε² i_e'' + (ε c₀) i_e' + g₁ i_e = exp(-c₀ / (2 ε) * u) * (ε² φ'' - Q(u) φ)`. -/
theorem wkbTransform_ode_identity {c₀ ε u : ℝ} (hε : ε ≠ 0)
    {g₁ i_e i_e' i_e'' φ φ' φ'' : ℝ → ℝ}
    (hi_eq : ∀ v, i_e v = Real.exp (-c₀ / (2 * ε) * v) * φ v)
    (hi_d1 : ∀ v, HasDerivAt i_e (i_e' v) v)
    (hi_d2 : HasDerivAt i_e' (i_e'' u) u)
    (hφ_d1 : ∀ v, HasDerivAt φ (φ' v) v)
    (hφ_d2 : HasDerivAt φ' (φ'' u) u) :
    ε ^ 2 * i_e'' u + (ε * c₀) * i_e' u + g₁ u * i_e u =
      Real.exp (-c₀ / (2 * ε) * u) * (ε ^ 2 * φ'' u - wkbQ c₀ g₁ u * φ u) := by
  have hi_eq_fn : i_e = wkbTransform c₀ ε φ := funext hi_eq
  have hi'_eq : ∀ v, i_e' v =
      Real.exp (-c₀ / (2 * ε) * v) * (φ' v - c₀ / (2 * ε) * φ v) := fun v ↦ by
    have h1 := hasDerivAt_wkbTransform (c₀ := c₀) (ε := ε) (hφ_d1 v)
    rw [← hi_eq_fn] at h1
    exact (hi_d1 v).unique h1
  have hd2_expr : HasDerivAt i_e' (Real.exp (-c₀ / (2 * ε) * u) *
      (φ'' u - c₀ / (2 * ε) * φ' u - c₀ / (2 * ε) * φ' u +
        c₀ ^ 2 / (4 * ε ^ 2) * φ u)) u := by
    rw [show i_e' = fun v ↦ Real.exp (-c₀ / (2 * ε) * v) * (φ' v - c₀ / (2 * ε) * φ v) from
      funext hi'_eq]
    exact hasDerivAt_wkbTransform_deriv (hφ_d1 u) hφ_d2
  rw [hi_d2.unique hd2_expr, hi'_eq u, hi_eq u, wkbQ_apply]
  field_simp [hε]
  ring

/-- Liouville WKB ODE equivalence: `i_e` solves `ε² i_e'' + (ε c₀) i_e' + g₁ i_e = 0` at `u` iff
`φ` solves `ε² φ'' = Q(u) φ` at `u`. -/
theorem wkbTransform_ode_iff {c₀ ε u : ℝ} (hε : ε ≠ 0)
    {g₁ i_e i_e' i_e'' φ φ' φ'' : ℝ → ℝ}
    (hi_eq : ∀ v, i_e v = Real.exp (-c₀ / (2 * ε) * v) * φ v)
    (hi_d1 : ∀ v, HasDerivAt i_e (i_e' v) v)
    (hi_d2 : HasDerivAt i_e' (i_e'' u) u)
    (hφ_d1 : ∀ v, HasDerivAt φ (φ' v) v)
    (hφ_d2 : HasDerivAt φ' (φ'' u) u) :
    ε ^ 2 * i_e'' u + (ε * c₀) * i_e' u + g₁ u * i_e u = 0 ↔
      ε ^ 2 * φ'' u = wkbQ c₀ g₁ u * φ u := by
  rw [wkbTransform_ode_identity hε hi_eq hi_d1 hi_d2 hφ_d1 hφ_d2, mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne', sub_eq_zero]

/-! ### 2. WKB Phase Integral Taylor Expansion and Gaussian Moments -/

/-- WKB phase function `F(u) = (c₀ / 2) * u + ∫ v in u..L, √(Q(v))`. -/
noncomputable def wkbPhase (c₀ : ℝ) (g₁ : ℝ → ℝ) (L u : ℝ) : ℝ :=
  (c₀ / 2) * u + ∫ v in u..L, Real.sqrt (wkbQ c₀ g₁ v)

/-- Unfolding formula for `wkbPhase`. -/
theorem wkbPhase_def :
    wkbPhase = fun c₀ g₁ L u ↦ (c₀ / 2) * u + ∫ v in u..L, Real.sqrt (wkbQ c₀ g₁ v) := by
  rfl

/-- Pointwise evaluation formula for `wkbPhase`. -/
@[simp]
theorem wkbPhase_apply (c₀ : ℝ) (g₁ : ℝ → ℝ) (L u : ℝ) :
    wkbPhase c₀ g₁ L u = (c₀ / 2) * u + ∫ v in u..L, Real.sqrt (wkbQ c₀ g₁ v) := by
  rfl

/-- Formal derivative of `wkbPhase`: `F'(u) = c₀ / 2 - √(Q(u))`. -/
noncomputable def wkbPhaseDeriv (c₀ : ℝ) (g₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c₀ / 2 - Real.sqrt (wkbQ c₀ g₁ u)

/-- Unfolding formula for `wkbPhaseDeriv`. -/
theorem wkbPhaseDeriv_def :
    wkbPhaseDeriv = fun c₀ g₁ u ↦ c₀ / 2 - Real.sqrt (wkbQ c₀ g₁ u) := by
  rfl

/-- Pointwise evaluation formula for `wkbPhaseDeriv`. -/
@[simp]
theorem wkbPhaseDeriv_apply (c₀ : ℝ) (g₁ : ℝ → ℝ) (u : ℝ) :
    wkbPhaseDeriv c₀ g₁ u = c₀ / 2 - Real.sqrt (wkbQ c₀ g₁ u) := by
  rfl

/-- Derivative of `wkbPhase` on `(-δ, δ)`. -/
theorem hasDerivAt_wkbPhase {c₀ L δ u : ℝ} {g₁ : ℝ → ℝ} (hδ : 0 < δ) (hu : u ∈ Ioo (-δ) δ)
    (hg_cont : ContinuousOn g₁ (Icc (-δ) δ))
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) :
    HasDerivAt (wkbPhase c₀ g₁ L) (wkbPhaseDeriv c₀ g₁ u) u := by
  have hf_cont : ContinuousOn (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) (Icc (-δ) δ) :=
    (continuousOn_const.sub hg_cont).sqrt
  have hf_int : ∀ x ∈ Icc (-δ) δ,
      IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 x := fun x hx ↦
    (hf_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx)).intervalIntegrable
  have hphase_eq : EqOn (wkbPhase c₀ g₁ L)
      (fun x ↦ (c₀ / 2) * x + ((∫ v in (0 : ℝ)..L, Real.sqrt (wkbQ c₀ g₁ v)) -
        ∫ v in (0 : ℝ)..x, Real.sqrt (wkbQ c₀ g₁ v)))
      (Icc (-δ) δ) := fun x hx ↦ by
    dsimp only
    rw [wkbPhase_apply, intervalIntegral.integral_interval_sub_left hL_int (hf_int x hx)]
  have hnhds : Icc (-δ) δ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  let f_ext : ℝ → ℝ := fun v ↦ Real.sqrt (wkbQ c₀ g₁ (projIcc (-δ) δ (by linarith) v))
  have hf_ext_cont : Continuous f_ext :=
    hf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun v ↦
      Subtype.mem _
  have hint_eq : EqOn (fun x ↦ ∫ v in (0 : ℝ)..x, Real.sqrt (wkbQ c₀ g₁ v))
      (fun x ↦ ∫ v in (0 : ℝ)..x, f_ext v) (Icc (-δ) δ) := fun x hx ↦ by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    have hv_mem : v ∈ Icc (-δ) δ := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx hv
    simp only [f_ext, projIcc_of_mem (by linarith : -δ ≤ δ) hv_mem]
  have hd_int : HasDerivAt (fun x ↦ ∫ v in (0 : ℝ)..x, Real.sqrt (wkbQ c₀ g₁ v))
      (Real.sqrt (wkbQ c₀ g₁ u)) u := by
    have hd := (hf_ext_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hfu : f_ext u = Real.sqrt (wkbQ c₀ g₁ u) := by
      simp only [f_ext, projIcc_of_mem (by linarith : -δ ≤ δ) (Ioo_subset_Icc_self hu)]
    rw [← hfu]
    exact hd.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun x hx ↦ hint_eq hx)
  have hd_add := (hasDerivAt_const_mul (c₀ / 2)).add
    (hd_int.const_sub (∫ v in (0 : ℝ)..L, Real.sqrt (wkbQ c₀ g₁ v)))
  refine (hd_add.congr_of_eventuallyEq
    (Filter.mem_of_superset hnhds fun x hx ↦ (hphase_eq hx).trans ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply]
  · rw [wkbPhaseDeriv_apply]; ring

/-- Derivative of `wkbPhase` at `u = 0` vanishes (`F'(0) = 0`) when `g₁(0) = 0` and `0 < c₀`. -/
theorem hasDerivAt_wkbPhase_zero {c₀ L δ : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀) (hg₀ : g₁ 0 = 0)
    (hδ : 0 < δ) (hg_cont : ContinuousOn g₁ (Icc (-δ) δ))
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) :
    HasDerivAt (wkbPhase c₀ g₁ L) 0 0 := by
  refine (hasDerivAt_wkbPhase hδ ⟨by linarith, hδ⟩ hg_cont hL_int).congr_deriv ?_
  rw [wkbPhaseDeriv_apply, wkbQ_apply, hg₀, sub_zero,
    show c₀ ^ 2 / 4 = (c₀ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity), sub_self]

/-- Second derivative of `wkbPhase` at `u = 0`: `F''(0) = g₁'(0) / c₀`. -/
theorem hasDerivAt_wkbPhaseDeriv_zero {c₀ g₁_0 : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀) (hg₀ : g₁ 0 = 0)
    (hg_deriv : HasDerivAt g₁ g₁_0 0) :
    HasDerivAt (wkbPhaseDeriv c₀ g₁) (g₁_0 / c₀) 0 := by
  have hQ_pos : wkbQ c₀ g₁ 0 ≠ 0 := by
    rw [wkbQ_apply, hg₀, sub_zero]
    positivity
  have hQ_deriv : HasDerivAt (wkbQ c₀ g₁) (-g₁_0) 0 := by
    simpa only [wkbQ_def] using hg_deriv.const_sub (c₀ ^ 2 / 4)
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (wkbQ c₀ g₁ u))
      (-g₁_0 / (2 * Real.sqrt (wkbQ c₀ g₁ 0))) 0 :=
    hQ_deriv.sqrt hQ_pos
  have hsqrt_val : 2 * Real.sqrt (wkbQ c₀ g₁ 0) = c₀ := by
    rw [wkbQ_apply, hg₀, sub_zero, show c₀ ^ 2 / 4 = (c₀ / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  rw [hsqrt_val] at hsqrt
  refine (hsqrt.const_sub (c₀ / 2)).congr_deriv ?_
  ring

/-- Quadratic Taylor expansion `F(u) - F(0) = (g₁_0 / (2 c₀)) u² + o(u²)` as `u → 0` under only
local continuity and differentiability of `g₁` at `0`. -/
theorem wkbPhase_taylor_isLittleO {c₀ L δ g₁_0 : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀)
    (hg₀ : g₁ 0 = 0) (hg_deriv : HasDerivAt g₁ g₁_0 0) (hδ : 0 < δ)
    (hg_cont : ContinuousOn g₁ (Icc (-δ) δ))
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) :
    (fun u ↦ wkbPhase c₀ g₁ L u - wkbPhase c₀ g₁ L 0 - (g₁_0 / (2 * c₀)) * u ^ 2) =o[𝓝 0]
      (fun u ↦ u ^ 2) := by
  let F := wkbPhase c₀ g₁ L
  let R : ℝ → ℝ := fun u ↦ F u - F 0 - (g₁_0 / (2 * c₀)) * u ^ 2
  have hF'0 : wkbPhaseDeriv c₀ g₁ 0 = 0 := by
    rw [wkbPhaseDeriv_apply, wkbQ_apply, hg₀, sub_zero,
      show c₀ ^ 2 / 4 = (c₀ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity), sub_self]
  have hR'_o : (fun u ↦ wkbPhaseDeriv c₀ g₁ u - (g₁_0 / c₀) * u) =o[𝓝 0] (fun u ↦ u) := by
    simpa only [sub_zero, hF'0, smul_eq_mul, mul_comm] using
      (hasDerivAt_wkbPhaseDeriv_zero hc₀ hg₀ hg_deriv).isLittleO
  rw [Asymptotics.isLittleO_iff] at hR'_o ⊢
  intro ε hε
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp (hR'_o hε)
  let r := min δ r₁
  have hr : 0 < r := lt_min hδ hr₁
  filter_upwards [Metric.ball_mem_nhds 0 hr] with u hu_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu_ball
  have hR_deriv : ∀ v, |v| ≤ |u| →
      HasDerivAt R (wkbPhaseDeriv c₀ g₁ v - (g₁_0 / c₀) * v) v := fun v hv ↦ by
    have hv_Ioo : v ∈ Ioo (-δ) δ := abs_lt.mp (hv.trans_lt (hu_ball.trans_le (min_le_left _ _)))
    have hq : HasDerivAt (fun x : ℝ ↦ (g₁_0 / (2 * c₀)) * x ^ 2) ((g₁_0 / c₀) * v) v := by
      convert ((hasDerivAt_pow 2 v).const_mul (g₁_0 / (2 * c₀))) using 1
      simp only [Nat.cast_ofNat]
      ring
    exact ((hasDerivAt_wkbPhase hδ hv_Ioo hg_cont hL_int).sub_const (F 0)).sub hq
  have hbound : ∀ v, |v| ≤ |u| → ‖wkbPhaseDeriv c₀ g₁ v - (g₁_0 / c₀) * v‖ ≤ ε * ‖u‖ :=
    fun v hv ↦ by
      have hv_ball : v ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact hv.trans_lt (hu_ball.trans_le (min_le_right _ _))
      exact (hr₁_ball hv_ball).trans
        (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hv) hε.le)
  have hmvt : ‖R u - R 0‖ ≤ ε * ‖u ^ 2‖ := by
    rcases le_total 0 u with hu | hu
    · have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun v hv ↦ (hR_deriv v (by
          rw [abs_of_nonneg hv.1, abs_of_nonneg hu]; exact hv.2)).hasDerivWithinAt)
        (fun v hv ↦ hbound v (by
          rw [abs_of_nonneg hv.1, abs_of_nonneg hu]; exact hv.2.le))
        u (right_mem_Icc.mpr hu)
      refine h.trans_eq ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg (sq_nonneg u),
        sub_zero]
      ring
    · have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun v hv ↦ (hR_deriv v (by
          rw [abs_of_nonpos hv.2, abs_of_nonpos hu]; exact neg_le_neg hv.1)).hasDerivWithinAt)
        (fun v hv ↦ hbound v (by
          rw [abs_of_nonpos hv.2.le, abs_of_nonpos hu]; exact neg_le_neg hv.1))
        0 (right_mem_Icc.mpr hu)
      rw [norm_sub_rev] at h
      refine h.trans_eq ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hu, abs_of_nonneg (sq_nonneg u),
        zero_sub]
      ring
  have hR0 : R 0 = 0 := by simp [R]
  simpa only [hR0, sub_zero] using hmvt

/-- Quadratic Taylor expansion of the WKB integral `∫ v in u..L, √(Q(v))` around `u = 0`
(`arxiv-submission-01.tex:341`). -/
theorem wkbPhase_integral_taylor_isLittleO {c₀ L δ g₁_0 : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀)
    (hg₀ : g₁ 0 = 0) (hg_deriv : HasDerivAt g₁ g₁_0 0) (hδ : 0 < δ)
    (hg_cont : ContinuousOn g₁ (Icc (-δ) δ))
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) :
    (fun u ↦ (∫ v in u..L, Real.sqrt (wkbQ c₀ g₁ v)) -
        ((∫ v in (0 : ℝ)..L, Real.sqrt (wkbQ c₀ g₁ v)) -
          Real.sqrt (wkbQ c₀ g₁ 0) * u + (g₁_0 / (4 * Real.sqrt (wkbQ c₀ g₁ 0))) * u ^ 2))
      =o[𝓝 0] (fun u ↦ u ^ 2) := by
  have hsqrt0 : Real.sqrt (wkbQ c₀ g₁ 0) = c₀ / 2 := by
    rw [wkbQ_apply, hg₀, sub_zero, show c₀ ^ 2 / 4 = (c₀ / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have heq : (fun u ↦ (∫ v in u..L, Real.sqrt (wkbQ c₀ g₁ v)) -
      ((∫ v in (0 : ℝ)..L, Real.sqrt (wkbQ c₀ g₁ v)) -
        Real.sqrt (wkbQ c₀ g₁ 0) * u + (g₁_0 / (4 * Real.sqrt (wkbQ c₀ g₁ 0))) * u ^ 2)) =
      fun u ↦ wkbPhase c₀ g₁ L u - wkbPhase c₀ g₁ L 0 - (g₁_0 / (2 * c₀)) * u ^ 2 := by
    ext u
    rw [hsqrt0, wkbPhase_apply, wkbPhase_apply]
    ring
  rw [heq]
  exact wkbPhase_taylor_isLittleO hc₀ hg₀ hg_deriv hδ hg_cont hL_int

/-- Explicit formula for the degree-2 Taylor polynomial
`taylorWithinEval (wkbPhase c₀ g₁ L) 2 univ 0` via `TauCeti.taylorWithinEval_univ_two`. -/
theorem wkbPhase_taylorWithinEval_two {c₀ L δ g₁_0 : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀)
    (hg₀ : g₁ 0 = 0) (hg_deriv : HasDerivAt g₁ g₁_0 0) (hδ : 0 < δ)
    (hg_cont : ContinuousOn g₁ (Icc (-δ) δ))
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) (u : ℝ) :
    taylorWithinEval (wkbPhase c₀ g₁ L) 2 univ 0 u =
      wkbPhase c₀ g₁ L 0 + (g₁_0 / (2 * c₀)) * u ^ 2 := by
  rw [TauCeti.taylorWithinEval_univ_two,
    (hasDerivAt_wkbPhase_zero hc₀ hg₀ hδ hg_cont hL_int).deriv]
  have heq_deriv : deriv (wkbPhase c₀ g₁ L) =ᶠ[𝓝 0] wkbPhaseDeriv c₀ g₁ := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ] with v hv
    exact (hasDerivAt_wkbPhase hδ hv hg_cont hL_int).deriv
  rw [heq_deriv.deriv_eq, (hasDerivAt_wkbPhaseDeriv_zero hc₀ hg₀ hg_deriv).deriv]
  ring

/-- Cubic `O(u³)` Taylor remainder bound for `wkbPhase` when `g₁` is `C²` on `[-δ, δ]` and
`Q > 0` on `[-δ, δ]`. -/
theorem wkbPhase_taylor_isBigO_cube {c₀ L δ g₁_0 : ℝ} {g₁ : ℝ → ℝ} (hc₀ : 0 < c₀)
    (hg₀ : g₁ 0 = 0) (hg_deriv : HasDerivAt g₁ g₁_0 0) (hδ : 0 < δ)
    (hg_c2 : ContDiffOn ℝ 2 g₁ (Icc (-δ) δ))
    (hQ_pos : ∀ v ∈ Icc (-δ) δ, 0 < wkbQ c₀ g₁ v)
    (hL_int : IntervalIntegrable (fun v ↦ Real.sqrt (wkbQ c₀ g₁ v)) volume 0 L) :
    (fun u ↦ wkbPhase c₀ g₁ L u - wkbPhase c₀ g₁ L 0 - (g₁_0 / (2 * c₀)) * u ^ 2)
      =O[𝓝 0] (fun u ↦ u ^ 3) := by
  have hg_cont : ContinuousOn g₁ (Icc (-δ) δ) := hg_c2.continuousOn
  have hQ_c2 : ContDiffOn ℝ 2 (wkbQ c₀ g₁) (Ioo (-δ) δ) :=
    contDiffOn_const.sub (hg_c2.mono Ioo_subset_Icc_self)
  have hF'_c2 : ContDiffOn ℝ 2 (wkbPhaseDeriv c₀ g₁) (Ioo (-δ) δ) :=
    contDiffOn_const.sub (hQ_c2.sqrt fun v hv ↦ (hQ_pos v (Ioo_subset_Icc_self hv)).ne')
  have hF_diff : DifferentiableOn ℝ (wkbPhase c₀ g₁ L) (Ioo (-δ) δ) := fun v hv ↦
    (hasDerivAt_wkbPhase hδ hv hg_cont hL_int).differentiableAt.differentiableWithinAt
  have hF_deriv_eq : EqOn (deriv (wkbPhase c₀ g₁ L)) (wkbPhaseDeriv c₀ g₁) (Ioo (-δ) δ) :=
    fun v hv ↦ (hasDerivAt_wkbPhase hδ hv hg_cont hL_int).deriv
  have hF_c3 : ContDiffOn ℝ (((2 : ℕ∞) : ℕ∞ω) + 1) (wkbPhase c₀ g₁ L) (Ioo (-δ) δ) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨hF_diff, by simp, hF'_c2.congr hF_deriv_eq⟩
  have hF_c3_nat : ContDiffOn ℝ (3 : ℕ) (wkbPhase c₀ g₁ L) (Ioo (-δ) δ) :=
    hF_c3.of_le (by norm_num)
  have hF_c3_at : ∀ t ∈ Icc (-(δ / 2)) (δ / 2), ContDiffAt ℝ (3 : ℕ) (wkbPhase c₀ g₁ L) t :=
    fun t ht ↦ hF_c3_nat.contDiffAt (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have h3_within : ContinuousOn (iteratedDerivWithin 3 (wkbPhase c₀ g₁ L) (Ioo (-δ) δ))
      (Icc (-(δ / 2)) (δ / 2)) :=
    (hF_c3_nat.continuousOn_iteratedDerivWithin (m := 3) (by norm_num)
      isOpen_Ioo.uniqueDiffOn).mono (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h3_cont : ContinuousOn (iteratedDeriv 3 (wkbPhase c₀ g₁ L)) (Icc (-(δ / 2)) (δ / 2)) :=
    h3_within.congr fun t ht ↦
      (iteratedDerivWithin_eq_iteratedDeriv (isOpen_Ioo (a := -δ) (b := δ)).uniqueDiffOn
        (hF_c3_at t ht) ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image h3_cont.abs
  refine Asymptotics.isBigO_iff.2 ⟨max M 0 / 6, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : -(δ / 2) < 0) (by linarith : (0 : ℝ) < δ / 2)]
    with u hu
  have hu_sub : uIcc (0 : ℝ) u ⊆ Icc (-(δ / 2)) (δ / 2) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := wkbPhase c₀ g₁ L) (n := 2)
    (M := max M 0) (x₀ := 0) (x := u)
    (fun t ht ↦ hF_c3_at t (hu_sub ht))
    (fun t ht ↦ (hM (mem_image_of_mem _ (hu_sub (uIoo_subset_uIcc_self ht)))).trans
      (le_max_left _ _))
  rw [wkbPhase_taylorWithinEval_two hc₀ hg₀ hg_deriv hδ hg_cont hL_int] at hrem
  simp only [sub_zero, Nat.factorial] at hrem
  have h1 : wkbPhase c₀ g₁ L u - wkbPhase c₀ g₁ L 0 - g₁_0 / (2 * c₀) * u ^ 2 =
      wkbPhase c₀ g₁ L u - (wkbPhase c₀ g₁ L 0 + g₁_0 / (2 * c₀) * u ^ 2) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, h1]
  exact hrem.trans_eq (by ring)

/-- Second-moment integrability of `u ↦ u² * infectedAsy I_asy σ_asy u`. -/
theorem integrable_sq_mul_infectedAsy (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    Integrable (fun u ↦ u ^ 2 * infectedAsy I_asy σ_asy u) := by
  have h_eq : (fun u ↦ u ^ 2 * infectedAsy I_asy σ_asy u) =
      fun u ↦ (I_asy / (σ_asy * Real.sqrt (2 * Real.pi))) *
        (u ^ 2 * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))) := by
    ext u
    rw [infectedAsy_eq hσ]
    ring
  rw [h_eq]
  refine Integrable.const_mul ?_ _
  have h_dom := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ_asy ^ 2))).const_mul
    (4 * σ_asy ^ 2)
  refine h_dom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  have hbound : u ^ 2 / (4 * σ_asy ^ 2) ≤ Real.exp (u ^ 2 / (4 * σ_asy ^ 2)) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have hexp : Real.exp (u ^ 2 / (4 * σ_asy ^ 2)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)) =
      Real.exp (-(1 / (4 * σ_asy ^ 2)) * u ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
  calc u ^ 2 * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))
      = 4 * σ_asy ^ 2 * ((u ^ 2 / (4 * σ_asy ^ 2)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))) := by
        field_simp [hσ.ne']
    _ ≤ 4 * σ_asy ^ 2 * (Real.exp (u ^ 2 / (4 * σ_asy ^ 2)) *
        Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))) := by gcongr
    _ = 4 * σ_asy ^ 2 * Real.exp (-(1 / (4 * σ_asy ^ 2)) * u ^ 2) := by rw [hexp]

/-- First-moment integrability of `u ↦ u * infectedAsy I_asy σ_asy u`. -/
theorem integrable_id_mul_infectedAsy (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    Integrable (fun u ↦ u * infectedAsy I_asy σ_asy u) := by
  have hdom : Integrable (fun u ↦ |infectedAsy I_asy σ_asy u| +
      |u ^ 2 * infectedAsy I_asy σ_asy u|) :=
    (integrable_infectedAsy I_asy σ_asy).norm.add (integrable_sq_mul_infectedAsy I_asy hσ).norm
  have hmeas : AEStronglyMeasurable (fun u ↦ u * infectedAsy I_asy σ_asy u) volume :=
    continuous_id.aestronglyMeasurable.mul (integrable_infectedAsy I_asy σ_asy).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hle : |u| * |infectedAsy I_asy σ_asy u| ≤
      |infectedAsy I_asy σ_asy u| + u ^ 2 * |infectedAsy I_asy σ_asy u| := by
    nlinarith [abs_nonneg (infectedAsy I_asy σ_asy u), sq_abs u,
      show |u| ≤ 1 + |u| ^ 2 by nlinarith [sq_nonneg (|u| - 1 / 2)]]
  refine hle.trans_eq ?_
  simp only [abs_mul, abs_pow, sq_abs]

/-- First moment of `infectedAsy`: `∫ u, u * i_asy(u) du = 0`. -/
theorem integral_id_mul_infectedAsy (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    ∫ u, u * infectedAsy I_asy σ_asy u = 0 := by
  by_cases hI : I_asy = 0
  · simp [hI]
  have havg := pulseAvg_infectedAsy_id hσ hI
  rw [pulseAvg_apply] at havg
  exact (mul_eq_zero.mp havg).resolve_left (inv_ne_zero hI)

/-- Second moment of `infectedAsy`: `∫ u, u² * i_asy(u) du = I_asy * σ_asy²`. -/
theorem integral_sq_mul_infectedAsy (I_asy : ℝ) {σ_asy : ℝ} (hσ : 0 < σ_asy) :
    ∫ u, u ^ 2 * infectedAsy I_asy σ_asy u = I_asy * σ_asy ^ 2 := by
  by_cases hI : I_asy = 0
  · simp [hI]
  have havg := pulseAvg_infectedAsy_sq hσ hI
  rw [pulseAvg_apply] at havg
  calc ∫ u, u ^ 2 * infectedAsy I_asy σ_asy u
      = I_asy * (I_asy⁻¹ * ∫ u, u ^ 2 * infectedAsy I_asy σ_asy u) := by
          rw [← mul_assoc, mul_inv_cancel₀ hI, one_mul]
    _ = I_asy * σ_asy ^ 2 := by rw [havg]

/-! ### 3. Asymptotic Recovered ODE, Boundary Decay, and Uniqueness -/

private lemma intervalIntegrable_comp_neg {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (a b : ℝ) :
    IntervalIntegrable (fun z ↦ K (-z)) volume a b := by
  simpa only [neg_mul, one_mul, div_neg, div_one, neg_neg] using
    (hK_int (-a) (-b)).comp_mul_left (c := -1)

private noncomputable def recoveredExponent (K : ℝ → ℝ) (R₀ m c_asy I_asy u : ℝ) : ℝ :=
  m / c_asy * u + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..u, K (-z)

private lemma continuous_recoveredExponent {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (R₀ m c_asy I_asy : ℝ) :
    Continuous (recoveredExponent K R₀ m c_asy I_asy) :=
  (continuous_const.mul continuous_id).add
    (continuous_const.mul (intervalIntegral.continuous_primitive
      (intervalIntegrable_comp_neg hK_int) 0))

private lemma hasDerivAt_recoveredExponent {K : ℝ → ℝ} (hK_cont : Continuous K)
    (R₀ m c_asy I_asy u : ℝ) :
    HasDerivAt (recoveredExponent K R₀ m c_asy I_asy)
      ((R₀ * I_asy * K (-u) + m) / c_asy) u := by
  have hint : HasDerivAt (fun x ↦ ∫ z in (0 : ℝ)..x, K (-z)) (K (-u)) u :=
    ((hK_cont.comp continuous_neg).integral_hasStrictDerivAt 0 u).hasDerivAt
  refine ((hasDerivAt_const_mul (m / c_asy)).add
    (hint.const_mul (R₀ * I_asy / c_asy))).congr_deriv ?_
  ring

private lemma recoveredIntegrand_eq_exp_mul {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (R₀ m c_asy I_asy σ_asy u v : ℝ) :
    Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)) =
      Real.exp (recoveredExponent K R₀ m c_asy I_asy u) *
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - recoveredExponent K R₀ m c_asy I_asy v) := by
  have hneg := intervalIntegrable_comp_neg hK_int
  rw [← intervalIntegral.integral_interval_sub_left (hneg 0 v) (hneg 0 u), ← Real.exp_add]
  congr 1
  simp only [recoveredExponent]
  ring

private lemma recoveredIntegrand_le_exp_neg_sq {K : ℝ → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m c_asy I_asy σ_asy u v : ℝ} (hc : 0 < c_asy) (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀)
    (hI : 0 ≤ I_asy) (huv : u ≤ v) :
    Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)) ≤
      Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hm_nonneg : 0 ≤ m / c_asy * (v - u) := mul_nonneg (div_nonneg hm hc.le) (sub_nonneg.mpr huv)
  have hR_nonneg : 0 ≤ R₀ * I_asy / c_asy * ∫ z in u..v, K (-z) :=
    mul_nonneg (div_nonneg (mul_nonneg hR₀ hI) hc.le)
      (intervalIntegral.integral_nonneg huv fun z _ ↦ hK_nonneg (-z))
  linarith [show -(1 / (2 * σ_asy ^ 2)) * v ^ 2 = -v ^ 2 / (2 * σ_asy ^ 2) by ring]

/-- `IntegrableOn` on `(u, ∞)` for the `recoveredAsy` integrand. -/
theorem integrableOn_recoveredAsyIntegrand {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (u : ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) (Set.Ioi u) := by
  have hA_cont := continuous_recoveredExponent hK_int R₀ m c_asy I_asy
  have hmeas : AEStronglyMeasurable
      (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) (volume.restrict (Set.Ioi u)) := by
    have hcont : Continuous (fun v ↦ Real.exp (recoveredExponent K R₀ m c_asy I_asy u) *
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - recoveredExponent K R₀ m c_asy I_asy v)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_pow 2).neg.div_const (2 * σ_asy ^ 2)).sub hA_cont))
    exact hcont.aestronglyMeasurable.restrict.congr (Filter.Eventually.of_forall fun v ↦
      (recoveredIntegrand_eq_exp_mul hK_int R₀ m c_asy I_asy σ_asy u v).symm)
  have hdom : IntegrableOn (fun v : ℝ ↦ Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)) (Set.Ioi u) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ_asy ^ 2))).integrableOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : u < v)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact recoveredIntegrand_le_exp_neg_sq hK_nonneg hc hm hR₀ hI hv.le

/-- Factored representation of `recoveredAsy` pulling the `u`-dependent exponential outside the
improper integral over `(u, ∞)`. -/
theorem recoveredAsy_eq_exp_mul_integral {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy u =
      (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy *
        Real.exp (m / c_asy * u + R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..u, K (-z)) *
        ∫ v in Set.Ioi u,
          Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * v -
            R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..v, K (-z)) := by
  rw [recoveredAsy_apply]
  have hcongr : (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
      R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) =
      fun v ↦ Real.exp (recoveredExponent K R₀ m c_asy I_asy u) *
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - recoveredExponent K R₀ m c_asy I_asy v) := by
    ext v
    exact recoveredIntegrand_eq_exp_mul hK_int R₀ m c_asy I_asy σ_asy u v
  rw [hcongr, integral_const_mul]
  simp only [recoveredExponent]
  ring_nf

private lemma setIntegral_Ioi_sub_interval {g : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hg_int : IntegrableOn g (Set.Ioi a)) :
    ∫ v in Set.Ioi x, g v = (∫ v in Set.Ioi a, g v) - ∫ v in a..x, g v := by
  have hunion : Set.Ioc a x ∪ Set.Ioi x = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hax
  have hdisj : Disjoint (Set.Ioc a x) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun _ hv1 hv2 ↦ not_lt.mpr hv1.2 hv2
  have hsplit : (∫ v in Set.Ioi a, g v) = (∫ v in Set.Ioc a x, g v) + ∫ v in Set.Ioi x, g v := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hax))
  rw [intervalIntegral.integral_of_le hax]
  linarith

/-- The exact formula `recoveredAsy` solves the asymptotic recovered ODE Eq. (19a) everywhere. -/
theorem hasDerivAt_recoveredAsy {K : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nonneg : ∀ z, 0 ≤ K z) {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy)
    (hσ : 0 < σ_asy) (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (u : ℝ) :
    HasDerivAt (recoveredAsy K R₀ m w c_asy I_asy σ_asy)
      ((R₀ * I_asy * K (-u) + m) / c_asy * recoveredAsy K R₀ m w c_asy I_asy σ_asy u -
        (1 - m - w) / c_asy * infectedAsy I_asy σ_asy u) u := by
  have hK_int : ∀ a b, IntervalIntegrable K volume a b := fun a b ↦ hK_cont.intervalIntegrable a b
  let A := recoveredExponent K R₀ m c_asy I_asy
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - A v)
  let J : ℝ → ℝ := fun x ↦ ∫ v in Set.Ioi x, g v
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  have hA_cont : Continuous A := continuous_recoveredExponent hK_int R₀ m c_asy I_asy
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (((continuous_pow 2).neg.div_const (2 * σ_asy ^ 2)).sub hA_cont)
  have hg_int_base : IntegrableOn g (Set.Ioi (u - 1)) := by
    have hfull := integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm hR₀ hI (u - 1)
    have hrew : (fun v ↦ Real.exp (A (u - 1)) * g v) =
        fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - (u - 1)) -
          R₀ * I_asy / c_asy * ∫ z in (u - 1)..v, K (-z)) := by
      ext v
      exact (recoveredIntegrand_eq_exp_mul hK_int R₀ m c_asy I_asy σ_asy (u - 1) v).symm
    have hmul : IntegrableOn (fun v ↦ Real.exp (A (u - 1)) * g v) (Set.Ioi (u - 1)) := by
      rwa [hrew]
    change Integrable g (volume.restrict (Set.Ioi (u - 1)))
    simpa only [inv_mul_cancel_left₀ (Real.exp_pos (A (u - 1))).ne'] using
      hmul.const_mul (Real.exp (A (u - 1)))⁻¹
  have hJ_deriv : HasDerivAt J (-g u) u := by
    have hrhs_deriv : HasDerivAt (fun x ↦ J (u - 1) - ∫ v in (u - 1)..x, g v) (-g u) u := by
      simpa only [zero_sub] using
        ((hg_cont.integral_hasStrictDerivAt (u - 1) u).hasDerivAt).const_sub (J (u - 1))
    exact hrhs_deriv.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : u - 1 < u)) fun x hx ↦
        setIntegral_Ioi_sub_interval hx.le hg_int_base)
  have hE_deriv : HasDerivAt (fun x ↦ Real.exp (A x))
      (Real.exp (A u) * ((R₀ * I_asy * K (-u) + m) / c_asy)) u :=
    (hasDerivAt_recoveredExponent hK_cont R₀ m c_asy I_asy u).exp
  have hprod := (hE_deriv.mul hJ_deriv).const_mul C
  have hr_eq : recoveredAsy K R₀ m w c_asy I_asy σ_asy =
      fun x ↦ C * (Real.exp (A x) * J x) := by
    ext x
    rw [recoveredAsy_eq_exp_mul_integral hK_int R₀ m w c_asy I_asy σ_asy x]
    dsimp only [A, J, C, g, recoveredExponent]
    simp only [sub_add_eq_sub_sub, mul_assoc]
  dsimp only [Pi.mul_def] at hprod
  rw [← hr_eq] at hprod
  refine hprod.congr_deriv ?_
  have hcancel : Real.exp (A u) * g u = Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)) := by
    simp only [g, ← Real.exp_add]
    congr 1
    ring
  rw [hr_eq, infectedAsy_eq hσ,
    show C * (Real.exp (A u) * ((R₀ * I_asy * K (-u) + m) / c_asy) * J u +
        Real.exp (A u) * -g u) =
      (R₀ * I_asy * K (-u) + m) / c_asy * (C * (Real.exp (A u) * J u)) -
        C * (Real.exp (A u) * g u) by ring,
    hcancel]
  dsimp only [C]
  ring

private lemma norm_recoveredAsy_eq (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    ‖recoveredAsy K R₀ m w c_asy I_asy σ_asy u‖ =
      |(1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy| *
        ∫ v in Set.Ioi u,
          Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
            R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)) := by
  rw [recoveredAsy_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)]

/-- Forward decay `r_asy(u) → 0` as `u → +∞` (Eq. (19b)). -/
theorem tendsto_recoveredAsy_atTop {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    Tendsto (recoveredAsy K R₀ m w c_asy I_asy σ_asy) atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun v ↦ Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)
  have hG_int : Integrable G := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ_asy ^ 2))
  have htend_tail : Tendsto (fun u : ℝ ↦ ∫ v in Set.Ioi u, G v) atTop (𝓝 0) := by
    have hdom : Tendsto (fun u : ℝ ↦ ∫ v, (Set.Ioi u).indicator G v) atTop
        (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖G v‖)
        (Filter.Eventually.of_forall fun u ↦
          (hG_int.indicator measurableSet_Ioi).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun v ↦
          norm_indicator_le_norm_self G v)
        hG_int.norm
        (Filter.Eventually.of_forall fun v ↦ tendsto_const_nhds.congr'
          (by filter_upwards [eventually_gt_atTop v] with u hu
              rw [Set.indicator_of_notMem (not_lt.mpr hu.le)]))
    rw [integral_zero] at hdom
    simpa only [integral_indicator measurableSet_Ioi] using hdom
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  have hnorm_bound : ∀ u, ‖recoveredAsy K R₀ m w c_asy I_asy σ_asy u‖ ≤
      |C| * ∫ v in Set.Ioi u, G v := fun u ↦ by
    rw [norm_recoveredAsy_eq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    exact setIntegral_mono_on
      (integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm hR₀ hI u)
      hG_int.integrableOn measurableSet_Ioi fun v (hv : u < v) ↦
        recoveredIntegrand_le_exp_neg_sq hK_nonneg hc hm hR₀ hI hv.le
  exact squeeze_zero_norm hnorm_bound (by simpa only [mul_zero] using htend_tail.const_mul |C|)

private lemma integral_Ioi_recovered_le_of_neg {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m c_asy I_asy σ_asy u : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (hu : u < 0) :
    (∫ v in Set.Ioi u,
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
          R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
      (c_asy / m) * Real.exp (-u ^ 2 / (8 * σ_asy ^ 2)) +
        (∫ v : ℝ, Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)) *
          Real.exp (m / (2 * c_asy) * u) := by
  have hint_full := integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm.le hR₀ hI u
  have hle : u ≤ u / 2 := by linarith
  have hdisj : Disjoint (Set.Ioc u (u / 2)) (Set.Ioi (u / 2)) :=
    Set.disjoint_left.mpr fun _ hv1 hv2 ↦ not_lt.mpr hv1.2 hv2
  rw [← Set.Ioc_union_Ioi_eq_Ioi hle, setIntegral_union hdisj measurableSet_Ioi
    (hint_full.mono_set Set.Ioc_subset_Ioi_self) (hint_full.mono_set (Set.Ioi_subset_Ioi hle))]
  have hpiece1 : (∫ v in Set.Ioc u (u / 2),
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
      (c_asy / m) * Real.exp (-u ^ 2 / (8 * σ_asy ^ 2)) := by
    have hdom1 : IntegrableOn
        (fun v : ℝ ↦ Real.exp (-u ^ 2 / (8 * σ_asy ^ 2)) * Real.exp (-(m / c_asy) * (v - u)))
        (Set.Ioc u (u / 2)) :=
      Continuous.integrableOn_Ioc (by fun_prop)
    have hmono1 : (∫ v in Set.Ioc u (u / 2),
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
          R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
        ∫ v in Set.Ioc u (u / 2),
          Real.exp (-u ^ 2 / (8 * σ_asy ^ 2)) * Real.exp (-(m / c_asy) * (v - u)) := by
      refine setIntegral_mono_on (hint_full.mono_set Set.Ioc_subset_Ioi_self) hdom1
        measurableSet_Ioc fun v hv ↦ ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hR_nonneg : 0 ≤ R₀ * I_asy / c_asy * ∫ z in u..v, K (-z) :=
        mul_nonneg (div_nonneg (mul_nonneg hR₀ hI) hc.le)
          (intervalIntegral.integral_nonneg hv.1.le fun z _ ↦ hK_nonneg (-z))
      have hdiv : -v ^ 2 / (2 * σ_asy ^ 2) ≤ -u ^ 2 / (8 * σ_asy ^ 2) := by
        have hv_sq : u ^ 2 / 4 ≤ v ^ 2 := by nlinarith [hv.2, hu]
        rw [neg_div, neg_div, neg_le_neg_iff,
          show u ^ 2 / (8 * σ_asy ^ 2) = (u ^ 2 / 4) / (2 * σ_asy ^ 2) by ring]
        exact div_le_div_of_nonneg_right hv_sq (by positivity)
      linarith
    have hint_eval : (∫ v in Set.Ioc u (u / 2), Real.exp (-(m / c_asy) * (v - u))) =
        (c_asy / m) * (1 - Real.exp (m / (2 * c_asy) * u)) := by
      let P : ℝ → ℝ := fun v ↦ -(c_asy / m) * Real.exp (-(m / c_asy) * (v - u))
      have hP : ∀ v ∈ Set.uIcc u (u / 2),
          HasDerivAt P (Real.exp (-(m / c_asy) * (v - u))) v := fun v _ ↦ by
        have hd : HasDerivAt (fun x ↦ -(m / c_asy) * (x - u)) (-(m / c_asy)) v := by
          simpa only [mul_sub] using
            (hasDerivAt_const_mul (-(m / c_asy))).sub_const (-(m / c_asy) * u)
        refine (hd.exp.const_mul (-(c_asy / m))).congr_deriv ?_
        field_simp [hm.ne', hc.ne']
      rw [← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hP
          (Continuous.intervalIntegrable (by fun_prop) u (u / 2))]
      dsimp only [P]
      rw [show -(m / c_asy) * (u - u) = 0 by ring,
        show -(m / c_asy) * (u / 2 - u) = m / (2 * c_asy) * u by ring, Real.exp_zero]
      ring
    rw [MeasureTheory.integral_const_mul, hint_eval] at hmono1
    have h1 : 1 - Real.exp (m / (2 * c_asy) * u) ≤ 1 := by
      linarith [Real.exp_pos (m / (2 * c_asy) * u)]
    exact (hmono1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le)).trans_eq (by ring)
  have hpiece2 : (∫ v in Set.Ioi (u / 2),
      Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
      (∫ v : ℝ, Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)) *
        Real.exp (m / (2 * c_asy) * u) := by
    have hG_int : Integrable (fun v : ℝ ↦ Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ_asy ^ 2))
    have hmono2 : (∫ v in Set.Ioi (u / 2),
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
          R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
        ∫ v in Set.Ioi (u / 2),
          Real.exp (m / (2 * c_asy) * u) * Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2) := by
      refine setIntegral_mono_on (hint_full.mono_set (Set.Ioi_subset_Ioi hle))
        (hG_int.const_mul _).integrableOn measurableSet_Ioi fun v (hv : u / 2 < v) ↦ ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hR_nonneg : 0 ≤ R₀ * I_asy / c_asy * ∫ z in u..v, K (-z) :=
        mul_nonneg (div_nonneg (mul_nonneg hR₀ hI) hc.le)
          (intervalIntegral.integral_nonneg (hle.trans hv.le) fun z _ ↦ hK_nonneg (-z))
      have hm_le : -(m / c_asy * (v - u)) ≤ m / (2 * c_asy) * u := by
        have h2 : m / c_asy * (-u / 2) ≤ m / c_asy * (v - u) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm.le hc.le)
        linarith [show m / c_asy * (-u / 2) = -(m / (2 * c_asy) * u) by ring]
      linarith [show -(1 / (2 * σ_asy ^ 2)) * v ^ 2 = -v ^ 2 / (2 * σ_asy ^ 2) by ring]
    have hfull2 := setIntegral_le_integral (s := Set.Ioi (u / 2)) hG_int
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [MeasureTheory.integral_const_mul] at hmono2
    exact (hmono2.trans (mul_le_mul_of_nonneg_left hfull2 (Real.exp_pos _).le)).trans_eq
      (mul_comm _ _)
  exact add_le_add hpiece1 hpiece2

/-- Backward decay `r_asy(u) → 0` as `u → -∞`. -/
theorem tendsto_recoveredAsy_atBot {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    Tendsto (recoveredAsy K R₀ m w c_asy I_asy σ_asy) atBot (𝓝 0) := by
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  let Gtot : ℝ := ∫ v : ℝ, Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)
  let B : ℝ → ℝ := fun u ↦
    |C| * ((c_asy / m) * Real.exp (-u ^ 2 / (8 * σ_asy ^ 2)) +
      Gtot * Real.exp (m / (2 * c_asy) * u))
  have htend1 : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / (8 * σ_asy ^ 2))) atBot (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have habs : Tendsto (fun x : ℝ ↦ |x|) atBot atTop := tendsto_abs_atBot_atTop
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
      simpa only [Function.comp_def, sq_abs] using hpow.comp habs
    have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 / (8 * σ_asy ^ 2)) atBot atTop :=
      hsq.atTop_div_const (by positivity : 0 < 8 * σ_asy ^ 2)
    have hsq2 : Tendsto (fun u : ℝ ↦ -u ^ 2 / (8 * σ_asy ^ 2)) atBot atBot := by
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp hsq2
  have htend2 : Tendsto (fun u : ℝ ↦ Real.exp (m / (2 * c_asy) * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity : 0 < m / (2 * c_asy)))
  have htendB : Tendsto B atBot (𝓝 0) := by
    have hsum := ((htend1.const_mul (c_asy / m)).add (htend2.const_mul Gtot)).const_mul |C|
    simpa only [B, mul_zero, add_zero] using hsum
  refine squeeze_zero_norm' ?_ htendB
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
  rw [norm_recoveredAsy_eq]
  exact mul_le_mul_of_nonneg_left
    (integral_Ioi_recovered_le_of_neg hK_int hK_nonneg hc hσ hm hR₀ hI hu) (abs_nonneg C)

/-- Global `L¹(ℝ)` integrability of `recoveredAsy`. -/
theorem integrable_recoveredAsy {K : ℝ → ℝ}
    (hK_int : ∀ a b, IntervalIntegrable K volume a b) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy)
    (hm : 0 < m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    Integrable (recoveredAsy K R₀ m w c_asy I_asy σ_asy) := by
  let A := recoveredExponent K R₀ m c_asy I_asy
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - A v)
  have hA_cont : Continuous A := continuous_recoveredExponent hK_int R₀ m c_asy I_asy
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (((continuous_pow 2).neg.div_const (2 * σ_asy ^ 2)).sub hA_cont)
  have hg_int0 : IntegrableOn g (Set.Ioi 0) := by
    have h0 := integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm.le hR₀ hI 0
    have hrew : (fun v ↦ Real.exp (A 0) * g v) =
        fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - 0) -
          R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..v, K (-z)) := by
      ext v; exact (recoveredIntegrand_eq_exp_mul hK_int R₀ m c_asy I_asy σ_asy 0 v).symm
    have hmul : IntegrableOn (fun v ↦ Real.exp (A 0) * g v) (Set.Ioi 0) := by rwa [hrew]
    change Integrable g (volume.restrict (Set.Ioi 0))
    simpa only [inv_mul_cancel_left₀ (Real.exp_pos (A 0)).ne'] using
      hmul.const_mul (Real.exp (A 0))⁻¹
  have hJ_cont : Continuous (fun u ↦ ∫ v in Set.Ioi u, g v) := by
    refine continuous_iff_continuousAt.2 fun u ↦ ?_
    have hg_int_base : IntegrableOn g (Set.Ioi (u - 1)) := by
      by_cases hu1 : u - 1 ≤ 0
      · rw [← Set.Ioc_union_Ioi_eq_Ioi hu1]
        exact (hg_cont.integrableOn_Ioc).union hg_int0
      · exact hg_int0.mono_set (Set.Ioi_subset_Ioi (le_of_not_ge hu1))
    have hcont_rhs : ContinuousAt
        (fun x ↦ (∫ v in Set.Ioi (u - 1), g v) - ∫ v in (u - 1)..x, g v) u :=
      continuousAt_const.sub (hg_cont.integral_hasStrictDerivAt (u - 1) u).hasDerivAt.continuousAt
    exact hcont_rhs.congr (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : u - 1 < u))
      fun x hx ↦ (setIntegral_Ioi_sub_interval hx.le hg_int_base).symm)
  have hr_cont : Continuous (recoveredAsy K R₀ m w c_asy I_asy σ_asy) := by
    have hfn : recoveredAsy K R₀ m w c_asy I_asy σ_asy = fun u ↦
        (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy *
          Real.exp (A u) * ∫ v in Set.Ioi u, g v := by
      ext u
      simpa only [A, g, recoveredExponent, sub_add_eq_sub_sub] using
        recoveredAsy_eq_exp_mul_integral hK_int R₀ m w c_asy I_asy σ_asy u
    rw [hfn]
    exact (continuous_const.mul (Real.continuous_exp.comp hA_cont)).mul hJ_cont
  let C : ℝ := (1 - m - w) / (c_asy * σ_asy * Real.sqrt (2 * Real.pi)) * I_asy
  let Gtot : ℝ := ∫ v : ℝ, Real.exp (-(1 / (2 * σ_asy ^ 2)) * v ^ 2)
  have hIoi0 : IntegrableOn (recoveredAsy K R₀ m w c_asy I_asy σ_asy) (Set.Ioi 0) := by
    have hG4 := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ_asy ^ 2))
    let D : ℝ := |C| * ∫ v : ℝ, Real.exp (-(1 / (4 * σ_asy ^ 2)) * v ^ 2)
    refine (hG4.integrableOn.const_mul D).mono' hr_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_recoveredAsy_eq]
    have hmono : (∫ v in Set.Ioi u,
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
          R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) ≤
        ∫ v in Set.Ioi u,
          Real.exp (-(1 / (4 * σ_asy ^ 2)) * u ^ 2) *
            Real.exp (-(1 / (4 * σ_asy ^ 2)) * v ^ 2) := by
      refine setIntegral_mono_on
        (integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm.le hR₀ hI u)
        (hG4.const_mul _).integrableOn measurableSet_Ioi fun v (hv : u < v) ↦ ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm_nonneg : 0 ≤ m / c_asy * (v - u) :=
        mul_nonneg (div_nonneg hm.le hc.le) (sub_nonneg.mpr hv.le)
      have hR_nonneg : 0 ≤ R₀ * I_asy / c_asy * ∫ z in u..v, K (-z) :=
        mul_nonneg (div_nonneg (mul_nonneg hR₀ hI) hc.le)
          (intervalIntegral.integral_nonneg hv.le fun z _ ↦ hK_nonneg (-z))
      have hdiv : -v ^ 2 / (2 * σ_asy ^ 2) ≤
          -(1 / (4 * σ_asy ^ 2)) * u ^ 2 + -(1 / (4 * σ_asy ^ 2)) * v ^ 2 := by
        have huv2 : u ^ 2 ≤ v ^ 2 := by nlinarith [hu, hv]
        have hpos : 0 < 4 * σ_asy ^ 2 := by positivity
        rw [show -(1 / (4 * σ_asy ^ 2)) * u ^ 2 + -(1 / (4 * σ_asy ^ 2)) * v ^ 2 =
            -((u ^ 2 + v ^ 2) / (4 * σ_asy ^ 2)) by ring,
          show -v ^ 2 / (2 * σ_asy ^ 2) = -((2 * v ^ 2) / (4 * σ_asy ^ 2)) by ring,
          neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      linarith
    rw [MeasureTheory.integral_const_mul] at hmono
    have hsub := setIntegral_le_integral (s := Set.Ioi u) hG4
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hle_int := hmono.trans (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left hle_int (abs_nonneg C)).trans_eq (by dsimp only [D]; ring)
  have hIic0 : IntegrableOn (recoveredAsy K R₀ m w c_asy I_asy σ_asy) (Set.Iic 0) := by
    have hdom1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / (8 * σ_asy ^ 2))) (Set.Iic 0) := by
      have h := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * σ_asy ^ 2))
      simpa only [show ∀ u : ℝ, -(1 / (8 * σ_asy ^ 2)) * u ^ 2 = -u ^ 2 / (8 * σ_asy ^ 2) by
        intro u; ring] using h.integrableOn
    have hdom2 : IntegrableOn (fun u : ℝ ↦ Real.exp (m / (2 * c_asy) * u)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic (by positivity : 0 < m / (2 * c_asy)) 0
    have hdom := (hdom1.const_mul (|C| * (c_asy / m))).add (hdom2.const_mul (|C| * Gtot))
    refine hdom.mono' hr_cont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [show ∀ᵐ u, u ≠ (0 : ℝ) by rw [ae_iff]; simp] with u hu0 hu
    rw [norm_recoveredAsy_eq]
    refine (mul_le_mul_of_nonneg_left
      (integral_Ioi_recovered_le_of_neg hK_int hK_nonneg hc hσ hm hR₀ hI
        (lt_of_le_of_ne hu hu0))
      (abs_nonneg C)).trans_eq ?_
    simp only [Pi.add_apply]
    dsimp only [Gtot]
    ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic0.union hIoi0

/-- Nonnegativity of `recoveredAsy` for `m + w ≤ 1` and `0 ≤ I_asy`. -/
theorem recoveredAsy_nonneg {K : ℝ → ℝ} {R₀ m w c_asy I_asy σ_asy : ℝ}
    (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hmw : m + w ≤ 1) (hI : 0 ≤ I_asy) (u : ℝ) :
    0 ≤ recoveredAsy K R₀ m w c_asy I_asy σ_asy u := by
  rw [recoveredAsy_apply]
  refine mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) hI) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun v _ ↦ (Real.exp_pos _).le

/-- Strict positivity of `recoveredAsy` when `m + w < 1`, `0 < I_asy`, and `K` is integrable on
compact intervals with `K ≥ 0`. -/
theorem recoveredAsy_pos {K : ℝ → ℝ} (hK_int : ∀ a b, IntervalIntegrable K volume a b)
    (hK_nonneg : ∀ z, 0 ≤ K z) {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy)
    (hσ : 0 < σ_asy) (hmw : m + w < 1) (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 < I_asy) (u : ℝ) :
    0 < recoveredAsy K R₀ m w c_asy I_asy σ_asy u := by
  rw [recoveredAsy_apply]
  refine mul_pos (mul_pos (div_pos (by linarith) (by positivity)) hI) ?_
  have hint := integrableOn_recoveredAsyIntegrand hK_int hK_nonneg hc hσ hm hR₀ hI.le u
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
      R₀ * I_asy / c_asy * ∫ z in u..v, K (-z))) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  simp

/-- Uniqueness for the asymptotic recovered ODE Eqs. (19a)–(19b): any solution `r` decaying to `0`
at `+∞` coincides identically with `recoveredAsy`. -/
theorem eq_recoveredAsy_of_hasDerivAt_tendsto {K r : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nonneg : ∀ z, 0 ≤ K z) {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy)
    (hσ : 0 < σ_asy) (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy)
    (hr_ode : ∀ u, HasDerivAt r
      ((R₀ * I_asy * K (-u) + m) / c_asy * r u -
        (1 - m - w) / c_asy * infectedAsy I_asy σ_asy u) u)
    (hr_top : Tendsto r atTop (𝓝 0)) (u : ℝ) :
    r u = recoveredAsy K R₀ m w c_asy I_asy σ_asy u := by
  let r_asy := recoveredAsy K R₀ m w c_asy I_asy σ_asy
  let z : ℝ → ℝ := fun s ↦ r s - r_asy s
  let g_ode : ℝ → ℝ := fun s ↦ (R₀ * I_asy * K (-s) + m) / c_asy
  have hr_asy_ode := fun s ↦ hasDerivAt_recoveredAsy hK_cont hK_nonneg hc hσ hm hR₀ hI (w := w) s
  have hz_ode : ∀ s, HasDerivAt z (g_ode s * z s + (0 : ℝ → ℝ) s) s := fun s ↦ by
    refine ((hr_ode s).sub (hr_asy_ode s)).congr_deriv ?_
    dsimp only [z, g_ode, Pi.zero_apply]
    ring
  have hz_cont : Continuous z := continuous_iff_continuousAt.2 fun s ↦ (hz_ode s).continuousAt
  have hg_cont : Continuous g_ode := by
    have : Continuous (fun s ↦ K (-s)) := hK_cont.comp continuous_neg
    fun_prop
  have hr_asy_top : Tendsto r_asy atTop (𝓝 0) :=
    tendsto_recoveredAsy_atTop (fun a b ↦ hK_cont.intervalIntegrable a b) hK_nonneg hc hσ hm hR₀ hI
  have hz_top : Tendsto z atTop (𝓝 0) := by
    simpa only [sub_zero] using hr_top.sub hr_asy_top
  have hle_M : ∀ M, u ≤ M → |z u| ≤ |z M| := fun M hM ↦ by
    have heq := ODE.eq_backwardIntegratingFactor_of_hasDerivAt_Icc (h := (0 : ℝ → ℝ)) hM
      hg_cont.continuousOn continuousOn_const hz_cont.continuousOn rfl (fun s _ ↦ hz_ode s) u
      (left_mem_Icc.mpr hM)
    rw [ODE.backwardIntegratingFactor_hom] at heq
    have hg_int_nonneg : 0 ≤ ∫ ξ in u..M, g_ode ξ :=
      intervalIntegral.integral_nonneg hM fun ξ _ ↦
        div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hR₀ hI) (hK_nonneg (-ξ))) hm) hc.le
    have hexp_le : Real.exp (-∫ ξ in u..M, g_ode ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
  have hz_abs_top : Tendsto (fun M ↦ |z M|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hz_top.abs
  have hzu_zero : |z u| ≤ 0 :=
    ge_of_tendsto hz_abs_top (eventually_atTop.mpr ⟨u, hle_M⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzu_zero (abs_nonneg _)))

/-- Existence and uniqueness for the asymptotic recovered ODE Eqs. (19a)–(19b). -/
theorem existsUnique_recoveredAsy_ode {K : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nonneg : ∀ z, 0 ≤ K z) {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy)
    (hσ : 0 < σ_asy) (hm : 0 ≤ m) (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) :
    ∃! r : ℝ → ℝ,
      (∀ u, HasDerivAt r
        ((R₀ * I_asy * K (-u) + m) / c_asy * r u -
          (1 - m - w) / c_asy * infectedAsy I_asy σ_asy u) u) ∧
      Tendsto r atTop (𝓝 0) := by
  refine ⟨recoveredAsy K R₀ m w c_asy I_asy σ_asy,
    ⟨hasDerivAt_recoveredAsy hK_cont hK_nonneg hc hσ hm hR₀ hI,
      tendsto_recoveredAsy_atTop (fun a b ↦ hK_cont.intervalIntegrable a b) hK_nonneg hc hσ hm
        hR₀ hI⟩,
    ?_⟩
  rintro r ⟨hr_ode, hr_top⟩
  ext u
  exact eq_recoveredAsy_of_hasDerivAt_tendsto hK_cont hK_nonneg hc hσ hm hR₀ hI hr_ode hr_top u

/-! ### 4. Closure Nonlinear System Equivalence -/

/-- Asymptotic moving-frame growth rate `g₁_asy(u)` built from `endemicS` and `recoveredAsy`. -/
noncomputable def pulseG1Asy (K : ℝ → ℝ) (ε R₀ m w I_asy σ_asy u : ℝ) : ℝ :=
  pulseG1 R₀ (endemicS R₀ m w I_asy) K
    (recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy) u

/-- Unfolding formula for `pulseG1Asy`. -/
theorem pulseG1Asy_def :
    pulseG1Asy = fun K ε R₀ m w I_asy σ_asy u ↦
      pulseG1 R₀ (endemicS R₀ m w I_asy) K
        (recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy) u := by
  rfl

/-- Pointwise evaluation formula for `pulseG1Asy`. -/
@[simp]
theorem pulseG1Asy_apply (K : ℝ → ℝ) (ε R₀ m w I_asy σ_asy u : ℝ) :
    pulseG1Asy K ε R₀ m w I_asy σ_asy u =
      pulseG1 R₀ (endemicS R₀ m w I_asy) K
        (recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy) u := by
  rfl

/-- Derivative of `pulseG1Asy` at `u : ℝ`. -/
theorem hasDerivAt_pulseG1Asy {K K' : ℝ → ℝ} {ε R₀ m w I_asy σ_asy M C : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, ‖K z‖ ≤ M) (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z)
    (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hm : 0 < m) (hσ : 0 < σ_asy) (hc : 0 < asySpeed ε R₀ I_asy)
    (hR₀ : 0 ≤ R₀) (hI : 0 ≤ I_asy) (u : ℝ) :
    HasDerivAt (pulseG1Asy K ε R₀ m w I_asy σ_asy)
      (R₀ * ∫ v in Set.Iic u,
        K' (u - v) * recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy v) u := by
  have hr_int := integrable_recoveredAsy
    (fun a b ↦ hK_cont.intervalIntegrable a b) hK_nonneg hc hσ hm hR₀ hI (w := w)
  rw [show pulseG1Asy K ε R₀ m w I_asy σ_asy =
      pulseG1 R₀ (endemicS R₀ m w I_asy) K
        (recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy) from
    funext (pulseG1Asy_apply K ε R₀ m w I_asy σ_asy)]
  exact hasDerivAt_pulseG1 hK_nonpos hK_cont hK_bdd hK_deriv hK'_bdd hr_int u

private lemma setIntegral_Iic_zero_eq_Ioi (f r : ℝ → ℝ) :
    (∫ v in Set.Iic (0 : ℝ), f (0 - v) * r v) = ∫ u in Set.Ioi (0 : ℝ), f u * r (-u) := by
  have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun v ↦ f (-v) * r v)
  rw [neg_zero] at hcomp
  have hfun : (fun v ↦ f (0 - v) * r v) = fun v ↦ f (-v) * r v := by
    ext v; simp only [zero_sub]
  rw [hfun, ← hcomp]
  simp only [neg_neg]

/-- Equivalence between the WKB closure conditions `g₁_asy(0) = 0 ∧ g₁_asy'(0) σ_asy² = c_asy`
and the nonlinear algebraic system `SolvesAsyClosureSystem` (Eqs. (20a)–(20b)). -/
theorem pulseG1Asy_closure_iff {K K' : ℝ → ℝ} {ε R₀ m w I_asy σ_asy M C : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, ‖K z‖ ≤ M) (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z)
    (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hm : 0 < m) (hσ : 0 < σ_asy) (hc : 0 < asySpeed ε R₀ I_asy)
    (hR₀ : 0 < R₀) (hI : 0 ≤ I_asy) :
    pulseG1Asy K ε R₀ m w I_asy σ_asy 0 = 0 ∧
        deriv (pulseG1Asy K ε R₀ m w I_asy σ_asy) 0 * σ_asy ^ 2 = asySpeed ε R₀ I_asy ↔
      SolvesAsyClosureSystem K K' ε R₀ m w I_asy σ_asy := by
  set c_asy := asySpeed ε R₀ I_asy
  let r_asy := recoveredAsy K R₀ m w c_asy I_asy σ_asy
  have hg0 : pulseG1Asy K ε R₀ m w I_asy σ_asy 0 =
      R₀ * ((∫ u in Set.Ioi (0 : ℝ), K u * r_asy (-u)) + endemicS R₀ m w I_asy) - 1 := by
    rw [pulseG1Asy_apply, pulseG1_apply, setIntegral_Iic_zero_eq_Ioi]
  have hd0 : deriv (pulseG1Asy K ε R₀ m w I_asy σ_asy) 0 =
      R₀ * ∫ u in Set.Ioi (0 : ℝ), K' u * r_asy (-u) := by
    rw [(hasDerivAt_pulseG1Asy hK_nonpos hK_cont hK_nonneg hK_bdd hK_deriv hK'_bdd
      hm hσ hc hR₀.le hI 0).deriv, setIntegral_Iic_zero_eq_Ioi]
  rw [solvesAsyClosureSystem_iff, hg0, hd0]
  dsimp only [r_asy]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, by linarith⟩
  · have hdiv := congrArg (· / R₀) (sub_eq_zero.mp h1)
    rw [mul_div_cancel_left₀ _ hR₀.ne'] at hdiv
    exact sub_eq_zero.mpr hdiv
  · rw [sub_eq_zero.mp h1, mul_one_div_cancel hR₀.ne', sub_self]

/-- Specialization of `pulseG1Asy_closure_iff` for a continuous normalized kernel
`IsNormalizedKernel K`. -/
theorem pulseG1Asy_closure_iff_of_isNormalizedKernel {K K' : ℝ → ℝ} {ε R₀ m w I_asy σ_asy C : ℝ}
    (hK : IsNormalizedKernel K) (hK_cont : Continuous K)
    (hK_deriv : ∀ z > 0, HasDerivAt K (K' z) z) (hK'_bdd : ∀ z > 0, ‖K' z‖ ≤ C)
    (hm : 0 < m) (hσ : 0 < σ_asy) (hc : 0 < asySpeed ε R₀ I_asy)
    (hR₀ : 0 < R₀) (hI : 0 ≤ I_asy) :
    pulseG1Asy K ε R₀ m w I_asy σ_asy 0 = 0 ∧
        deriv (pulseG1Asy K ε R₀ m w I_asy σ_asy) 0 * σ_asy ^ 2 = asySpeed ε R₀ I_asy ↔
      SolvesAsyClosureSystem K K' ε R₀ m w I_asy σ_asy := by
  rw [isNormalizedKernel_iff] at hK
  exact pulseG1Asy_closure_iff (M := 1) (fun z hz ↦ hK.eq_zero_of_nonpos hz) hK_cont
    (fun z ↦ hK.nonneg z) (fun z ↦ by rw [Real.norm_of_nonneg (hK.nonneg z)]; exact hK.le_one z)
    hK_deriv hK'_bdd hm hσ hc hR₀ hI

/-! ### 5. Remark 1: Asymptotic Mass Conservation -/

/-- Integrating Eq. (19a) over `ℝ` under the first closure equation Eq. (20a) gives the exact
total asymptotic recovered mass `R_asy = (I_asy / m) * (S_asy R₀ - m - w)`. -/
theorem integral_recoveredAsy_eq {K : ℝ → ℝ} {R₀ m w c_asy I_asy σ_asy M : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, K z ≤ M) (hm : 0 < m) (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hR₀ : 0 < R₀)
    (hI : 0 ≤ I_asy)
    (h_eq1 : (∫ u in Set.Ioi (0 : ℝ), K u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) +
        endemicS R₀ m w I_asy - 1 / R₀ = 0) :
    ∫ u, recoveredAsy K R₀ m w c_asy I_asy σ_asy u =
      (I_asy / m) * (endemicS R₀ m w I_asy * R₀ - m - w) := by
  let r_asy := recoveredAsy K R₀ m w c_asy I_asy σ_asy
  let i_asy := infectedAsy I_asy σ_asy
  have hK_int : ∀ a b, IntervalIntegrable K volume a b := fun a b ↦ hK_cont.intervalIntegrable a b
  have hr_int : Integrable r_asy :=
    integrable_recoveredAsy hK_int hK_nonneg hc hσ hm hR₀.le hI
  have hi_int : Integrable i_asy := integrable_infectedAsy I_asy σ_asy
  have hKr_int : Integrable (fun u ↦ K (-u) * r_asy u) := by
    refine (hr_int.norm.const_mul M).mono'
      (((hK_cont.comp continuous_neg).aestronglyMeasurable).mul hr_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK_nonneg (-u))]
    exact mul_le_mul_of_nonneg_right (hK_bdd (-u)) (norm_nonneg _)
  let r' : ℝ → ℝ := fun u ↦
    (R₀ * I_asy * K (-u) + m) / c_asy * r_asy u - (1 - m - w) / c_asy * i_asy u
  have hr'_eq : r' = fun u ↦
      (R₀ * I_asy / c_asy) * (K (-u) * r_asy u) + (m / c_asy) * r_asy u -
        ((1 - m - w) / c_asy) * i_asy u := by
    ext u; dsimp only [r']; ring
  have hr'_int : Integrable r' := by
    rw [hr'_eq]
    exact ((hKr_int.const_mul _).add (hr_int.const_mul _)).sub (hi_int.const_mul _)
  have hode := fun u ↦ hasDerivAt_recoveredAsy hK_cont hK_nonneg hc hσ hm.le hR₀.le hI (w := w) u
  have hbot := tendsto_recoveredAsy_atBot hK_int hK_nonneg hc hσ hm hR₀.le hI (w := w)
  have htop := tendsto_recoveredAsy_atTop hK_int hK_nonneg hc hσ hm.le hR₀.le hI (w := w)
  have hzero : ∫ u, r' u = 0 := by
    simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hode hr'_int hbot htop
  have hsub := integral_sub ((hKr_int.const_mul (R₀ * I_asy / c_asy)).add
    (hr_int.const_mul (m / c_asy))) (hi_int.const_mul ((1 - m - w) / c_asy))
  have hadd := integral_add (hKr_int.const_mul (R₀ * I_asy / c_asy)) (hr_int.const_mul (m / c_asy))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hr'_eq] at hzero
  rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_infectedAsy hσ] at hzero
  have hKr_eq : ∫ u, K (-u) * r_asy u = ∫ u in Set.Ioi (0 : ℝ), K u * r_asy (-u) := by
    have hsplit : (fun u ↦ K (-u) * r_asy u) =
        (Set.Iic (0 : ℝ)).indicator (fun u ↦ K (-u) * r_asy u) := by
      ext u
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs with hu
      · rfl
      · rw [hK_nonpos (-u) (by linarith [not_le.mp hu]), zero_mul]
    conv_lhs => rw [hsplit, integral_indicator measurableSet_Iic]
    simpa only [zero_sub] using setIntegral_Iic_zero_eq_Ioi K r_asy
  have hIoi_eq : ∫ u in Set.Ioi (0 : ℝ), K u * r_asy (-u) = 1 / R₀ - endemicS R₀ m w I_asy := by
    linarith
  rw [hKr_eq, hIoi_eq] at hzero
  have hm_eq : m * ∫ u, r_asy u = I_asy * (endemicS R₀ m w I_asy * R₀ - m - w) := by
    have hmul := congrArg (· * c_asy) hzero
    simp only [zero_mul, sub_mul, add_mul] at hmul
    rw [mul_right_comm (R₀ * I_asy / c_asy), div_mul_cancel₀ _ hc.ne',
      mul_right_comm (m / c_asy), div_mul_cancel₀ _ hc.ne',
      mul_right_comm ((1 - m - w) / c_asy), div_mul_cancel₀ _ hc.ne'] at hmul
    have hR : R₀ * I_asy * (1 / R₀ - endemicS R₀ m w I_asy) =
        I_asy - I_asy * (endemicS R₀ m w I_asy * R₀) := by
      field_simp [hR₀.ne']
    linarith
  calc ∫ u, r_asy u
      = (m * ∫ u, r_asy u) / m := by field_simp [hm.ne']
    _ = (I_asy / m) * (endemicS R₀ m w I_asy * R₀ - m - w) := by rw [hm_eq]; ring

/-- Remark 1 (`arxiv-submission-01.tex:379`): under the first closure equation Eq. (20a), the
asymptotic profiles satisfy total mass conservation `S_asy + I_asy + ∫ r_asy = 1`. -/
theorem asy_mass_conservation {K : ℝ → ℝ} {R₀ m w c_asy I_asy σ_asy M : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, K z ≤ M) (hm : 0 < m) (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hR₀ : 0 < R₀)
    (hI : 0 ≤ I_asy)
    (h_eq1 : (∫ u in Set.Ioi (0 : ℝ), K u * recoveredAsy K R₀ m w c_asy I_asy σ_asy (-u)) +
        endemicS R₀ m w I_asy - 1 / R₀ = 0) :
    endemicS R₀ m w I_asy + I_asy + ∫ u, recoveredAsy K R₀ m w c_asy I_asy σ_asy u = 1 := by
  rw [integral_recoveredAsy_eq hK_nonpos hK_cont hK_nonneg hK_bdd hm hc hσ hR₀ hI h_eq1,
    endemicS_apply]
  have hmR : m + R₀ * I_asy ≠ 0 := (by positivity : 0 < m + R₀ * I_asy).ne'
  field_simp [hm.ne', hmR]
  ring

/-- Corollary of `integral_recoveredAsy_eq` under `SolvesAsyClosureSystem`. -/
theorem integral_recoveredAsy_eq_of_closure {K K' : ℝ → ℝ} {ε R₀ m w I_asy σ_asy M : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, K z ≤ M) (hm : 0 < m) (hc : 0 < asySpeed ε R₀ I_asy) (hσ : 0 < σ_asy)
    (hR₀ : 0 < R₀) (hI : 0 ≤ I_asy)
    (hclosure : SolvesAsyClosureSystem K K' ε R₀ m w I_asy σ_asy) :
    ∫ u, recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy u =
      (I_asy / m) * (endemicS R₀ m w I_asy * R₀ - m - w) :=
  integral_recoveredAsy_eq hK_nonpos hK_cont hK_nonneg hK_bdd hm hc hσ hR₀ hI
    ((solvesAsyClosureSystem_iff K K' ε R₀ m w I_asy σ_asy).mp hclosure).1

/-- Corollary of `asy_mass_conservation` under `SolvesAsyClosureSystem`. -/
theorem asy_mass_conservation_of_closure {K K' : ℝ → ℝ} {ε R₀ m w I_asy σ_asy M : ℝ}
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_cont : Continuous K) (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_bdd : ∀ z, K z ≤ M) (hm : 0 < m) (hc : 0 < asySpeed ε R₀ I_asy) (hσ : 0 < σ_asy)
    (hR₀ : 0 < R₀) (hI : 0 ≤ I_asy)
    (hclosure : SolvesAsyClosureSystem K K' ε R₀ m w I_asy σ_asy) :
    endemicS R₀ m w I_asy + I_asy +
        ∫ u, recoveredAsy K R₀ m w (asySpeed ε R₀ I_asy) I_asy σ_asy u = 1 :=
  asy_mass_conservation hK_nonpos hK_cont hK_nonneg hK_bdd hm hc hσ hR₀ hI
    ((solvesAsyClosureSystem_iff K K' ε R₀ m w I_asy σ_asy).mp hclosure).1

/-! ### 6. Remark 2: Explicit `erfc` Formula for `u ≥ 0` and Rescaled IVP for `ρ` -/

/-- Remark 2 (Eq. (21), `arxiv-submission-01.tex:386`): explicit complementary error function
formula for `r_asy(u)` on `u ≥ 0` when `K(z) = 0` for `z ≤ 0`. -/
theorem recoveredAsy_eq_erfc_of_nonneg {K : ℝ → ℝ} (hK_nonpos : ∀ z ≤ 0, K z = 0)
    {R₀ m w c_asy I_asy σ_asy u : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hu : 0 ≤ u) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy u =
      (1 - m - w) / (2 * c_asy) * I_asy *
        Real.exp (m / c_asy * u + m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) *
        TauCeti.Real.erfc (u / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2)) := by
  rw [recoveredAsy_apply]
  have hK_zero : ∀ v, u < v → ∫ z in u..v, K (-z) = 0 := fun v hv ↦ by
    have hz : Set.EqOn (fun z ↦ K (-z)) (fun _ ↦ 0) (Set.uIcc u v) := fun z hz ↦ by
      rw [Set.uIcc_of_le hv.le] at hz
      exact hK_nonpos (-z) (by linarith [hu, hz.1])
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hcongr : Set.EqOn
      (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) -
        R₀ * I_asy / c_asy * ∫ z in u..v, K (-z)))
      (fun v ↦ Real.exp (m / c_asy * u + m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) *
        Real.exp (-(v / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2)) ^ 2))
      (Set.Ioi u) := fun v (hv : u < v) ↦ by
    dsimp only
    rw [hK_zero v hv, mul_zero, sub_zero, ← Real.exp_add]
    congr 1
    field_simp [hc.ne', hσ.ne']
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  let a : ℝ := 1 / (σ_asy * Real.sqrt 2)
  let b : ℝ := σ_asy * m / (c_asy * Real.sqrt 2)
  have ha : 0 < a := by positivity
  let F : ℝ → ℝ := fun v ↦ -(σ_asy * Real.sqrt (Real.pi / 2)) * TauCeti.Real.erfc (a * v + b)
  have hF_deriv : ∀ v ∈ Set.Ici u, HasDerivAt F
      (Real.exp (-(v / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2)) ^ 2))
      v := fun v _ ↦ by
    have hlin : HasDerivAt (fun x ↦ a * x + b) a v := (hasDerivAt_const_mul a).add_const b
    have hd := ((TauCeti.Real.hasDerivAt_erfc (a * v + b)).comp v hlin).const_mul
      (-(σ_asy * Real.sqrt (Real.pi / 2)))
    refine hd.congr_deriv ?_
    rw [Real.sqrt_div Real.pi_pos.le 2,
      show a * v + b = v / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2) by
        dsimp only [a, b]; ring]
    dsimp only [a]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [Real.sq_sqrt zero_le_two]
  have hF_int : IntegrableOn
      (fun v ↦ Real.exp (-(v / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2)) ^ 2))
      (Set.Ioi u) := by
    let φ : ℝ → ℝ := fun v ↦
      Real.exp (-(m / c_asy * u + m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2))) *
        Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u))
    have heq_int : Set.EqOn
        (fun v ↦ Real.exp (-(v / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2)) ^ 2))
        φ (Set.Ioi u) := fun v (hv : u < v) ↦ by
      have h1 := hcongr hv
      dsimp only at h1
      rw [hK_zero v hv, mul_zero, sub_zero] at h1
      dsimp only [φ]
      rw [h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h_lin : IntegrableOn (fun v ↦ Real.exp (-v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u)))
        (Set.Ioi u) := by
      rcases le_or_gt 0 m with hm | hm
      · have hG := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ_asy ^ 2))
        refine hG.integrableOn.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : u < v)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have hm_nonneg : 0 ≤ m / c_asy * (v - u) :=
          mul_nonneg (div_nonneg hm hc.le) (sub_nonneg.mpr hv.le)
        linarith [show -(1 / (2 * σ_asy ^ 2)) * v ^ 2 = -v ^ 2 / (2 * σ_asy ^ 2) by ring]
      · have hG4 := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * σ_asy ^ 2))
        have hdom := hG4.const_mul (Real.exp (m ^ 2 * σ_asy ^ 2 / c_asy ^ 2 + m / c_asy * u))
        refine hdom.integrableOn.mono' (by fun_prop) (Filter.Eventually.of_forall fun v ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq_ge : 0 ≤ (v / (2 * σ_asy) + m * σ_asy / c_asy) ^ 2 := sq_nonneg _
        have hcalc : (v / (2 * σ_asy) + m * σ_asy / c_asy) ^ 2 =
            1 / (4 * σ_asy ^ 2) * v ^ 2 + m / c_asy * v + m ^ 2 * σ_asy ^ 2 / c_asy ^ 2 := by
          field_simp [hc.ne', hσ.ne']
          ring
        linarith [show -(1 / (4 * σ_asy ^ 2)) * v ^ 2 = -(v ^ 2 / (4 * σ_asy ^ 2)) by ring,
          show -v ^ 2 / (2 * σ_asy ^ 2) - m / c_asy * (v - u) =
            -(1 / (4 * σ_asy ^ 2)) * v ^ 2 - (1 / (4 * σ_asy ^ 2) * v ^ 2 + m / c_asy * v) +
              m / c_asy * u by ring]
    exact MeasureTheory.IntegrableOn.congr_fun (h_lin.const_mul _) heq_int.symm measurableSet_Ioi
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun v ↦ a * v + b) atTop atTop :=
      (tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds
    simpa only [F, Function.comp_def, mul_zero] using
      (TauCeti.Real.tendsto_erfc_atTop.comp hlin).const_mul (-(σ_asy * Real.sqrt (Real.pi / 2)))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_top]
  dsimp only [F]
  rw [show a * u + b = u / (σ_asy * Real.sqrt 2) + σ_asy * m / (c_asy * Real.sqrt 2) by
      dsimp only [a, b]; ring,
    Real.sqrt_div Real.pi_pos.le 2, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [hc.ne', hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- Value of `r_asy(0)` in terms of `erfcU` (Remark 2, `arxiv-submission-01.tex:388`, fixing
the source subscript typo `σ²` to `σ_asy²`). -/
theorem recoveredAsy_zero_eq_erfcU {K : ℝ → ℝ} (hK_nonpos : ∀ z ≤ 0, K z = 0)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy 0 =
      (1 - m - w) / (2 * Real.sqrt Real.pi * c_asy) * I_asy *
        erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) := by
  rw [recoveredAsy_eq_erfc_of_nonneg hK_nonpos hc hσ le_rfl, erfcU_apply]
  have hsqrt : Real.sqrt (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) =
      σ_asy * m / (c_asy * Real.sqrt 2) := by
    have h_eq : m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2) =
        (σ_asy * m / (c_asy * Real.sqrt 2)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [h_eq, Real.sqrt_sq (by positivity)]
  rw [hsqrt, mul_zero, zero_add, zero_div, zero_add]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hc.ne']

/-- Rescaled recovered profile `ρ(u) = r_asy(u) / r_asy(0)` (Remark 2,
`arxiv-submission-01.tex:383–399`). -/
noncomputable def recoveredRho (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) : ℝ :=
  recoveredAsy K R₀ m w c_asy I_asy σ_asy u / recoveredAsy K R₀ m w c_asy I_asy σ_asy 0

/-- Unfolding formula for `recoveredRho`. -/
theorem recoveredRho_def :
    recoveredRho = fun K R₀ m w c_asy I_asy σ_asy u ↦
      recoveredAsy K R₀ m w c_asy I_asy σ_asy u /
        recoveredAsy K R₀ m w c_asy I_asy σ_asy 0 := by
  rfl

/-- Pointwise evaluation formula for `recoveredRho`. -/
@[simp]
theorem recoveredRho_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    recoveredRho K R₀ m w c_asy I_asy σ_asy u =
      recoveredAsy K R₀ m w c_asy I_asy σ_asy u /
        recoveredAsy K R₀ m w c_asy I_asy σ_asy 0 := by
  rfl

private lemma recoveredAsy_zero_ne_zero {K : ℝ → ℝ} (hK_nonpos : ∀ z ≤ 0, K z = 0)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m)
    (hmw : 1 - m - w ≠ 0) (hI : I_asy ≠ 0) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy 0 ≠ 0 := by
  rw [recoveredAsy_zero_eq_erfcU hK_nonpos hc hσ hm, erfcU_apply]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hmw (by positivity)) hI)
    (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne')
      (TauCeti.Real.erfc_pos _).ne')

/-- Rescaling identity Eq. (22a) (`arxiv-submission-01.tex:391`):
`r_asy(u) = (1 - m - w) / (2 c_asy √π) * I_asy * U(m² σ_asy² / (2 c_asy²)) * ρ(u)`. -/
theorem recoveredAsy_eq_mul_recoveredRho {K : ℝ → ℝ} (hK_nonpos : ∀ z ≤ 0, K z = 0)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m)
    (hmw : 1 - m - w ≠ 0) (hI : I_asy ≠ 0) (u : ℝ) :
    recoveredAsy K R₀ m w c_asy I_asy σ_asy u =
      (1 - m - w) / (2 * c_asy * Real.sqrt Real.pi) * I_asy *
        erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) *
        recoveredRho K R₀ m w c_asy I_asy σ_asy u := by
  have hr0 := recoveredAsy_zero_ne_zero (R₀ := R₀) hK_nonpos hc hσ hm hmw hI
  rw [show (1 - m - w) / (2 * c_asy * Real.sqrt Real.pi) * I_asy *
      erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) =
      recoveredAsy K R₀ m w c_asy I_asy σ_asy 0 by
    rw [recoveredAsy_zero_eq_erfcU hK_nonpos hc hσ hm]; ring]
  rw [recoveredRho_apply, mul_div_cancel₀ _ hr0]

/-- Initial condition Eq. (22c) (`arxiv-submission-01.tex:396`): `ρ(0) = 1`. -/
theorem recoveredRho_zero {K : ℝ → ℝ} (hK_nonpos : ∀ z ≤ 0, K z = 0)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m)
    (hmw : 1 - m - w ≠ 0) (hI : I_asy ≠ 0) :
    recoveredRho K R₀ m w c_asy I_asy σ_asy 0 = 1 :=
  div_self (recoveredAsy_zero_ne_zero (R₀ := R₀) hK_nonpos hc hσ hm hmw hI)

/-- Rescaled ODE Eq. (22b) (`arxiv-submission-01.tex:395`) satisfied by `ρ(u)` for all `u : ℝ`
(and in particular for `u < 0`). -/
theorem hasDerivAt_recoveredRho {K : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m)
    (hR₀ : 0 ≤ R₀) (hI : 0 < I_asy) (hmw : 1 - m - w ≠ 0) (u : ℝ) :
    HasDerivAt (recoveredRho K R₀ m w c_asy I_asy σ_asy)
      ((R₀ * I_asy / c_asy * K (-u) + m / c_asy) *
          recoveredRho K R₀ m w c_asy I_asy σ_asy u -
        Real.sqrt 2 / σ_asy *
          (Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)) /
            erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)))) u := by
  set r₀ := recoveredAsy K R₀ m w c_asy I_asy σ_asy 0
  have hr0_eq : r₀ = (1 - m - w) / (2 * Real.sqrt Real.pi * c_asy) * I_asy *
      erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) :=
    recoveredAsy_zero_eq_erfcU hK_nonpos hc hσ hm
  have hU_ne : erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)) ≠ 0 := by
    rw [erfcU_apply]
    exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne')
      (TauCeti.Real.erfc_pos _).ne'
  have hode :=
    (hasDerivAt_recoveredAsy hK_cont hK_nonneg hc hσ hm hR₀ hI.le (w := w) u).div_const r₀
  have hrho_fn : (fun x ↦ recoveredAsy K R₀ m w c_asy I_asy σ_asy x / r₀) =
      recoveredRho K R₀ m w c_asy I_asy σ_asy := by rfl
  rw [hrho_fn] at hode
  refine hode.congr_deriv ?_
  rw [recoveredRho_apply, infectedAsy_eq hσ]
  rw [show ((R₀ * I_asy * K (-u) + m) / c_asy * recoveredAsy K R₀ m w c_asy I_asy σ_asy u -
      (1 - m - w) / c_asy *
        (I_asy / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)))) / r₀ =
      (R₀ * I_asy / c_asy * K (-u) + m / c_asy) *
        (recoveredAsy K R₀ m w c_asy I_asy σ_asy u / r₀) -
      (1 - m - w) / c_asy *
        (I_asy / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))) / r₀ by
    ring]
  congr 1
  rw [hr0_eq, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [hc.ne', hσ.ne', hI.ne', hmw, hU_ne, (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [Real.sq_sqrt zero_le_two]

/-- Backward IVP uniqueness on `(-∞, 0]` for the rescaled system Eqs. (22b)–(22c): any
function continuous on `(-∞, 0]` with `ρ(0) = 1` solving Eq. (22b) on `(-∞, 0)` equals
`recoveredRho` on `(-∞, 0]`. -/
theorem eq_recoveredRho_of_hasDerivAt_Iic {K ρ : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_nonpos : ∀ z ≤ 0, K z = 0) (hK_nonneg : ∀ z, 0 ≤ K z)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) (hm : 0 ≤ m)
    (hR₀ : 0 ≤ R₀) (hI : 0 < I_asy) (hmw : 1 - m - w ≠ 0)
    (hρ_cont : ContinuousOn ρ (Set.Iic 0)) (hρ_zero : ρ 0 = 1)
    (hρ_ode : ∀ u < 0, HasDerivAt ρ
      ((R₀ * I_asy / c_asy * K (-u) + m / c_asy) * ρ u -
        Real.sqrt 2 / σ_asy *
          (Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)) /
            erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2)))) u)
    {u : ℝ} (hu : u ≤ 0) :
    ρ u = recoveredRho K R₀ m w c_asy I_asy σ_asy u := by
  let g_ode : ℝ → ℝ := fun s ↦ R₀ * I_asy / c_asy * K (-s) + m / c_asy
  let h_ode : ℝ → ℝ := fun s ↦ -(Real.sqrt 2 / σ_asy *
    (Real.exp (-s ^ 2 / (2 * σ_asy ^ 2)) / erfcU (m ^ 2 * σ_asy ^ 2 / (2 * c_asy ^ 2))))
  have hg_cont : Continuous g_ode := by
    have : Continuous (fun s ↦ K (-s)) := hK_cont.comp continuous_neg
    fun_prop
  have hh_cont : Continuous h_ode := by fun_prop
  have hrho_cont : Continuous (recoveredRho K R₀ m w c_asy I_asy σ_asy) :=
    continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_recoveredRho hK_cont hK_nonpos hK_nonneg hc hσ hm hR₀ hI hmw s).continuousAt
  have h1 := ODE.eq_backwardIntegratingFactor_of_hasDerivAt_Icc hu hg_cont.continuousOn
    hh_cont.continuousOn (hρ_cont.mono Set.Icc_subset_Iic_self) hρ_zero
    (fun s hs ↦ by simpa only [g_ode, h_ode, ← sub_eq_add_neg] using hρ_ode s hs.2)
    u (left_mem_Icc.mpr hu)
  have h2 := ODE.eq_backwardIntegratingFactor_of_hasDerivAt_Icc hu hg_cont.continuousOn
    hh_cont.continuousOn hrho_cont.continuousOn
    (recoveredRho_zero hK_nonpos hc hσ hm hmw hI.ne')
    (fun s _ ↦ by
      simpa only [g_ode, h_ode, ← sub_eq_add_neg] using
        hasDerivAt_recoveredRho hK_cont hK_nonpos hK_nonneg hc hσ hm hR₀ hI hmw s)
    u (left_mem_Icc.mpr hu)
  exact h1.trans h2.symm

end

end Papers.arxiv_2609_30515
