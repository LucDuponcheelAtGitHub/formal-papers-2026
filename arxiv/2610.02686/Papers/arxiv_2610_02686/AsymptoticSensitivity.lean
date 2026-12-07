
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Newey, Jared P. Whitehead,
   "Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation
   with application to parameter estimation", arXiv:2610.02686,
   https://arxiv.org/abs/2610.02686. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02686.NudgingConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigorous Large-`μ` Asymptotic Approximation of Parameter Sensitivities

Proves the uniform initial-layer bound on the time derivative of the nudged trajectory, the
`O(1 / μ)` operator-norm bound on the full sensitivity `W(t)`, and the `O(1 / μ²)` asymptotic
error estimate `‖I_h W(t) + μ⁻¹ D_b F(v(t); b)‖ ≤ C_ζ / μ²` for `t > (2 / μ) ln μ` from
Section 4 of Newey and Whitehead (`arXiv:2610.02686`).

## Main declarations

- `norm_F_le_of_absorbingBall`: uniform bound on `‖F(v(b, t); b)‖` inside the absorbing ball.
- `norm_obs_error_le`, `norm_deriv_nudged_le`, `integral_exp_mul_norm_deriv_le`:
  Lemma 4.1 (`lem:dvdt_bounded`), bounding `‖I_h (v - u)‖`, `‖dv/dt‖`, and the exponentially
  weighted integral `∫₀ᵗ e^{-γ(t - s)} ‖dv/ds‖ ds` with `μ`-independent constants.
- `opNorm_sensitivity_le_of_intBound`, `opNorm_sensitivity_le`: Lemma 4.2 (`lemma:Wsmall`),
  proving `‖W(t)‖ ≤ C_w / μ` via Duhamel's representation, the backward state transition ODE,
  and integration by parts.
- `opNorm_obs_sensitivity_sub_asymp_le_of_bounds`, `opNorm_obs_sensitivity_sub_asymp_le`:
  Theorem 4.3 (`thm:asymptotic_sensitivity`), proving
  `‖I_h W(t) - asympObsSensitivity I_h D_bF μ (v(b, t)) b‖ ≤ C_ζ / μ²` for `μ ≥ μ₀`, `μ > 2`,
  and `t > (2 / μ) ln μ`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.02686`, Section 4):
- Lemma 4.1 (`lem:dvdt_bounded`): `norm_obs_error_le`, `norm_deriv_nudged_le`,
  `integral_exp_mul_norm_deriv_le`.
- Lemma 4.2 (`lemma:Wsmall`): `opNorm_sensitivity_le_of_intBound`, `opNorm_sensitivity_le`.
- Theorem 4.3 (`thm:asymptotic_sensitivity`): `opNorm_obs_sensitivity_sub_asymp_le_of_bounds`,
  `opNorm_obs_sensitivity_sub_asymp_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02686

open scoped RealInnerProductSpace Interval
open Set MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform bound on `‖F(v(b, t); b)‖` inside the absorbing ball `Metric.closedBall 0 R`. -/
theorem norm_F_le_of_absorbingBall {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {B : Set Θ} {μ₀ R L_F C_F L_Fb : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {b : Θ} {μ : ℝ}
    (hb : b ∈ B) (hμ : μ₀ ≤ μ)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖F (v b t) b‖ ≤ ‖F 0 b‖ + L_F * R := by
  have hv_mem : v b t ∈ Metric.closedBall (0 : E) R := hball.nudged_mem b hb μ hμ t ht
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R :=
    Metric.mem_closedBall_self hball.radius_pos.le
  have hlip : ‖F (v b t) b - F 0 b‖ ≤ L_F * ‖v b t - 0‖ :=
    htech.lipschitz_state (convex_closedBall (0 : E) R) hv_mem h0_mem hb
  have hv_norm : ‖v b t - 0‖ ≤ R := by simpa [dist_eq_norm] using hv_mem
  have htri : ‖F (v b t) b‖ ≤ ‖F 0 b‖ + ‖F (v b t) b - F 0 b‖ := by
    calc
      ‖F (v b t) b‖ = ‖F 0 b + (F (v b t) b - F 0 b)‖ := by abel_nf
      _ ≤ ‖F 0 b‖ + ‖F (v b t) b - F 0 b‖ := norm_add_le _ _
  have := htech.L_F_nonneg
  nlinarith

private lemma norm_le_of_inner_unit {x : E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ e : E, ‖e‖ = 1 → ⟪x, e⟫ ≤ B) : ‖x‖ ≤ B := by
  by_cases hx : x = 0
  · simpa [hx] using hB
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hnx_ne : ‖x‖ ≠ 0 := hnx_pos.ne'
    set e : E := ‖x‖⁻¹ • x
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le), inv_mul_cancel₀ hnx_ne]
    have hxe : ⟪x, e⟫ = ‖x‖ := by
      dsimp [e]
      rw [inner_smul_right, real_inner_self_eq_norm_mul_norm,
        ← mul_assoc, inv_mul_cancel₀ hnx_ne, one_mul]
    linarith [h e he_norm]

private lemma opNorm_le_of_inner_unit {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {T : Θ →L[ℝ] E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x₀ : Θ, ‖x₀‖ ≤ 1 → ∀ e : E, ‖e‖ = 1 → ⟪T x₀, e⟫ ≤ B) : ‖T‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound T hB fun x₀ ↦ ?_
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have hnx_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    have hnx_ne : ‖x₀‖ ≠ 0 := hnx_pos.ne'
    set u₀ : Θ := ‖x₀‖⁻¹ • x₀
    have hu₀_norm : ‖u₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le), inv_mul_cancel₀ hnx_ne]
    have hTu₀ : ‖T u₀‖ ≤ B := norm_le_of_inner_unit hB (h u₀ hu₀_norm)
    have hscale : T x₀ = ‖x₀‖ • T u₀ := by
      dsimp [u₀]
      rw [map_smul, smul_smul, mul_inv_cancel₀ hnx_ne, one_smul]
    rw [hscale, norm_smul, Real.norm_of_nonneg hnx_pos.le]
    nlinarith

private lemma two_mul_log_le_self {μ : ℝ} (hμ : 2 ≤ μ) : 2 * Real.log μ ≤ μ := by
  set f : ℝ → ℝ := fun x ↦ x - 2 * Real.log x
  set f' : ℝ → ℝ := fun x ↦ 1 - 2 * x⁻¹
  have hf_deriv : ∀ x ∈ Icc (2 : ℝ) μ, HasDerivAt f (f' x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := by linarith [hx.1]
    exact (hasDerivAt_id x).sub ((Real.hasDerivAt_log hx_ne).const_mul 2)
  have hf_mono : MonotoneOn f (Icc (2 : ℝ) μ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 μ)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx_mem : x ∈ Icc (2 : ℝ) μ := interior_subset hx
    have hx_pos : 0 < x := by linarith [hx_mem.1]
    rw [(hf_deriv x hx_mem).deriv]
    dsimp [f']
    have hinv : 2 * x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx_pos]
      exact hx_mem.1
    linarith
  have h2_le : f 2 ≤ f μ := hf_mono ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp [f] at h2_le
  linarith

private lemma exp_neg_mul_le_inv_sq {μ t : ℝ} (hμ : 2 < μ)
    (ht : (2 / μ) * Real.log μ ≤ t) :
    Real.exp (-μ * t) ≤ 1 / μ ^ 2 := by
  have hμ_pos : 0 < μ := by linarith
  have hμt : 2 * Real.log μ ≤ μ * t := by
    have := mul_le_mul_of_nonneg_left ht hμ_pos.le
    convert this using 1
    field_simp [hμ_pos.ne']
  have hexp_log : Real.exp (-(2 * Real.log μ)) = 1 / μ ^ 2 := by
    rw [Real.exp_neg, ← Real.log_rpow hμ_pos, Real.exp_log (by positivity)]
    norm_cast
    rw [one_div]
  calc
    Real.exp (-μ * t) ≤ Real.exp (-(2 * Real.log μ)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / μ ^ 2 := hexp_log

private lemma mul_exp_neg_mul_le_inv_sq {μ t : ℝ} (hμ : 2 < μ)
    (ht : (2 / μ) * Real.log μ ≤ t) :
    t * Real.exp (-μ * t) ≤ 1 / μ ^ 2 := by
  have hμ_pos : 0 < μ := by linarith
  set t₀ : ℝ := (2 / μ) * Real.log μ
  have hlog2_low : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogμ_low : (1 / 2 : ℝ) ≤ Real.log μ :=
    hlog2_low.trans (Real.log_le_log (by norm_num) hμ.le)
  have hμt₀ : 1 ≤ μ * t₀ := by
    have : μ * t₀ = 2 * Real.log μ := by
      dsimp [t₀]
      field_simp [hμ_pos.ne']
    linarith
  set g : ℝ → ℝ := fun x ↦ x * Real.exp (-μ * x)
  set g' : ℝ → ℝ := fun x ↦ (1 - μ * x) * Real.exp (-μ * x)
  have hg_deriv : ∀ x ∈ Icc t₀ t, HasDerivAt g (g' x) x := by
    intro x _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * x)) x := by
      convert ((hasDerivAt_id' x).const_mul (-μ)).exp using 1
      ring
    convert (hasDerivAt_id' x).mul hexp using 1
    dsimp [g']
    ring
  have hg_anti : AntitoneOn g (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx_mem : x ∈ Icc t₀ t := interior_subset hx
    rw [(hg_deriv x hx_mem).deriv]
    dsimp [g']
    have h1 : 1 - μ * x ≤ 0 := by nlinarith [hx_mem.1]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  have hgt_le : g t ≤ g t₀ := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hexp_t₀ : Real.exp (-μ * t₀) = 1 / μ ^ 2 := by
    have hmul : -μ * t₀ = -(2 * Real.log μ) := by
      dsimp [t₀]
      field_simp [hμ_pos.ne']
    rw [hmul, Real.exp_neg, ← Real.log_rpow hμ_pos, Real.exp_log (by positivity)]
    norm_cast
    rw [one_div]
  have ht₀_le_one : t₀ ≤ 1 := by
    have h2log : 2 * Real.log μ ≤ μ := two_mul_log_le_self hμ.le
    dsimp [t₀]
    rw [div_mul_eq_mul_div, div_le_one hμ_pos]
    exact h2log
  calc
    t * Real.exp (-μ * t) = g t := rfl
    _ ≤ g t₀ := hgt_le
    _ = t₀ * (1 / μ ^ 2) := by dsimp [g]; rw [hexp_t₀]
    _ ≤ 1 * (1 / μ ^ 2) := by gcongr
    _ = 1 / μ ^ 2 := one_mul _

private lemma continuousOn_F_comp_nudged {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {b : Θ} {μ t : ℝ}
    (hb : b ∈ B) (hμ : μ₀ ≤ μ)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb) :
    ContinuousOn (fun s ↦ F (v b s) b) (Icc 0 t) := by
  have hv_cont : ContinuousOn (v b) (Icc 0 t) :=
    fun s hs ↦ (hv_sol s hs.1).continuousAt.continuousWithinAt
  have hv_maps : MapsTo (v b) (Icc 0 t) (Metric.closedBall (0 : E) R) :=
    fun s hs ↦ hball.nudged_mem b hb μ hμ s hs.1
  have hFb_ball : ContinuousOn (fun w ↦ F w b) (Metric.closedBall (0 : E) R) :=
    fun w hw ↦ (htech.hasFDerivAt_state w hw b hb).continuousAt.continuousWithinAt
  exact hFb_ball.comp hv_cont hv_maps

private lemma continuousOn_nudged_deriv {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {v' : ℝ → E} {a b : Θ} {μ t : ℝ}
    (hb : b ∈ B) (hμ : μ₀ ≤ μ)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hv'_eq : ∀ s : ℝ, 0 ≤ s → HasDerivAt (v b) (v' s) s)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb) :
    ContinuousOn v' (Icc 0 t) := by
  have hv_cont : ContinuousOn (v b) (Icc 0 t) :=
    fun s hs ↦ (hv_sol s hs.1).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hu_sol s hs.1).continuousAt.continuousWithinAt
  have hFv_cont : ContinuousOn (fun s ↦ F (v b s) b) (Icc 0 t) :=
    continuousOn_F_comp_nudged hb hμ hv_sol hball htech
  have hv'_on : EqOn v' (fun s ↦ -F (v b s) b - μ • I_h (v b s - u s)) (Icc 0 t) :=
    fun s hs ↦ (hv'_eq s hs.1).unique (hv_sol s hs.1)
  exact ContinuousOn.congr
    (hFv_cont.neg.sub ((I_h.continuous.comp_continuousOn (hv_cont.sub hu_cont)).const_smul μ))
    hv'_on

end Helpers

section DerivativeBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Lemma 4.1 (`lem:dvdt_bounded`), Part 1 — Observable error bound**:
for `μ > 0`, `μ ≥ μ₀`, and `‖v(b, t) - u(t)‖ ≤ C_z`, the observable error
`q(t) = I_h (v(b, t) - u(t))` satisfies
`‖q(t)‖ ≤ e^{-μ t} ‖q(0)‖ + (C_G / μ) (1 - e^{-μ t})` where `C_G = L_F C_z + C_F ‖b - a‖`. -/
theorem norm_obs_error_le
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb C_z : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a b : Θ} {μ : ℝ}
    (ha : a ∈ B) (hb : b ∈ B) (hμ_pos : 0 < μ) (hμ : μ₀ ≤ μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hz_bound : ∀ t : ℝ, 0 ≤ t → ‖v b t - u t‖ ≤ C_z)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖I_h (v b t - u t)‖ ≤
      Real.exp (-μ * t) * ‖I_h (v b 0 - u 0)‖ +
        ((L_F * C_z + C_F * ‖b - a‖) / μ) * (1 - Real.exp (-μ * t)) := by
  set E₀ : ℝ := ‖I_h (v b 0 - u 0)‖
  set C_G : ℝ := L_F * C_z + C_F * ‖b - a‖
  have hCz_nn : 0 ≤ C_z := le_trans (norm_nonneg _) (hz_bound 0 le_rfl)
  have hCG_nn : 0 ≤ C_G := by
    have := htech.L_F_nonneg
    have := htech.C_F_nonneg
    dsimp [C_G]
    positivity
  have h1m_nn : 0 ≤ 1 - Real.exp (-μ * t) := by
    have : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hrhs_nn : 0 ≤ Real.exp (-μ * t) * E₀ + (C_G / μ) * (1 - Real.exp (-μ * t)) := by
    have : 0 ≤ E₀ := norm_nonneg _
    positivity
  refine norm_le_of_inner_unit hrhs_nn fun e he_norm ↦ ?_
  set q : ℝ → E := fun s ↦ I_h (v b s - u s)
  set q' : ℝ → E := fun s ↦ -μ • q s - I_h (F (v b s) b - F (u s) a)
  have hq_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt q (q' s) s := by
    intro s hs
    have hdiff : HasDerivAt (fun τ ↦ v b τ - u τ)
        ((-F (v b s) b - μ • q s) - (-F (u s) a)) s :=
      (hv_sol s hs).sub (hu_sol s hs)
    have hcomp := I_h.hasFDerivAt.comp_hasDerivAt s hdiff
    have hlin : I_h (-F (v b s) b - μ • q s - -F (u s) a) = q' s := by
      dsimp [q, q']
      simp only [map_sub, map_neg, map_smul, hproj.apply_apply]
      module
    simpa only [Function.comp_def, hlin] using hcomp
  set ψ : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * ⟪q s, e⟫
  set ψ' : ℝ → ℝ := fun s ↦ -Real.exp (μ * s) * ⟪I_h (F (v b s) b - F (u s) a), e⟫
  have hψ_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * s)) s := by
      convert ((hasDerivAt_id' s).const_mul μ).exp using 1
      ring
    have hinner : HasDerivAt (fun τ : ℝ ↦ ⟪q τ, e⟫) ⟪q' s, e⟫ s := by
      simpa using HasDerivAt.inner (𝕜 := ℝ) (hq_deriv s hs.1) (hasDerivAt_const s e)
    convert hexp.mul hinner using 1
    dsimp [ψ', q']
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hψ'_int : IntervalIntegrable ψ' volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    have hu_cont : ContinuousOn u (Icc 0 t) :=
      fun s hs ↦ (hu_sol s hs.1).continuousAt.continuousWithinAt
    have hu_maps : MapsTo u (Icc 0 t) (Metric.closedBall (0 : E) R) :=
      fun s hs ↦ hball.drive_mem s hs.1
    have hFa_ball : ContinuousOn (fun w ↦ F w a) (Metric.closedBall (0 : E) R) :=
      fun w hw ↦ (htech.hasFDerivAt_state w hw a ha).continuousAt.continuousWithinAt
    have hFv_cont : ContinuousOn (fun s ↦ F (v b s) b) (Icc 0 t) :=
      continuousOn_F_comp_nudged hb hμ hv_sol hball htech
    have hFu_cont : ContinuousOn (fun s ↦ F (u s) a) (Icc 0 t) :=
      hFa_ball.comp hu_cont hu_maps
    have hIh_cont : ContinuousOn (fun s ↦ I_h (F (v b s) b - F (u s) a)) (Icc 0 t) :=
      I_h.continuous.comp_continuousOn (hFv_cont.sub hFu_cont)
    have hinner_cont : ContinuousOn (fun s ↦ ⟪I_h (F (v b s) b - F (u s) a), e⟫) (Icc 0 t) :=
      continuous_inner.comp_continuousOn (hIh_cont.prodMk continuousOn_const)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn).mul
      hinner_cont
  have hftc : ∫ s in (0 : ℝ)..t, ψ' s = ψ t - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_int
  have hpt : ∀ s ∈ Icc (0 : ℝ) t, ψ' s ≤ C_G * Real.exp (μ * s) := by
    intro s hs
    have hF_lip : ‖F (v b s) b - F (u s) a‖ ≤ C_G := by
      have h1 : ‖F (v b s) b - F (u s) b‖ ≤ L_F * ‖v b s - u s‖ :=
        htech.lipschitz_state (convex_closedBall (0 : E) R)
          (hball.nudged_mem b hb μ hμ s hs.1) (hball.drive_mem s hs.1) hb
      have h2 : ‖F (u s) b - F (u s) a‖ ≤ C_F * ‖b - a‖ :=
        htech.lipschitz_param (u s) (hball.drive_mem s hs.1) a ha b hb
      have htri : ‖F (v b s) b - F (u s) a‖ ≤
          ‖F (v b s) b - F (u s) b‖ + ‖F (u s) b - F (u s) a‖ := by
        calc
          ‖F (v b s) b - F (u s) a‖
            = ‖(F (v b s) b - F (u s) b) + (F (u s) b - F (u s) a)‖ := by abel_nf
          _ ≤ ‖F (v b s) b - F (u s) b‖ + ‖F (u s) b - F (u s) a‖ := norm_add_le _ _
      have := htech.L_F_nonneg
      have := hz_bound s hs.1
      dsimp [C_G]
      nlinarith
    have hcs : |⟪I_h (F (v b s) b - F (u s) a), e⟫| ≤ C_G := by
      calc
        |⟪I_h (F (v b s) b - F (u s) a), e⟫|
          ≤ ‖I_h (F (v b s) b - F (u s) a)‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖F (v b s) b - F (u s) a‖ * 1 := by
            rw [he_norm]
            gcongr
            exact hproj.norm_obs_le _
        _ ≤ C_G := by linarith
    have hexp_pos : 0 ≤ Real.exp (μ * s) := (Real.exp_pos _).le
    have hneg : -⟪I_h (F (v b s) b - F (u s) a), e⟫ ≤ C_G := by
      linarith [neg_abs_le ⟪I_h (F (v b s) b - F (u s) a), e⟫]
    dsimp [ψ']
    nlinarith
  have hint_c : IntervalIntegrable (fun s : ℝ ↦ C_G * Real.exp (μ * s)) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint_exp : ∫ s in (0 : ℝ)..t, C_G * Real.exp (μ * s) =
      (C_G / μ) * (Real.exp (μ * t) - 1) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ (C_G / μ) * Real.exp (μ * τ)) (C_G * Real.exp (μ * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * s)) s := by
        convert ((hasDerivAt_id' s).const_mul μ).exp using 1
        ring
      convert hexp.const_mul (C_G / μ) using 1
      field_simp [hμ_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    simp [mul_sub]
  have hint_mono := intervalIntegral.integral_mono_on ht hψ'_int hint_c hpt
  rw [hftc, hint_exp] at hint_mono
  have hψ0 : ⟪q 0, e⟫ ≤ E₀ := by
    calc
      ⟪q 0, e⟫ ≤ ‖q 0‖ * ‖e‖ := real_inner_le_norm _ _
      _ = E₀ := by rw [he_norm, mul_one]
  have hψ_t : Real.exp (μ * t) * ⟪q t, e⟫ ≤ E₀ + (C_G / μ) * (Real.exp (μ * t) - 1) := by
    dsimp [ψ] at hint_mono
    simp only [mul_zero, Real.exp_zero, one_mul] at hint_mono
    linarith
  have hexp_neg_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hψ_t hexp_neg_pos.le
  have hexp_cancel : Real.exp (-μ * t) * (Real.exp (μ * t) * ⟪q t, e⟫) = ⟪q t, e⟫ := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -μ * t + μ * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hexp_rhs : Real.exp (-μ * t) * (E₀ + (C_G / μ) * (Real.exp (μ * t) - 1)) =
      Real.exp (-μ * t) * E₀ + (C_G / μ) * (1 - Real.exp (-μ * t)) := by
    have h1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
      rw [← Real.exp_add]
      have : -μ * t + μ * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      Real.exp (-μ * t) * (E₀ + (C_G / μ) * (Real.exp (μ * t) - 1))
        = Real.exp (-μ * t) * E₀ +
            (C_G / μ) * (Real.exp (-μ * t) * Real.exp (μ * t) - Real.exp (-μ * t)) := by
          ring
      _ = Real.exp (-μ * t) * E₀ + (C_G / μ) * (1 - Real.exp (-μ * t)) := by rw [h1]
  linarith

/-- **Lemma 4.1 (`lem:dvdt_bounded`), Part 2 — Time derivative bound with initial layer**:
under the standing assumptions, `‖v'(t)‖ ≤ C_v + μ E₀ e^{-μ t}` where
`C_v = M_F + L_F C_z + C_F ‖b - a‖` and `E₀ = ‖I_h (v(b, 0) - u(0))‖`. -/
theorem norm_deriv_nudged_le
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb C_z M_F : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {v' : ℝ → E} {a b : Θ} {μ : ℝ}
    (ha : a ∈ B) (hb : b ∈ B) (hμ_pos : 0 < μ) (hμ : μ₀ ≤ μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hv'_eq : ∀ t : ℝ, 0 ≤ t → HasDerivAt (v b) (v' t) t)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hz_bound : ∀ t : ℝ, 0 ≤ t → ‖v b t - u t‖ ≤ C_z)
    (hMF : ∀ t : ℝ, 0 ≤ t → ‖F (v b t) b‖ ≤ M_F)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖v' t‖ ≤ (M_F + L_F * C_z + C_F * ‖b - a‖) +
      μ * ‖I_h (v b 0 - u 0)‖ * Real.exp (-μ * t) := by
  have hv'_val : v' t = -F (v b t) b - μ • I_h (v b t - u t) :=
    (hv'_eq t ht).unique (hv_sol t ht)
  have hq := norm_obs_error_le ha hb hμ_pos hμ hproj hu_sol hv_sol hball htech hz_bound ht
  have hCz_nn : 0 ≤ C_z := le_trans (norm_nonneg _) (hz_bound 0 le_rfl)
  have hCG_nn : 0 ≤ L_F * C_z + C_F * ‖b - a‖ := by
    have := htech.L_F_nonneg
    have := htech.C_F_nonneg
    positivity
  have h1m_le : 1 - Real.exp (-μ * t) ≤ 1 := by linarith [Real.exp_pos (-μ * t)]
  have hμq : μ * ‖I_h (v b t - u t)‖ ≤
      μ * ‖I_h (v b 0 - u 0)‖ * Real.exp (-μ * t) + (L_F * C_z + C_F * ‖b - a‖) := by
    have hmul := mul_le_mul_of_nonneg_left hq hμ_pos.le
    have hcancel : μ * (((L_F * C_z + C_F * ‖b - a‖) / μ) * (1 - Real.exp (-μ * t))) =
        (L_F * C_z + C_F * ‖b - a‖) * (1 - Real.exp (-μ * t)) := by
      field_simp [hμ_pos.ne']
    nlinarith
  have hnorm : ‖v' t‖ ≤ ‖F (v b t) b‖ + μ * ‖I_h (v b t - u t)‖ := by
    rw [hv'_val, sub_eq_add_neg]
    calc
      ‖-F (v b t) b + -(μ • I_h (v b t - u t))‖
        ≤ ‖-F (v b t) b‖ + ‖-(μ • I_h (v b t - u t))‖ := norm_add_le _ _
      _ = ‖F (v b t) b‖ + μ * ‖I_h (v b t - u t)‖ := by
          rw [norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hμ_pos.le]
  linarith [hMF t ht]

/-- **Lemma 4.1 (`lem:dvdt_bounded`), Part 3 — Exponentially weighted integral bound**:
for every `γ > 0`, `∫₀ᵗ e^{-γ (t - s)} ‖v'(s)‖ ds ≤ C_v / γ + E₀`, independent of `μ`. -/
theorem integral_exp_mul_norm_deriv_le
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb C_z M_F : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {v' : ℝ → E} {a b : Θ} {μ : ℝ}
    (ha : a ∈ B) (hb : b ∈ B) (hμ_pos : 0 < μ) (hμ : μ₀ ≤ μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hv'_eq : ∀ t : ℝ, 0 ≤ t → HasDerivAt (v b) (v' t) t)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hz_bound : ∀ t : ℝ, 0 ≤ t → ‖v b t - u t‖ ≤ C_z)
    (hMF : ∀ t : ℝ, 0 ≤ t → ‖F (v b t) b‖ ≤ M_F)
    {γ : ℝ} (hγ_pos : 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ‖v' s‖ ≤
      (M_F + L_F * C_z + C_F * ‖b - a‖) / γ + ‖I_h (v b 0 - u 0)‖ := by
  set E₀ : ℝ := ‖I_h (v b 0 - u 0)‖
  set C_v : ℝ := M_F + L_F * C_z + C_F * ‖b - a‖
  have hCz_nn : 0 ≤ C_z := le_trans (norm_nonneg _) (hz_bound 0 le_rfl)
  have hMF_nn : 0 ≤ M_F := le_trans (norm_nonneg _) (hMF 0 le_rfl)
  have hCv_nn : 0 ≤ C_v := by
    have := htech.L_F_nonneg
    have := htech.C_F_nonneg
    dsimp [C_v]
    positivity
  have hE₀_nn : 0 ≤ E₀ := norm_nonneg _
  set rhs : ℝ → ℝ := fun s ↦ C_v * Real.exp (-γ * (t - s)) + μ * E₀ * Real.exp (-μ * s)
  have hrhs_int : IntervalIntegrable rhs volume 0 t := by
    have h1 : Continuous (fun s : ℝ ↦ C_v * Real.exp (-γ * (t - s))) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have h2 : Continuous (fun s : ℝ ↦ μ * E₀ * Real.exp (-μ * s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (h1.add h2).intervalIntegrable 0 t
  have hlhs_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-γ * (t - s)) * ‖v' s‖) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    have hv'_cont : ContinuousOn v' (Icc 0 t) :=
      continuousOn_nudged_deriv hb hμ hu_sol hv_sol hv'_eq hball htech
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-γ * (t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    exact hexp_cont.mul hv'_cont.norm
  have hpt : ∀ s ∈ Icc (0 : ℝ) t, Real.exp (-γ * (t - s)) * ‖v' s‖ ≤ rhs s := by
    intro s hs
    have hdv := norm_deriv_nudged_le ha hb hμ_pos hμ hproj hu_sol hv_sol hv'_eq
      hball htech hz_bound hMF hs.1
    have hexp_pos : 0 ≤ Real.exp (-γ * (t - s)) := (Real.exp_pos _).le
    have hexp_le_one : Real.exp (-γ * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hs.2])
    have hterm2 : Real.exp (-γ * (t - s)) * (μ * E₀ * Real.exp (-μ * s)) ≤
        μ * E₀ * Real.exp (-μ * s) := by
      have : 0 ≤ μ * E₀ * Real.exp (-μ * s) := by positivity [Real.exp_pos (-μ * s)]
      nlinarith
    dsimp [rhs, C_v, E₀]
    nlinarith
  have hmono := intervalIntegral.integral_mono_on ht hlhs_int hrhs_int hpt
  have hint_rhs : ∫ s in (0 : ℝ)..t, rhs s =
      (C_v / γ) * (1 - Real.exp (-γ * t)) + E₀ * (1 - Real.exp (-μ * t)) := by
    set F_anti : ℝ → ℝ := fun s ↦ (C_v / γ) * Real.exp (-γ * (t - s)) - E₀ * Real.exp (-μ * s)
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F_anti (rhs s) s := by
      intro s _
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-γ * (t - τ)))
          (γ * Real.exp (-γ * (t - s))) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -γ * (t - τ)) γ s := by
          simpa using ((hasDerivAt_id' s).const_sub t).const_mul (-γ)
        convert hlin.exp using 1
        ring
      have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-μ * τ)) (-μ * Real.exp (-μ * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-μ)).exp using 1
        ring
      convert (h1.const_mul (C_v / γ)).sub (h2.const_mul E₀) using 1
      dsimp [rhs]
      field_simp [hγ_pos.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hrhs_int]
    dsimp [F_anti]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  have h1m_γ : 1 - Real.exp (-γ * t) ≤ 1 := by linarith [Real.exp_pos (-γ * t)]
  have h1m_μ : 1 - Real.exp (-μ * t) ≤ 1 := by linarith [Real.exp_pos (-μ * t)]
  have hbound_rhs : (C_v / γ) * (1 - Real.exp (-γ * t)) + E₀ * (1 - Real.exp (-μ * t)) ≤
      C_v / γ + E₀ := by
    have : 0 ≤ C_v / γ := div_nonneg hCv_nn hγ_pos.le
    nlinarith
  linarith

end DerivativeBound

section SensitivityBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Lemma 4.2 (`lemma:Wsmall`), modular form**: when `‖W(0)‖ ≤ C_0 / μ` and the
exponentially weighted integral of `‖v'(s)‖` is bounded by `C_v / γ_φ + E_0`, for all `t ≥ 0`
we have `‖W(t)‖ ≤ C_w / μ` with explicit `μ`-independent constant
`C_w = C_φ C_0 + (1 + C_φ) C_F + C_φ L_Fb (C_v / γ_φ + E_0) + C_φ L_F C_F / γ_φ`. -/
theorem opNorm_sensitivity_le_of_intBound
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax C_0 C_v E_0 : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {v' : ℝ → E} {a b : Θ} {μ : ℝ}
    {Φ : ℝ → ℝ → E →L[ℝ] E} {W : ℝ → Θ →L[ℝ] E}
    (hb : b ∈ B) (hμ_pos : 0 < μ) (hμ : μ₀ ≤ μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hobs : IsObservableParam D_bF J_h (Metric.closedBall (0 : E) R) B)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hv'_eq : ∀ s : ℝ, 0 ≤ s → HasDerivAt (v b) (v' s) s)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax)
    (hΦ : IsStateTransitionOp D_vF I_h μ (v b) b Φ)
    (hW : IsSensitivitySolution D_vF D_bF I_h μ (v b) b W)
    (hC0 : 0 ≤ C_0) (hCv : 0 ≤ C_v) (hE0 : 0 ≤ E_0)
    (hW0 : ‖W 0‖ ≤ C_0 / μ)
    (hv'_int_bound : ∀ t : ℝ, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, Real.exp (-(α / (2 * lamMax)) * (t - s)) * ‖v' s‖ ≤
        C_v / (α / (2 * lamMax)) + E_0) :
    let C_φ : ℝ := Real.sqrt (lamMax / lamMin)
    let γ_φ : ℝ := α / (2 * lamMax)
    let C_w : ℝ := C_φ * C_0 + (1 + C_φ) * C_F +
      C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ
    0 ≤ C_w ∧ ∀ t : ℝ, 0 ≤ t → ‖W t‖ ≤ C_w / μ := by
  intro C_φ γ_φ C_w
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hdiss.lamMin_pos hdiss.lamMin_le_lamMax
  have hγ_pos : 0 < γ_φ := div_pos hdiss.alpha_pos (mul_pos two_pos hlamMax_pos)
  have hCφ_nn : 0 ≤ C_φ := Real.sqrt_nonneg _
  have hLF_nn := htech.L_F_nonneg
  have hCF_nn := htech.C_F_nonneg
  have hLFb_nn := htech.L_Fb_nonneg
  have hCw_nn : 0 ≤ C_w := by
    dsimp [C_w]
    positivity
  refine ⟨hCw_nn, fun t ht ↦ ?_⟩
  refine opNorm_le_of_inner_unit (T := W t) (div_nonneg hCw_nn hμ_pos.le) fun x₀ hx₀ e he ↦ ?_
  have hv_mem : ∀ s : ℝ, 0 ≤ s → v b s ∈ Metric.closedBall (0 : E) R :=
    fun s hs ↦ hball.nudged_mem b hb μ hμ s hs
  -- Introduce `Y(s) = Φ(t, s) (W(s) x₀ + μ⁻¹ D_bF(v(s); b) x₀)` and differentiate on `[0, t]`.
  set Z : ℝ → E := fun s ↦ W s x₀ + μ⁻¹ • D_bF (v b s) b x₀
  set Z' : ℝ → E := fun s ↦
    -((D_vF (v b s) b + μ • I_h) (W s x₀) + D_bF (v b s) b x₀) + μ⁻¹ • (D_bvF (v b s) b (v' s) x₀)
  have hZ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt Z (Z' s) s := by
    intro s hs
    have hWx : HasDerivAt (fun τ ↦ W τ x₀)
        (-((D_vF (v b s) b).comp (W s) + D_bF (v b s) b + μ • I_h.comp (W s)) x₀) s :=
      (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt s (hW s hs)
    have hDb : HasDerivAt (fun τ ↦ D_bF (v b τ) b x₀) (D_bvF (v b s) b (v' s) x₀) s :=
      (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt s
        (htech.hasDerivAt_D_bF_comp b hb (v b) v' s (hv_mem s hs) (hv'_eq s hs))
    convert hWx.add (hDb.const_smul μ⁻¹) using 1
    dsimp [Z']
    simp only [FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply]
    abel
  set Y : ℝ → E := fun s ↦ Φ t s (Z s)
  set R_op : ℝ → E := fun s ↦
    μ⁻¹ • Φ t s (D_vF (v b s) b (D_bF (v b s) b x₀) + D_bvF (v b s) b (v' s) x₀)
  have hY_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt Y (R_op s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hΦ_back := hΦ.backward_deriv s t hs.1 hs.2
    have hZs := hZ_deriv s hs.1
    have hcomp : HasDerivAt (fun σ ↦ Φ t σ (Z σ))
        (((Φ t s).comp (D_vF (v b s) b + μ • I_h)) (Z s) + Φ t s (Z' s)) s :=
      hΦ_back.clm_apply hZs
    convert hcomp using 1
    have hobs_eq : I_h (D_bF (v b s) b x₀) = D_bF (v b s) b x₀ :=
      DFunLike.congr_fun (hobs.obs_comp_eq hproj (hv_mem s hs.1) hb) x₀
    dsimp [R_op, Z, Z']
    simp only [FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, map_add, map_neg, map_smul, hobs_eq]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    abel
  set φ : ℝ → ℝ := fun s ↦ ⟪Y s, e⟫
  set φ' : ℝ → ℝ := fun s ↦ ⟪R_op s, e⟫
  have hφ_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt φ (φ' s) s := by
    intro s hs
    simpa using HasDerivAt.inner (𝕜 := ℝ) (hY_deriv s hs) (hasDerivAt_const s e)
  have hφ_cont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
    (hφ_deriv s (uIcc_of_le ht ▸ hs)).continuousAt.continuousWithinAt
  -- Express `⟪W(t) x₀, e⟫` via `φ(t) - φ(0)`.
  have hYt : Y t = W t x₀ + μ⁻¹ • D_bF (v b t) b x₀ := by
    dsimp [Y, Z]
    rw [hΦ.diag_eq_id t ht, ContinuousLinearMap.id_apply]
  have hY0 : Y 0 = Φ t 0 (W 0 x₀) + μ⁻¹ • Φ t 0 (D_bF (v b 0) b x₀) := by
    dsimp [Y, Z]
    rw [map_add, map_smul]
  have hWt_decomp : ⟪W t x₀, e⟫ =
      ⟪Φ t 0 (W 0 x₀), e⟫ +
        μ⁻¹ * (⟪Φ t 0 (D_bF (v b 0) b x₀), e⟫ - ⟪D_bF (v b t) b x₀, e⟫) +
        (φ t - φ 0) := by
    dsimp [φ]
    rw [hYt, hY0, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  -- Bound the initial-condition and boundary terms.
  have hΦt0 : ‖Φ t 0‖ ≤ C_φ := by
    have hdec := opNorm_transitionOp_le hb hμ hv_mem hdiss hΦ le_rfl ht
    have hexp_le : Real.exp (-(α / (2 * lamMax)) * (t - 0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    dsimp [C_φ]
    nlinarith
  have hterm_init : ⟪Φ t 0 (W 0 x₀), e⟫ ≤ (C_φ * C_0) / μ := by
    calc
      ⟪Φ t 0 (W 0 x₀), e⟫ ≤ ‖Φ t 0 (W 0 x₀)‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ (‖Φ t 0‖ * (‖W 0‖ * ‖x₀‖)) * 1 := by
          rw [he]
          gcongr
          exact (Φ t 0).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left ((W 0).le_opNorm _) (norm_nonneg _))
      _ ≤ (C_φ * ((C_0 / μ) * 1)) * 1 := by gcongr
      _ = (C_φ * C_0) / μ := by ring
  have hterm_bdry : μ⁻¹ * (⟪Φ t 0 (D_bF (v b 0) b x₀), e⟫ - ⟪D_bF (v b t) b x₀, e⟫) ≤
      ((1 + C_φ) * C_F) / μ := by
    have h1 : ⟪Φ t 0 (D_bF (v b 0) b x₀), e⟫ ≤ C_φ * C_F := by
      calc
        ⟪Φ t 0 (D_bF (v b 0) b x₀), e⟫ ≤ ‖Φ t 0 (D_bF (v b 0) b x₀)‖ * ‖e‖ :=
          real_inner_le_norm _ _
        _ ≤ (‖Φ t 0‖ * (‖D_bF (v b 0) b‖ * ‖x₀‖)) * 1 := by
            rw [he]
            gcongr
            exact (Φ t 0).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_left ((D_bF (v b 0) b).le_opNorm _) (norm_nonneg _))
        _ ≤ (C_φ * (C_F * 1)) * 1 := by
            gcongr
            exact htech.opNorm_D_bF_le _ (hv_mem 0 le_rfl) b hb
        _ = C_φ * C_F := by ring
    have h2 : -⟪D_bF (v b t) b x₀, e⟫ ≤ C_F := by
      have hcs : |⟪D_bF (v b t) b x₀, e⟫| ≤ C_F := by
        calc
          |⟪D_bF (v b t) b x₀, e⟫| ≤ ‖D_bF (v b t) b x₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖D_bF (v b t) b‖ * ‖x₀‖) * 1 := by
              rw [he]
              gcongr
              exact (D_bF (v b t) b).le_opNorm _
          _ ≤ (C_F * 1) * 1 := by
              gcongr
              exact htech.opNorm_D_bF_le _ (hv_mem t ht) b hb
          _ = C_F := by ring
      linarith [neg_abs_le ⟪D_bF (v b t) b x₀, e⟫]
    have hμinv_nn : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ_pos.le
    calc
      μ⁻¹ * (⟪Φ t 0 (D_bF (v b 0) b x₀), e⟫ - ⟪D_bF (v b t) b x₀, e⟫)
        ≤ μ⁻¹ * (C_φ * C_F + C_F) := by nlinarith
      _ = ((1 + C_φ) * C_F) / μ := by field_simp [hμ_pos.ne']; ring
  -- Bound the integral term `∫₀ᵗ φ'(s) ds`.
  set rhs_int : ℝ → ℝ := fun s ↦
    (C_φ * L_F * C_F / μ) * Real.exp (-γ_φ * (t - s)) +
      (C_φ * L_Fb / μ) * (Real.exp (-γ_φ * (t - s)) * ‖v' s‖)
  have hpt : ∀ s ∈ Icc (0 : ℝ) t, φ' s ≤ rhs_int s := by
    intro s hs
    have hΦts : ‖Φ t s‖ ≤ C_φ * Real.exp (-γ_φ * (t - s)) :=
      opNorm_transitionOp_le hb hμ hv_mem hdiss hΦ hs.1 hs.2
    have hinner_le : ‖D_vF (v b s) b (D_bF (v b s) b x₀) + D_bvF (v b s) b (v' s) x₀‖ ≤
        L_F * C_F + L_Fb * ‖v' s‖ := by
      have ht1 : ‖D_vF (v b s) b (D_bF (v b s) b x₀)‖ ≤ L_F * C_F := by
        calc
          ‖D_vF (v b s) b (D_bF (v b s) b x₀)‖
            ≤ ‖D_vF (v b s) b‖ * (‖D_bF (v b s) b‖ * ‖x₀‖) :=
              (D_vF (v b s) b).le_opNorm _ |>.trans
                (mul_le_mul_of_nonneg_left ((D_bF (v b s) b).le_opNorm _) (norm_nonneg _))
          _ ≤ L_F * (C_F * 1) := by
              gcongr
              · exact htech.opNorm_D_vF_le _ (hv_mem s hs.1) b hb
              · exact htech.opNorm_D_bF_le _ (hv_mem s hs.1) b hb
          _ = L_F * C_F := by ring
      have ht2 : ‖D_bvF (v b s) b (v' s) x₀‖ ≤ L_Fb * ‖v' s‖ := by
        calc
          ‖D_bvF (v b s) b (v' s) x₀‖
            ≤ (‖D_bvF (v b s) b‖ * ‖v' s‖) * ‖x₀‖ :=
              (D_bvF (v b s) b (v' s)).le_opNorm _ |>.trans
                (mul_le_mul_of_nonneg_right ((D_bvF (v b s) b).le_opNorm _) (norm_nonneg _))
          _ ≤ (L_Fb * ‖v' s‖) * 1 := by
              gcongr
              exact htech.opNorm_D_bvF_le _ (hv_mem s hs.1) b hb
          _ = L_Fb * ‖v' s‖ := by ring
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hμinv_nn : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ_pos.le
    calc
      φ' s = ⟪R_op s, e⟫ := rfl
      _ ≤ ‖R_op s‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ (μ⁻¹ * (‖Φ t s‖ * ‖D_vF (v b s) b (D_bF (v b s) b x₀) +
            D_bvF (v b s) b (v' s) x₀‖)) * 1 := by
          rw [he]
          dsimp [R_op]
          rw [norm_smul, Real.norm_of_nonneg hμinv_nn]
          gcongr
          exact (Φ t s).le_opNorm _
      _ ≤ (μ⁻¹ * ((C_φ * Real.exp (-γ_φ * (t - s))) * (L_F * C_F + L_Fb * ‖v' s‖))) * 1 := by
          gcongr
      _ = rhs_int s := by
          dsimp [rhs_int]
          field_simp [hμ_pos.ne']
  have hv'_cont : ContinuousOn v' (Icc 0 t) :=
    continuousOn_nudged_deriv hb hμ hu_sol hv_sol hv'_eq hball htech
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-γ_φ * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hv'_norm_int :
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (-γ_φ * (t - s)) * ‖v' s‖) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hexp_cont.continuousOn.mul hv'_cont.norm
  have hexp_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-γ_φ * (t - s))) volume 0 t :=
    hexp_cont.intervalIntegrable 0 t
  have hrhs_cont : ContinuousOn rhs_int (Icc 0 t) :=
    (hexp_cont.continuousOn.const_mul _).add
      ((hexp_cont.continuousOn.mul hv'_cont.norm).const_mul _)
  have hint_mono : φ t - φ 0 ≤ ∫ s in (0 : ℝ)..t, rhs_int s :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht hφ_cont
      (fun s hs ↦ (hφ_deriv s (uIcc_of_le ht ▸ Ico_subset_Icc_self hs)).hasDerivWithinAt)
      hrhs_cont.integrableOn_Icc (fun s hs ↦ hpt s (Ico_subset_Icc_self hs))
  have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) ≤ 1 / γ_φ := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ (1 / γ_φ) * Real.exp (-γ_φ * (t - τ)))
          (Real.exp (-γ_φ * (t - s))) s := by
      intro s _
      have hlin : HasDerivAt (fun τ : ℝ ↦ -γ_φ * (t - τ)) γ_φ s := by
        simpa using ((hasDerivAt_id' s).const_sub t).const_mul (-γ_φ)
      convert hlin.exp.const_mul (1 / γ_φ) using 1
      field_simp [hγ_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hexp_int]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    have : 0 ≤ (1 / γ_φ) * Real.exp (-γ_φ * t) := by positivity [Real.exp_pos (-γ_φ * t)]
    linarith
  have hint_rhs_eval : ∫ s in (0 : ℝ)..t, rhs_int s =
      (C_φ * L_F * C_F / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s))) +
        (C_φ * L_Fb / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) * ‖v' s‖) := by
    dsimp [rhs_int]
    rw [intervalIntegral.integral_add (hexp_int.const_mul _) (hv'_norm_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_bound : φ t - φ 0 ≤
      (C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ) / μ := by
    have h1 : (C_φ * L_F * C_F / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s))) ≤
        (C_φ * L_F * C_F / γ_φ) / μ := by
      have : 0 ≤ C_φ * L_F * C_F / μ := by positivity
      calc
        (C_φ * L_F * C_F / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)))
          ≤ (C_φ * L_F * C_F / μ) * (1 / γ_φ) := mul_le_mul_of_nonneg_left hint_exp this
        _ = (C_φ * L_F * C_F / γ_φ) / μ := by ring
    have h2 : (C_φ * L_Fb / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) * ‖v' s‖) ≤
        (C_φ * L_Fb * (C_v / γ_φ + E_0)) / μ := by
      have : 0 ≤ C_φ * L_Fb / μ := by positivity
      have hv_b : ∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) * ‖v' s‖ ≤ C_v / γ_φ + E_0 :=
        hv'_int_bound t ht
      calc
        (C_φ * L_Fb / μ) * (∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) * ‖v' s‖)
          ≤ (C_φ * L_Fb / μ) * (C_v / γ_φ + E_0) := mul_le_mul_of_nonneg_left hv_b this
        _ = (C_φ * L_Fb * (C_v / γ_φ + E_0)) / μ := by ring
    have hadd_eq : (C_φ * L_F * C_F / γ_φ) / μ + (C_φ * L_Fb * (C_v / γ_φ + E_0)) / μ =
        (C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ) / μ := by ring
    linarith
  have hsum : (C_φ * C_0) / μ + ((1 + C_φ) * C_F) / μ +
      (C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ) / μ = C_w / μ := by
    dsimp [C_w]
    ring
  linarith

/-- **Lemma 4.2 (`lemma:Wsmall`) — `O(1 / μ)` uniform bound on the sensitivity operator**:
under Assumptions 2.1–2.5 (`μ > 0`, `μ ≥ μ₀`) and initial condition `‖W(0)‖ ≤ C_0 / μ`, for all
`t ≥ 0` we have `‖W(t)‖ ≤ C_w / μ` with explicit `μ`-independent constant `C_w`. -/
theorem opNorm_sensitivity_le
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax C_0 : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a b : Θ} {μ : ℝ}
    {Φ : ℝ → ℝ → E →L[ℝ] E} {W : ℝ → Θ →L[ℝ] E}
    (ha : a ∈ B) (hb : b ∈ B) (hμ_pos : 0 < μ) (hμ : μ₀ ≤ μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hobs : IsObservableParam D_bF J_h (Metric.closedBall (0 : E) R) B)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax)
    (hΦ : IsStateTransitionOp D_vF I_h μ (v b) b Φ)
    (hW : IsSensitivitySolution D_vF D_bF I_h μ (v b) b W)
    (hC0 : 0 ≤ C_0) (hW0 : ‖W 0‖ ≤ C_0 / μ) :
    let C_φ : ℝ := Real.sqrt (lamMax / lamMin)
    let γ_φ : ℝ := α / (2 * lamMax)
    let M_F : ℝ := ‖F 0 b‖ + L_F * R
    let E_0 : ℝ := ‖I_h (v b 0 - u 0)‖
    let C_v : ℝ := M_F + L_F * (2 * R) + C_F * ‖b - a‖
    let C_w : ℝ := C_φ * C_0 + (1 + C_φ) * C_F +
      C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ
    0 ≤ C_w ∧ ∀ t : ℝ, 0 ≤ t → ‖W t‖ ≤ C_w / μ := by
  intro C_φ γ_φ M_F E_0 C_v C_w
  let v' : ℝ → E := fun s ↦ -F (v b s) b - μ • I_h (v b s - u s)
  have hv'_eq : ∀ s : ℝ, 0 ≤ s → HasDerivAt (v b) (v' s) s := hv_sol
  have hz_bound : ∀ t : ℝ, 0 ≤ t → ‖v b t - u t‖ ≤ 2 * R := fun t ht ↦ by
    have hv_mem : ‖v b t‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball.nudged_mem b hb μ hμ t ht
    have hu_mem : ‖u t‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball.drive_mem t ht
    calc
      ‖v b t - u t‖ ≤ ‖v b t‖ + ‖u t‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hv_mem hu_mem
      _ = 2 * R := by ring
  have hMF : ∀ t : ℝ, 0 ≤ t → ‖F (v b t) b‖ ≤ M_F :=
    fun t ht ↦ norm_F_le_of_absorbingBall hb hμ hball htech ht
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hdiss.lamMin_pos hdiss.lamMin_le_lamMax
  have hγ_pos : 0 < γ_φ := div_pos hdiss.alpha_pos (mul_pos two_pos hlamMax_pos)
  have hv'_int_bound : ∀ t : ℝ, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, Real.exp (-γ_φ * (t - s)) * ‖v' s‖ ≤ C_v / γ_φ + E_0 :=
    fun t ht ↦ integral_exp_mul_norm_deriv_le ha hb hμ_pos hμ hproj hu_sol hv_sol hv'_eq
      hball htech hz_bound hMF hγ_pos ht
  have hCv : 0 ≤ C_v := by
    have hLF_nn := htech.L_F_nonneg
    have hCF_nn := htech.C_F_nonneg
    have hR_nn := hball.radius_pos.le
    dsimp [C_v, M_F]
    positivity
  exact opNorm_sensitivity_le_of_intBound hb hμ_pos hμ hproj hobs hu_sol hv_sol hv'_eq
    hball htech hdiss hΦ hW hC0 hCv (norm_nonneg _) hW0 hv'_int_bound

/-- **Theorem 4.3 (`thm:asymptotic_sensitivity`), modular form**: for `μ ≥ μ₀`, `μ > 2`, and
`t > (2 / μ) ln μ`, assuming the uniform sensitivity bound `‖W(s)‖ ≤ C_w / μ` and derivative
bound `‖v'(s)‖ ≤ C_v + μ E_0 e^{-μ s}`, the observable sensitivity `I_h W(t)` differs from
`asympObsSensitivity I_h D_bF μ (v(b, t)) b = -(1 / μ) I_h D_b F(v(b, t); b)` by at most
`C_ζ / μ²`, with explicit `μ`-independent constant
`C_ζ = C_0 + C_F + L_F C_w + L_Fb (C_v + E_0)`. -/
theorem opNorm_obs_sensitivity_sub_asymp_le_of_bounds
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb C_0 C_v E_0 C_w : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {v' : ℝ → E} {b : Θ} {μ : ℝ}
    {W : ℝ → Θ →L[ℝ] E}
    (hb : b ∈ B) (hμ₀ : μ₀ ≤ μ) (hμ : 2 < μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hobs : IsObservableParam D_bF J_h (Metric.closedBall (0 : E) R) B)
    (hv'_eq : ∀ s : ℝ, 0 ≤ s → HasDerivAt (v b) (v' s) s)
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hW : IsSensitivitySolution D_vF D_bF I_h μ (v b) b W)
    (hC0 : 0 ≤ C_0) (hCv : 0 ≤ C_v) (hE0 : 0 ≤ E_0) (hCw : 0 ≤ C_w)
    (hW0 : ‖W 0‖ ≤ C_0 / μ)
    (hW_bound : ∀ s : ℝ, 0 ≤ s → ‖W s‖ ≤ C_w / μ)
    (hv'_bound : ∀ s : ℝ, 0 ≤ s → ‖v' s‖ ≤ C_v + μ * E_0 * Real.exp (-μ * s))
    {t : ℝ} (ht : (2 / μ) * Real.log μ < t) :
    ‖I_h.comp (W t) - asympObsSensitivity I_h D_bF μ (v b t) b‖ ≤
      (C_0 + C_F + L_F * C_w + L_Fb * (C_v + E_0)) / μ ^ 2 := by
  have hμ_gt2 : 2 < μ := hμ
  have hμ_pos : 0 < μ := by linarith
  have hμ_gt1 : 1 < μ := by linarith
  have ht_pos : 0 < t := by
    have hlog_pos : 0 < Real.log μ := Real.log_pos hμ_gt1
    have h0 : 0 < (2 / μ) * Real.log μ := by positivity
    linarith
  have ht_nn : 0 ≤ t := ht_pos.le
  have hv_mem : ∀ s : ℝ, 0 ≤ s → v b s ∈ Metric.closedBall (0 : E) R :=
    fun s hs ↦ hball.nudged_mem b hb μ hμ₀ s hs
  set C_ζ : ℝ := C_0 + C_F + L_F * C_w + L_Fb * (C_v + E_0)
  have hLF_nn := htech.L_F_nonneg
  have hCF_nn := htech.C_F_nonneg
  have hLFb_nn := htech.L_Fb_nonneg
  have hCζ_nn : 0 ≤ C_ζ := by
    dsimp [C_ζ]
    positivity
  have hasymp_eq : I_h.comp (W t) - asympObsSensitivity I_h D_bF μ (v b t) b =
      I_h.comp (W t) + μ⁻¹ • D_bF (v b t) b := by
    rw [asympObsSensitivity_def, hobs.obs_comp_eq hproj (hv_mem t ht_nn) hb, one_div, neg_smul,
      sub_neg_eq_add]
  rw [hasymp_eq]
  refine opNorm_le_of_inner_unit (T := I_h.comp (W t) + μ⁻¹ • D_bF (v b t) b)
    (div_nonneg hCζ_nn (sq_nonneg μ)) fun x₀ hx₀ e he ↦ ?_
  set ξ : ℝ → E := fun s ↦ I_h (W s x₀) + μ⁻¹ • D_bF (v b s) b x₀
  set ξ' : ℝ → E := fun s ↦
    -μ • ξ s - I_h (D_vF (v b s) b (W s x₀)) + μ⁻¹ • D_bvF (v b s) b (v' s) x₀
  have hξ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt ξ (ξ' s) s := by
    intro s hs
    have hWx : HasDerivAt (fun τ ↦ W τ x₀)
        (-((D_vF (v b s) b).comp (W s) + D_bF (v b s) b + μ • I_h.comp (W s)) x₀) s :=
      HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt (hW s hs)
    have hIWx : HasDerivAt (fun τ ↦ I_h (W τ x₀))
        (I_h (-((D_vF (v b s) b).comp (W s) + D_bF (v b s) b + μ • I_h.comp (W s)) x₀)) s :=
      I_h.hasFDerivAt.comp_hasDerivAt s hWx
    have hDb : HasDerivAt (fun τ ↦ D_bF (v b τ) b x₀) (D_bvF (v b s) b (v' s) x₀) s :=
      HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt
        (htech.hasDerivAt_D_bF_comp b hb (v b) v' s (hv_mem s hs) (hv'_eq s hs))
    convert hIWx.add (hDb.const_smul μ⁻¹) using 1
    have hobs_eq : I_h (D_bF (v b s) b x₀) = D_bF (v b s) b x₀ :=
      DFunLike.congr_fun (hobs.obs_comp_eq hproj (hv_mem s hs) hb) x₀
    dsimp [ξ, ξ']
    simp only [FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      map_add, map_neg, map_smul, hproj.apply_apply, hobs_eq]
    rw [smul_add, neg_smul, smul_smul, neg_mul, mul_inv_cancel₀ hμ_pos.ne', neg_one_smul]
    abel
  set η : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * ⟪ξ s, e⟫
  set η' : ℝ → ℝ := fun s ↦ Real.exp (μ * s) *
    ⟪-I_h (D_vF (v b s) b (W s x₀)) + μ⁻¹ • D_bvF (v b s) b (v' s) x₀, e⟫
  have hη_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt η (η' s) s := by
    intro s hs
    rw [uIcc_of_le ht_nn] at hs
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * s)) s := by
      convert ((hasDerivAt_id' s).const_mul μ).exp using 1
      ring
    have hinner : HasDerivAt (fun τ : ℝ ↦ ⟪ξ τ, e⟫) ⟪ξ' s, e⟫ s := by
      simpa using HasDerivAt.inner (𝕜 := ℝ) (hξ_deriv s hs.1) (hasDerivAt_const s e)
    convert hexp.mul hinner using 1
    dsimp [η', ξ']
    simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left, RCLike.conj_to_real]
    ring
  have hη_cont : ContinuousOn η (Icc 0 t) := fun s hs ↦
    (hη_deriv s (uIcc_of_le ht_nn ▸ hs)).continuousAt.continuousWithinAt
  set rhs_η : ℝ → ℝ := fun s ↦ ((L_F * C_w + L_Fb * C_v) / μ) * Real.exp (μ * s) + L_Fb * E_0
  have hpt : ∀ s ∈ Icc (0 : ℝ) t, η' s ≤ rhs_η s := by
    intro s hs
    have h1 : ⟪-I_h (D_vF (v b s) b (W s x₀)), e⟫ ≤ L_F * (C_w / μ) := by
      have hcs : |⟪I_h (D_vF (v b s) b (W s x₀)), e⟫| ≤ L_F * (C_w / μ) := by
        calc
          |⟪I_h (D_vF (v b s) b (W s x₀)), e⟫|
            ≤ ‖I_h (D_vF (v b s) b (W s x₀))‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖D_vF (v b s) b (W s x₀)‖ * 1 := by
              rw [he]
              gcongr
              exact hproj.norm_obs_le _
          _ ≤ (‖D_vF (v b s) b‖ * (‖W s‖ * ‖x₀‖)) * 1 := by
              gcongr
              exact (D_vF (v b s) b).le_opNorm _ |>.trans
                (mul_le_mul_of_nonneg_left ((W s).le_opNorm _) (norm_nonneg _))
          _ ≤ (L_F * ((C_w / μ) * 1)) * 1 := by
              gcongr
              · exact htech.opNorm_D_vF_le _ (hv_mem s hs.1) b hb
              · exact hW_bound s hs.1
          _ = L_F * (C_w / μ) := by ring
      rw [inner_neg_left]
      linarith [neg_abs_le ⟪I_h (D_vF (v b s) b (W s x₀)), e⟫]
    have h2 : ⟪μ⁻¹ • D_bvF (v b s) b (v' s) x₀, e⟫ ≤
        μ⁻¹ * (L_Fb * (C_v + μ * E_0 * Real.exp (-μ * s))) := by
      have hμinv_nn : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ_pos.le
      calc
        ⟪μ⁻¹ • D_bvF (v b s) b (v' s) x₀, e⟫
          ≤ ‖μ⁻¹ • D_bvF (v b s) b (v' s) x₀‖ * ‖e‖ := real_inner_le_norm _ _
        _ ≤ (μ⁻¹ * ((‖D_bvF (v b s) b‖ * ‖v' s‖) * ‖x₀‖)) * 1 := by
            rw [he, norm_smul, Real.norm_of_nonneg hμinv_nn]
            gcongr
            exact (D_bvF (v b s) b (v' s)).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right ((D_bvF (v b s) b).le_opNorm _) (norm_nonneg _))
        _ ≤ (μ⁻¹ * ((L_Fb * (C_v + μ * E_0 * Real.exp (-μ * s))) * 1)) * 1 := by
            gcongr
            · exact htech.opNorm_D_bvF_le _ (hv_mem s hs.1) b hb
            · exact hv'_bound s hs.1
        _ = μ⁻¹ * (L_Fb * (C_v + μ * E_0 * Real.exp (-μ * s))) := by ring
    have hexp_prod : Real.exp (μ * s) * (μ⁻¹ * (L_Fb * (μ * E_0 * Real.exp (-μ * s)))) =
        L_Fb * E_0 := by
      have h1e : Real.exp (μ * s) * Real.exp (-μ * s) = 1 := by
        rw [← Real.exp_add]
        have : μ * s + -μ * s = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        Real.exp (μ * s) * (μ⁻¹ * (L_Fb * (μ * E_0 * Real.exp (-μ * s))))
          = (μ * μ⁻¹) * (L_Fb * E_0) * (Real.exp (μ * s) * Real.exp (-μ * s)) := by ring
        _ = 1 * (L_Fb * E_0) * 1 := by rw [mul_inv_cancel₀ hμ_pos.ne', h1e]
        _ = L_Fb * E_0 := by ring
    have hexp_nn : 0 ≤ Real.exp (μ * s) := (Real.exp_pos _).le
    dsimp [η', rhs_η]
    rw [inner_add_left]
    have hsum_in : ⟪-I_h (D_vF (v b s) b (W s x₀)), e⟫ +
        ⟪μ⁻¹ • D_bvF (v b s) b (v' s) x₀, e⟫ ≤
        (L_F * C_w + L_Fb * C_v) / μ + μ⁻¹ * (L_Fb * (μ * E_0 * Real.exp (-μ * s))) := by
      have : L_F * (C_w / μ) + μ⁻¹ * (L_Fb * C_v) = (L_F * C_w + L_Fb * C_v) / μ := by
        field_simp [hμ_pos.ne']
      linarith
    calc
      Real.exp (μ * s) *
          (⟪-I_h (D_vF (v b s) b (W s x₀)), e⟫ + ⟪μ⁻¹ • D_bvF (v b s) b (v' s) x₀, e⟫)
        ≤ Real.exp (μ * s) *
            ((L_F * C_w + L_Fb * C_v) / μ + μ⁻¹ * (L_Fb * (μ * E_0 * Real.exp (-μ * s)))) :=
          mul_le_mul_of_nonneg_left hsum_in hexp_nn
      _ = ((L_F * C_w + L_Fb * C_v) / μ) * Real.exp (μ * s) +
            Real.exp (μ * s) * (μ⁻¹ * (L_Fb * (μ * E_0 * Real.exp (-μ * s)))) := by ring
      _ = ((L_F * C_w + L_Fb * C_v) / μ) * Real.exp (μ * s) + L_Fb * E_0 := by rw [hexp_prod]
  have hrhs_cont : Continuous rhs_η :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      continuous_const
  have hrhs_int : IntervalIntegrable rhs_η volume 0 t := hrhs_cont.intervalIntegrable 0 t
  have hint_mono : η t - η 0 ≤ ∫ s in (0 : ℝ)..t, rhs_η s :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht_nn hη_cont
      (fun s hs ↦ (hη_deriv s (uIcc_of_le ht_nn ▸ Ico_subset_Icc_self hs)).hasDerivWithinAt)
      hrhs_cont.continuousOn.integrableOn_Icc (fun s hs ↦ hpt s (Ico_subset_Icc_self hs))
  have hint_rhs : ∫ s in (0 : ℝ)..t, rhs_η s =
      ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (Real.exp (μ * t) - 1) + L_Fb * E_0 * t := by
    set G_anti : ℝ → ℝ := fun s ↦
      ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * Real.exp (μ * s) + L_Fb * E_0 * s
    have hG_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt G_anti (rhs_η s) s := by
      intro s _
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (μ * τ)) (μ * Real.exp (μ * s)) s := by
        convert ((hasDerivAt_id' s).const_mul μ).exp using 1
        ring
      have hlin : HasDerivAt (fun τ : ℝ ↦ L_Fb * E_0 * τ) (L_Fb * E_0) s := by
        simpa using (hasDerivAt_id' s).const_mul (L_Fb * E_0)
      convert (hexp.const_mul ((L_F * C_w + L_Fb * C_v) / μ ^ 2)).add hlin using 1
      dsimp [rhs_η]
      field_simp [hμ_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hrhs_int]
    dsimp [G_anti]
    simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
    ring
  rw [hint_rhs] at hint_mono
  have hξ0 : ⟪ξ 0, e⟫ ≤ (C_0 + C_F) / μ := by
    have h1 : ⟪I_h (W 0 x₀), e⟫ ≤ C_0 / μ := by
      calc
        ⟪I_h (W 0 x₀), e⟫ ≤ ‖I_h (W 0 x₀)‖ * ‖e‖ := real_inner_le_norm _ _
        _ ≤ ‖W 0 x₀‖ * 1 := by
            rw [he]
            gcongr
            exact hproj.norm_obs_le _
        _ ≤ (‖W 0‖ * ‖x₀‖) * 1 := by
            gcongr
            exact (W 0).le_opNorm _
        _ ≤ ((C_0 / μ) * 1) * 1 := by gcongr
        _ = C_0 / μ := by ring
    have h2 : ⟪μ⁻¹ • D_bF (v b 0) b x₀, e⟫ ≤ C_F / μ := by
      have hμinv_nn : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ_pos.le
      calc
        ⟪μ⁻¹ • D_bF (v b 0) b x₀, e⟫
          ≤ ‖μ⁻¹ • D_bF (v b 0) b x₀‖ * ‖e‖ := real_inner_le_norm _ _
        _ ≤ (μ⁻¹ * (‖D_bF (v b 0) b‖ * ‖x₀‖)) * 1 := by
            rw [he, norm_smul, Real.norm_of_nonneg hμinv_nn]
            gcongr
            exact (D_bF (v b 0) b).le_opNorm _
        _ ≤ (μ⁻¹ * (C_F * 1)) * 1 := by
            gcongr
            exact htech.opNorm_D_bF_le _ (hv_mem 0 le_rfl) b hb
        _ = C_F / μ := by field_simp [hμ_pos.ne']
    dsimp [ξ]
    rw [inner_add_left]
    linarith [show C_0 / μ + C_F / μ = (C_0 + C_F) / μ by ring]
  have hη_t : Real.exp (μ * t) * ⟪ξ t, e⟫ ≤
      (C_0 + C_F) / μ + ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (Real.exp (μ * t) - 1) +
        L_Fb * E_0 * t := by
    dsimp [η] at hint_mono
    simp only [mul_zero, Real.exp_zero, one_mul] at hint_mono
    linarith
  have hexp_neg_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hη_t hexp_neg_pos.le
  have hexp_cancel : Real.exp (-μ * t) * (Real.exp (μ * t) * ⟪ξ t, e⟫) = ⟪ξ t, e⟫ := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -μ * t + μ * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hexp_1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
    rw [← Real.exp_add]
    have : -μ * t + μ * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hξt_le : ⟪ξ t, e⟫ ≤
      ((C_0 + C_F) / μ) * Real.exp (-μ * t) +
        (L_F * C_w + L_Fb * C_v) / μ ^ 2 +
        (L_Fb * E_0) * (t * Real.exp (-μ * t)) := by
    have hexp_nn : 0 ≤ Real.exp (-μ * t) := hexp_neg_pos.le
    have hcoeff_nn : 0 ≤ (L_F * C_w + L_Fb * C_v) / μ ^ 2 := by positivity
    calc
      ⟪ξ t, e⟫ = Real.exp (-μ * t) * (Real.exp (μ * t) * ⟪ξ t, e⟫) := hexp_cancel.symm
      _ ≤ Real.exp (-μ * t) *
            ((C_0 + C_F) / μ + ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (Real.exp (μ * t) - 1) +
              L_Fb * E_0 * t) := hmul
      _ = ((C_0 + C_F) / μ) * Real.exp (-μ * t) +
            ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (1 - Real.exp (-μ * t)) +
            (L_Fb * E_0) * (t * Real.exp (-μ * t)) := by
          have : Real.exp (-μ * t) * (Real.exp (μ * t) - 1) = 1 - Real.exp (-μ * t) := by
            linarith [show Real.exp (-μ * t) * (Real.exp (μ * t) - 1) =
              Real.exp (-μ * t) * Real.exp (μ * t) - Real.exp (-μ * t) by ring]
          calc
            Real.exp (-μ * t) *
                ((C_0 + C_F) / μ + ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (Real.exp (μ * t) - 1) +
                  L_Fb * E_0 * t)
              = ((C_0 + C_F) / μ) * Real.exp (-μ * t) +
                  ((L_F * C_w + L_Fb * C_v) / μ ^ 2) *
                    (Real.exp (-μ * t) * (Real.exp (μ * t) - 1)) +
                  (L_Fb * E_0) * (t * Real.exp (-μ * t)) := by ring
            _ = ((C_0 + C_F) / μ) * Real.exp (-μ * t) +
                  ((L_F * C_w + L_Fb * C_v) / μ ^ 2) * (1 - Real.exp (-μ * t)) +
                  (L_Fb * E_0) * (t * Real.exp (-μ * t)) := by rw [this]
      _ ≤ ((C_0 + C_F) / μ) * Real.exp (-μ * t) +
            (L_F * C_w + L_Fb * C_v) / μ ^ 2 +
            (L_Fb * E_0) * (t * Real.exp (-μ * t)) := by nlinarith
  have hdec1 : Real.exp (-μ * t) ≤ 1 / μ ^ 2 := exp_neg_mul_le_inv_sq hμ_gt2 ht.le
  have hdec2 : t * Real.exp (-μ * t) ≤ 1 / μ ^ 2 := mul_exp_neg_mul_le_inv_sq hμ_gt2 ht.le
  have hinv_le1 : 1 / μ ≤ 1 := (div_le_one hμ_pos).2 hμ_gt1.le
  have htermA : ((C_0 + C_F) / μ) * Real.exp (-μ * t) ≤ (C_0 + C_F) / μ ^ 2 := by
    have hnn : 0 ≤ (C_0 + C_F) / μ := by positivity
    calc
      ((C_0 + C_F) / μ) * Real.exp (-μ * t)
        ≤ ((C_0 + C_F) / μ) * (1 / μ ^ 2) := mul_le_mul_of_nonneg_left hdec1 hnn
      _ = (1 / μ) * ((C_0 + C_F) / μ ^ 2) := by ring
      _ ≤ 1 * ((C_0 + C_F) / μ ^ 2) := by gcongr
      _ = (C_0 + C_F) / μ ^ 2 := one_mul _
  have htermB : (L_Fb * E_0) * (t * Real.exp (-μ * t)) ≤ (L_Fb * E_0) / μ ^ 2 := by
    have hnn : 0 ≤ L_Fb * E_0 := by positivity
    calc
      (L_Fb * E_0) * (t * Real.exp (-μ * t))
        ≤ (L_Fb * E_0) * (1 / μ ^ 2) := mul_le_mul_of_nonneg_left hdec2 hnn
      _ = (L_Fb * E_0) / μ ^ 2 := by ring
  have htotal : (C_0 + C_F) / μ ^ 2 + (L_F * C_w + L_Fb * C_v) / μ ^ 2 +
      (L_Fb * E_0) / μ ^ 2 = C_ζ / μ ^ 2 := by
    dsimp [C_ζ]
    ring
  exact hξt_le.trans (by linarith)

/-- **Theorem 4.3 (`thm:asymptotic_sensitivity`) — `O(1 / μ²)` asymptotic sensitivity accuracy**:
for `μ ≥ μ₀`, `μ > 2`, and `t > (2 / μ) ln μ` under Assumptions 2.1–2.5 and `‖W(0)‖ ≤ C_0 / μ`,
the observable sensitivity `I_h W(t)` differs from
`asympObsSensitivity I_h D_bF μ (v(b, t)) b = -(1 / μ) I_h D_b F(v(b, t); b)` by at most
`C_ζ / μ²`, with explicit `μ`-independent constant
`C_ζ = C_0 + C_F + L_F C_w + L_Fb (C_v + E_0)`. -/
theorem opNorm_obs_sensitivity_sub_asymp_le
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax C_0 : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a b : Θ} {μ : ℝ}
    {Φ : ℝ → ℝ → E →L[ℝ] E} {W : ℝ → Θ →L[ℝ] E}
    (ha : a ∈ B) (hb : b ∈ B) (hμ₀ : μ₀ ≤ μ) (hμ : 2 < μ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hobs : IsObservableParam D_bF J_h (Metric.closedBall (0 : E) R) B)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax)
    (hΦ : IsStateTransitionOp D_vF I_h μ (v b) b Φ)
    (hW : IsSensitivitySolution D_vF D_bF I_h μ (v b) b W)
    (hC0 : 0 ≤ C_0) (hW0 : ‖W 0‖ ≤ C_0 / μ)
    {t : ℝ} (ht : (2 / μ) * Real.log μ < t) :
    let C_φ : ℝ := Real.sqrt (lamMax / lamMin)
    let γ_φ : ℝ := α / (2 * lamMax)
    let M_F : ℝ := ‖F 0 b‖ + L_F * R
    let E_0 : ℝ := ‖I_h (v b 0 - u 0)‖
    let C_v : ℝ := M_F + L_F * (2 * R) + C_F * ‖b - a‖
    let C_w : ℝ := C_φ * C_0 + (1 + C_φ) * C_F +
      C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ
    let C_ζ : ℝ := C_0 + C_F + L_F * C_w + L_Fb * (C_v + E_0)
    0 ≤ C_ζ ∧
      ‖I_h.comp (W t) - asympObsSensitivity I_h D_bF μ (v b t) b‖ ≤ C_ζ / μ ^ 2 := by
  intro C_φ γ_φ M_F E_0 C_v C_w C_ζ
  have hμ_pos : 0 < μ := by linarith
  let v' : ℝ → E := fun s ↦ -F (v b s) b - μ • I_h (v b s - u s)
  have hv'_eq : ∀ s : ℝ, 0 ≤ s → HasDerivAt (v b) (v' s) s := hv_sol
  have hz_bound : ∀ s : ℝ, 0 ≤ s → ‖v b s - u s‖ ≤ 2 * R := fun s hs ↦ by
    have hv_mem : ‖v b s‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball.nudged_mem b hb μ hμ₀ s hs
    have hu_mem : ‖u s‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball.drive_mem s hs
    calc
      ‖v b s - u s‖ ≤ ‖v b s‖ + ‖u s‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hv_mem hu_mem
      _ = 2 * R := by ring
  have hMF : ∀ s : ℝ, 0 ≤ s → ‖F (v b s) b‖ ≤ M_F :=
    fun s hs ↦ norm_F_le_of_absorbingBall hb hμ₀ hball htech hs
  have hv'_bound : ∀ s : ℝ, 0 ≤ s → ‖v' s‖ ≤ C_v + μ * E_0 * Real.exp (-μ * s) :=
    fun s hs ↦ norm_deriv_nudged_le ha hb hμ_pos hμ₀ hproj hu_sol hv_sol hv'_eq
      hball htech hz_bound hMF hs
  have ⟨hCw_nn, hW_bound⟩ :=
    opNorm_sensitivity_le ha hb hμ_pos hμ₀ hproj hobs hu_sol hv_sol hball htech hdiss hΦ hW hC0 hW0
  have hLF_nn := htech.L_F_nonneg
  have hCF_nn := htech.C_F_nonneg
  have hLFb_nn := htech.L_Fb_nonneg
  have hR_nn := hball.radius_pos.le
  have hCv_nn : 0 ≤ C_v := by
    dsimp [C_v, M_F]
    positivity
  have hCζ_nn : 0 ≤ C_ζ := by
    dsimp [C_ζ]
    positivity
  refine ⟨hCζ_nn, opNorm_obs_sensitivity_sub_asymp_le_of_bounds hb hμ₀ hμ hproj hobs hv'_eq
    hball htech hW hC0 hCv_nn (norm_nonneg _) hCw_nn hW0 hW_bound hv'_bound ht⟩

end SensitivityBound

end Papers.arxiv_2610_02686
