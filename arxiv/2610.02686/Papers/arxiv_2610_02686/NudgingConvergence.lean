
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

public import Papers.arxiv_2610_02686.Assumptions
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of Nudging and Decay of the Linearized State Transition Operator

Proves the nonlinear state-synchronization error estimate up to parameter mismatch
`O(‖b - a‖²)` and the uniform exponential decay of the linearized state transition operator
`Φ(t, s)` from Section 3 of Newey and Whitehead (`arXiv:2610.02686`).

## Main declarations

- `gronwall_decay_of_deriv_le`: differential Grönwall exponential decay inequality with constant
  inhomogeneous forcing.
- `hasDerivAt_inner_selfAdjoint_apply_self`: derivative of the weighted quadratic energy
  `t ↦ ⟪P (z t), z t⟫` for a self-adjoint operator `P`.
- `norm_sub_sq_le_exp_add_param_sq`: uniform-in-time error bound
  `‖v(b, t) - u(t)‖² ≤ C₁ ‖v(b, 0) - u(0)‖² e^{-γ t} + (C₂ / γ²) ‖b - a‖²` for `μ ≥ μ₀`.
- `norm_sub_sq_le_exp_of_eq_param`: exact exponential synchronization when `b = a`.
- `IsStateTransitionOp`, `opNorm_transitionOp_le`: definition of the linearized state
  transition operator `Φ(t, s)` and uniform `μ`-independent exponential operator-norm decay
  `‖Φ(t, s)‖ ≤ C_φ e^{-γ_φ (t - s)}`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.02686`, Section 3):
- Lemma 3.1 (`lem:bounded_error`): `norm_sub_sq_le_exp_add_param_sq`,
  `norm_sub_sq_le_exp_of_eq_param`.
- Linearized system and state transition operator (`eq:linearized`, `eq:transitionMatrix`):
  `IsStateTransitionOp`.
- Section 3 unlabelled theorem (`main.tex` line 536): `opNorm_transitionOp_le`.

## Formalization Notes

- In `main.tex` (proof of Lemma 3.1, line 499), the bound `‖z(0)‖_P² ≤ λ_max(P) ‖z(0)‖²` omits
  the factor `λ_max(P)` when passing to `C₁ = 1 / λ_min(P)`; `norm_sub_sq_le_exp_add_param_sq`
  and `norm_sub_sq_le_exp_of_eq_param` restore the required factor `C₁ = lamMax / lamMin`.
- `norm_sub_sq_le_exp_add_param_sq` assumes `μ₀ ≤ μ` (matching Assumption 2.5) rather than
  strict `μ > μ₀` in `main.tex` line 401.
-/

public section

namespace Papers.arxiv_2610_02686

open scoped RealInnerProductSpace
open Set MeasureTheory

section EnergyAndGronwall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Derivative of the quadratic energy `t ↦ ⟪P (z t), z t⟫` along a differentiable trajectory
`z : ℝ → E` when `P : E →L[ℝ] E` is self-adjoint. -/
theorem hasDerivAt_inner_selfAdjoint_apply_self {P : E →L[ℝ] E} (hP : IsSelfAdjoint P)
    {z z' : ℝ → E} {t : ℝ} (hz : HasDerivAt z (z' t) t) :
    HasDerivAt (fun s ↦ ⟪P (z s), z s⟫) (2 * ⟪P (z' t), z t⟫) t := by
  have hPz : HasDerivAt (fun s ↦ P (z s)) (P (z' t)) t :=
    P.hasFDerivAt.comp_hasDerivAt t hz
  have hinner : HasDerivAt (fun s ↦ ⟪P (z s), z s⟫)
      (⟪P (z t), z' t⟫ + ⟪P (z' t), z t⟫) t :=
    HasDerivAt.inner (𝕜 := ℝ) hPz hz
  have hsym : ⟪P (z t), z' t⟫ = ⟪P (z' t), z t⟫ := by
    have h1 : ⟪P (z t), z' t⟫ = ⟪z t, P (z' t)⟫ := hP.isSymmetric (z t) (z' t)
    rw [h1, real_inner_comm]
  convert hinner using 1
  rw [hsym]
  ring

/-- Differential Grönwall decay bound: if `g : ℝ → ℝ` is continuous on `[t₀, ∞)`, has derivative
`g' t ≤ -γ * g t + S` for all `t ≥ t₀` with `γ > 0`, then for every `t ≥ t₀`,
`g t ≤ g t₀ * Real.exp (-γ * (t - t₀)) + (S / γ) * (1 - Real.exp (-γ * (t - t₀)))`. -/
theorem gronwall_decay_of_deriv_le {g g' : ℝ → ℝ} {t₀ γ S : ℝ} (hγ : 0 < γ)
    (hg_cont : ContinuousOn g (Ici t₀))
    (hg_deriv : ∀ t : ℝ, t₀ ≤ t → HasDerivAt g (g' t) t)
    (hg_ineq : ∀ t : ℝ, t₀ ≤ t → g' t ≤ -γ * g t + S)
    {t : ℝ} (ht : t₀ ≤ t) :
    g t ≤ g t₀ * Real.exp (-γ * (t - t₀)) + (S / γ) * (1 - Real.exp (-γ * (t - t₀))) := by
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (hf := hg_cont.mono Icc_subset_Ici_self)
    (hf' := fun x hx _ hr ↦ (hg_deriv x hx.1).hasDerivWithinAt.liminf_right_slope_le hr)
    (ha := le_rfl)
    (bound := fun x hx ↦ hg_ineq x hx.1)
    t ⟨ht, le_rfl⟩
  have hKne : (-γ : ℝ) ≠ 0 := neg_ne_zero.2 hγ.ne'
  rw [gronwallBound_of_K_ne_0 hKne] at hbound
  convert hbound using 1
  have hγne : γ ≠ 0 := hγ.ne'
  field_simp
  ring

end EnergyAndGronwall

section NudgingConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Uniform nonlinear nudging error bound**: under the standing assumptions and `μ ≥ μ₀`,
the state discrepancy `z(t) = v(b, t) - u(t)` satisfies
`‖z(t)‖² ≤ C₁ ‖z(0)‖² e^{-γ t} + (C₂ / γ²) ‖b - a‖²` for all `t ≥ 0`, with explicit positive
constants `γ = α / (2 lamMax)`, `C₁ = lamMax / lamMin`, and `C₂ = C_F² lamMax / lamMin`. -/
theorem norm_sub_sq_le_exp_add_param_sq
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a b : Θ} {μ : ℝ}
    (ha : a ∈ B) (hb : b ∈ B) (hμ : μ₀ ≤ μ)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax) :
    let γ : ℝ := α / (2 * lamMax)
    let C₁ : ℝ := lamMax / lamMin
    let C₂ : ℝ := C_F ^ 2 * lamMax / lamMin
    0 < γ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖v b t - u t‖ ^ 2 ≤
          C₁ * ‖v b 0 - u 0‖ ^ 2 * Real.exp (-γ * t) + (C₂ / γ ^ 2) * ‖b - a‖ ^ 2 := by
  intro γ C₁ C₂
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hdiss.lamMin_pos hdiss.lamMin_le_lamMax
  have hγ_pos : 0 < γ := div_pos hdiss.alpha_pos (mul_pos two_pos hlamMax_pos)
  have hC₁_pos : 0 < C₁ := div_pos hlamMax_pos hdiss.lamMin_pos
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp [C₂]
    have := hdiss.lamMin_pos.le
    positivity
  refine ⟨hγ_pos, hC₁_pos, hC₂_nonneg, fun t ht ↦ ?_⟩
  set z : ℝ → E := fun s ↦ v b s - u s
  set z' : ℝ → E := fun s ↦ (-F (v b s) b - μ • I_h (z s)) - (-F (u s) a)
  have hz_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt z (z' s) s := fun s hs ↦
    (hv_sol s hs).sub (hu_sol s hs)
  have hz_cont : ContinuousOn z (Ici 0) :=
    fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun s ↦ ⟪P (z s), z s⟫
  set g' : ℝ → ℝ := fun s ↦ 2 * ⟪P (z' s), z s⟫
  have hg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (g' s) s := fun s hs ↦
    hasDerivAt_inner_selfAdjoint_apply_self hdiss.selfAdjoint_P (hz_deriv s hs)
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuous_inner.comp_continuousOn ((P.continuous.comp_continuousOn hz_cont).prodMk hz_cont)
  -- Establish the differential inequality `g' s ≤ -γ * g s + (C_b / γ) * ‖b - a‖²` for `s ≥ 0`.
  set C_b : ℝ := C_F ^ 2 * lamMax
  have hg_ineq : ∀ s : ℝ, 0 ≤ s → g' s ≤ -γ * g s + (C_b / γ) * ‖b - a‖ ^ 2 := by
    intro s hs
    have hu_mem : u s ∈ Metric.closedBall (0 : E) R := hball.drive_mem s hs
    -- Fundamental theorem of calculus along the segment `θ ↦ u s + θ • z s`.
    set φ : ℝ → ℝ := fun θ ↦ ⟪P (F (u s + θ • z s) b), z s⟫
    set φ' : ℝ → ℝ := fun θ ↦ ⟪P (D_vF (u s + θ • z s) b (z s)), z s⟫
    have hφ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := by
      intro θ hθ
      rw [uIcc_of_le zero_le_one] at hθ
      have hw_mem : u s + θ • z s ∈ Metric.closedBall (0 : E) R :=
        hball.segment_mem hb hμ hs hθ
      have hline : HasDerivAt (fun τ : ℝ ↦ u s + τ • z s) (z s) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (z s)).const_add (u s)
      have hF : HasDerivAt (fun τ : ℝ ↦ F (u s + τ • z s) b)
          (D_vF (u s + θ • z s) b (z s)) θ := by
        simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt θ
          (htech.hasFDerivAt_state (u s + θ • z s) hw_mem b hb) hline
      have hPF : HasDerivAt (fun τ : ℝ ↦ P (F (u s + τ • z s) b))
          (P (D_vF (u s + θ • z s) b (z s))) θ :=
        P.hasFDerivAt.comp_hasDerivAt θ hF
      have hlin_inner : HasDerivAt (fun τ : ℝ ↦ ⟪z s, P (F (u s + τ • z s) b)⟫)
          ⟪z s, P (D_vF (u s + θ • z s) b (z s))⟫ θ :=
        (innerSL ℝ (z s)).hasFDerivAt.comp_hasDerivAt θ hPF
      simpa only [φ, φ', real_inner_comm] using hlin_inner
    have hφ'_int : IntervalIntegrable φ' volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hseg_cont : ContinuousOn (fun θ : ℝ ↦ u s + θ • z s) (Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hmaps : MapsTo (fun θ : ℝ ↦ u s + θ • z s) (Icc 0 1) (Metric.closedBall (0 : E) R) :=
        fun θ hθ ↦ hball.segment_mem hb hμ hs hθ
      have hDvF_cont : ContinuousOn (fun θ : ℝ ↦ D_vF (u s + θ • z s) b) (Icc 0 1) :=
        (htech.continuousOn_D_vF b hb).comp hseg_cont hmaps
      have happly_cont : ContinuousOn (fun θ : ℝ ↦ D_vF (u s + θ • z s) b (z s)) (Icc 0 1) :=
        (ContinuousLinearMap.apply ℝ E (z s)).continuous.comp_continuousOn hDvF_cont
      have hP_cont : ContinuousOn (fun θ : ℝ ↦ P (D_vF (u s + θ • z s) b (z s))) (Icc 0 1) :=
        P.continuous.comp_continuousOn happly_cont
      exact continuous_inner.comp_continuousOn (hP_cont.prodMk continuousOn_const)
    have hftc : ∫ θ in (0 : ℝ)..1, φ' θ = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_int
    have hφ10 : φ 1 - φ 0 = ⟪P (F (v b s) b - F (u s) b), z s⟫ := by
      have h1 : u s + (1 : ℝ) • z s = v b s := by
        dsimp [z]
        module
      have h0 : u s + (0 : ℝ) • z s = u s := by simp
      simp only [φ, h1, h0, map_sub, inner_sub_left]
    -- Apply Jacobian dissipation pointwise along the segment `u s + θ • z s`.
    have hseg_diss : (α / 2) * ‖z s‖ ^ 2 ≤
        ⟪P (F (v b s) b - F (u s) b), z s⟫ + μ * ⟪P (I_h (z s)), z s⟫ := by
      have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
          (α / 2) * ‖z s‖ ^ 2 - μ * ⟪P (I_h (z s)), z s⟫ ≤ φ' θ := by
        intro θ hθ
        have hw_mem : u s + θ • z s ∈ Metric.closedBall (0 : E) R :=
          hball.segment_mem hb hμ hs hθ
        have hd := hdiss.dissipative μ hμ _ hw_mem b hb (z s)
        have hlin : P ((D_vF (u s + θ • z s) b + μ • I_h) (z s)) =
            P (D_vF (u s + θ • z s) b (z s)) + μ • P (I_h (z s)) := by
          rw [FunLike.coe_add, Pi.add_apply, map_add, FunLike.coe_smul, Pi.smul_apply, map_smul]
        rw [hlin, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hd
        dsimp [φ']
        linarith
      have hint_mono := intervalIntegral.integral_mono_on zero_le_one
        intervalIntegrable_const hφ'_int hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hftc, hφ10] at hint_mono
      linarith
    -- Parameter mismatch bound using weighted Cauchy–Schwarz.
    have hparam_bound : -⟪P (F (u s) b - F (u s) a), z s⟫ ≤
        C_F * Real.sqrt lamMax * ‖b - a‖ * Real.sqrt (g s) := by
      have hcs := hdiss.inner_P_le (F (u s) a - F (u s) b) (z s)
      have hsub : -(F (u s) b - F (u s) a) = F (u s) a - F (u s) b := by abel
      have hlip : ‖F (u s) a - F (u s) b‖ ≤ C_F * ‖b - a‖ := by
        rw [norm_sub_rev]
        exact htech.lipschitz_param (u s) hu_mem a ha b hb
      have hsqrt_nn : 0 ≤ Real.sqrt (g s) := Real.sqrt_nonneg _
      have hlam_nn : 0 ≤ Real.sqrt lamMax := Real.sqrt_nonneg _
      calc
        -⟪P (F (u s) b - F (u s) a), z s⟫
          = ⟪P (F (u s) a - F (u s) b), z s⟫ := by rw [← hsub, map_neg, inner_neg_left]
        _ ≤ Real.sqrt lamMax * ‖F (u s) a - F (u s) b‖ * Real.sqrt (g s) := hcs
        _ ≤ Real.sqrt lamMax * (C_F * ‖b - a‖) * Real.sqrt (g s) := by gcongr
        _ = C_F * Real.sqrt lamMax * ‖b - a‖ * Real.sqrt (g s) := by ring
    -- Combine dissipation, norm equivalence, and Young's inequality.
    have hhalf_g' : (1 / 2 : ℝ) * g' s =
        -μ * ⟪P (I_h (z s)), z s⟫ - ⟪P (F (v b s) b - F (u s) b), z s⟫ -
          ⟪P (F (u s) b - F (u s) a), z s⟫ := by
      have hz'_eq : z' s =
          -(μ • I_h (z s)) - (F (v b s) b - F (u s) b) - (F (u s) b - F (u s) a) := by
        dsimp [z']
        abel
      dsimp [g']
      rw [hz'_eq, map_sub, map_sub, map_neg, map_smul, inner_sub_left, inner_sub_left,
        inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      ring
    have hnorm_equiv : γ * g s ≤ (α / 2) * ‖z s‖ ^ 2 := by
      have hup : g s ≤ lamMax * ‖z s‖ ^ 2 := hdiss.upper_bound_P (z s)
      have hα_pos : 0 < α := hdiss.alpha_pos
      dsimp [γ]
      calc
        (α / (2 * lamMax)) * g s
          ≤ (α / (2 * lamMax)) * (lamMax * ‖z s‖ ^ 2) := by gcongr
        _ = (α / 2) * ‖z s‖ ^ 2 := by
            have hne : lamMax ≠ 0 := hlamMax_pos.ne'
            field_simp
    have hyoung : C_F * Real.sqrt lamMax * ‖b - a‖ * Real.sqrt (g s) ≤
        (γ / 2) * g s + (C_b / (2 * γ)) * ‖b - a‖ ^ 2 := by
      have hgs_nn : 0 ≤ g s := hdiss.inner_P_self_nonneg (z s)
      have hsq : 0 ≤ (α * Real.sqrt (g s) - 2 * lamMax * C_F * Real.sqrt lamMax * ‖b - a‖) ^ 2 :=
        sq_nonneg _
      have hdiv : 0 ≤ (α * Real.sqrt (g s) -
          2 * lamMax * C_F * Real.sqrt lamMax * ‖b - a‖) ^ 2 / (4 * α * lamMax) := by
        have hα := hdiss.alpha_pos
        positivity
      have hid : (γ / 2) * g s + (C_b / (2 * γ)) * ‖b - a‖ ^ 2 -
          C_F * Real.sqrt lamMax * ‖b - a‖ * Real.sqrt (g s) =
          (α * Real.sqrt (g s) - 2 * lamMax * C_F * Real.sqrt lamMax * ‖b - a‖) ^ 2 /
            (4 * α * lamMax) := by
        dsimp [γ, C_b]
        have hαne : α ≠ 0 := hdiss.alpha_pos.ne'
        have hlne : lamMax ≠ 0 := hlamMax_pos.ne'
        set sg := Real.sqrt (g s)
        set sl := Real.sqrt lamMax
        have hsq_g : g s = sg ^ 2 := (Real.sq_sqrt hgs_nn).symm
        have hsq_l : lamMax = sl ^ 2 := (Real.sq_sqrt hlamMax_pos.le).symm
        rw [hsq_g, hsq_l]
        field_simp
        ring
      linarith
    have htwo : 2 * ((C_b / (2 * γ)) * ‖b - a‖ ^ 2) = (C_b / γ) * ‖b - a‖ ^ 2 := by ring
    linarith
  -- Apply Grönwall's decay inequality and convert `g t = ⟪P (z t), z t⟫` back to `‖z t‖²`.
  have hgron := gronwall_decay_of_deriv_le hγ_pos hg_cont hg_deriv hg_ineq ht
  rw [sub_zero] at hgron
  have h1m_le : 1 - Real.exp (-γ * t) ≤ 1 := by
    linarith [Real.exp_pos (-γ * t)]
  have hS_nn : 0 ≤ (C_b / γ) * ‖b - a‖ ^ 2 / γ := by
    have : 0 ≤ C_b := by dsimp [C_b]; positivity [hlamMax_pos.le]
    positivity [hγ_pos.le]
  have hg_t : g t ≤ g 0 * Real.exp (-γ * t) + ((C_b / γ) * ‖b - a‖ ^ 2 / γ) := by
    nlinarith
  have hg0 : g 0 ≤ lamMax * ‖z 0‖ ^ 2 := hdiss.upper_bound_P (z 0)
  have hgt_low : lamMin * ‖z t‖ ^ 2 ≤ g t := hdiss.lower_bound_P (z t)
  have hlamMin_nn : 0 ≤ lamMin := hdiss.lamMin_pos.le
  have hlamMin_ne : lamMin ≠ 0 := hdiss.lamMin_pos.ne'
  have hdiv_le : ‖z t‖ ^ 2 ≤ g t / lamMin := (le_div_iff₀ hdiss.lamMin_pos).2 (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
  calc
    ‖v b t - u t‖ ^ 2 = ‖z t‖ ^ 2 := rfl
    _ ≤ g t / lamMin := hdiv_le
    _ ≤ (g 0 * Real.exp (-γ * t) + ((C_b / γ) * ‖b - a‖ ^ 2 / γ)) / lamMin := by gcongr
    _ ≤ (lamMax * ‖z 0‖ ^ 2 * Real.exp (-γ * t) + ((C_b / γ) * ‖b - a‖ ^ 2 / γ)) / lamMin := by
        gcongr
    _ = C₁ * ‖v b 0 - u 0‖ ^ 2 * Real.exp (-γ * t) + (C₂ / γ ^ 2) * ‖b - a‖ ^ 2 := by
        dsimp [C₁, C₂, C_b, z]
        field_simp

/-- **Exact synchronization for matching parameters (`b = a`)**: when the model parameter equals
the true reference parameter, `‖v(a, t) - u(t)‖² ≤ (lamMax / lamMin) ‖v(a, 0) - u(0)‖² e^{-γ t}`. -/
theorem norm_sub_sq_le_exp_of_eq_param
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a : Θ} {μ : ℝ}
    (ha : a ∈ B) (hμ : μ₀ ≤ μ)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u a (v a))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖v a t - u t‖ ^ 2 ≤
      (lamMax / lamMin) * ‖v a 0 - u 0‖ ^ 2 * Real.exp (-(α / (2 * lamMax)) * t) := by
  have ⟨_, _, _, hbound⟩ :=
    norm_sub_sq_le_exp_add_param_sq ha ha hμ hu_sol hv_sol hball htech hdiss
  simpa using hbound t ht

end NudgingConvergence

section TransitionOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Linearized state transition operator**: a two-parameter family `Φ : ℝ → ℝ → E →L[ℝ] E`
solving the forward linearized system `∂_t Φ(t, s) + (D_v F(v(t); b) + μ I_h) Φ(t, s) = 0`,
the backward adjoint system `∂_s Φ(t, s) - Φ(t, s) (D_v F(v(s); b) + μ I_h) = 0`, and
`Φ(s, s) = I` for `0 ≤ s ≤ t`. -/
structure IsStateTransitionOp {Θ : Type*} (D_vF : E → Θ → E →L[ℝ] E) (I_h : E →L[ℝ] E)
    (μ : ℝ) (v : ℝ → E) (b : Θ) (Φ : ℝ → ℝ → E →L[ℝ] E) : Prop where
  /-- Forward evolution `∂_t Φ(t, s) = -(D_v F(v(t); b) + μ I_h) ∘ Φ(t, s)`. -/
  forward_deriv : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    HasDerivAt (fun τ ↦ Φ τ s) (-((D_vF (v t) b + μ • I_h).comp (Φ t s))) t
  /-- Backward evolution `∂_s Φ(t, s) = Φ(t, s) ∘ (D_v F(v(s); b) + μ I_h)`. -/
  backward_deriv : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    HasDerivAt (fun σ ↦ Φ t σ) ((Φ t s).comp (D_vF (v s) b + μ • I_h)) s
  /-- Identity normalization `Φ(s, s) = I`. -/
  diag_eq_id : ∀ s : ℝ, 0 ≤ s → Φ s s = ContinuousLinearMap.id ℝ E

/-- **Uniform exponential decay of the state transition operator**: under Jacobian dissipation
and `μ ≥ μ₀`, for all `0 ≤ s ≤ t`,
`‖Φ(t, s)‖ ≤ √(lamMax / lamMin) * exp(-(α / (2 lamMax)) * (t - s))`, with `μ`-independent
constants `C_φ = √(lamMax / lamMin)` and `γ_φ = α / (2 lamMax)`. -/
theorem opNorm_transitionOp_le {Θ : Type*}
    {D_vF : E → Θ → E →L[ℝ] E} {I_h P : E →L[ℝ] E}
    {B_v : Set E} {B : Set Θ} {μ₀ α lamMin lamMax : ℝ}
    {v : ℝ → E} {b : Θ} {μ : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hb : b ∈ B) (hμ : μ₀ ≤ μ)
    (hv_mem : ∀ τ : ℝ, 0 ≤ τ → v τ ∈ B_v)
    (hdiss : HasJacobianDissipation D_vF I_h B_v B μ₀ α P lamMin lamMax)
    (hΦ : IsStateTransitionOp D_vF I_h μ v b Φ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖Φ t s‖ ≤ Real.sqrt (lamMax / lamMin) * Real.exp (-(α / (2 * lamMax)) * (t - s)) := by
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hdiss.lamMin_pos hdiss.lamMin_le_lamMax
  have hCφ_nn : 0 ≤ Real.sqrt (lamMax / lamMin) := Real.sqrt_nonneg _
  have hexp_nn : 0 ≤ Real.exp (-(α / (2 * lamMax)) * (t - s)) := (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound (Φ t s) (mul_nonneg hCφ_nn hexp_nn) fun x₀ ↦ ?_
  set x : ℝ → E := fun τ ↦ Φ τ s x₀
  set x' : ℝ → E := fun τ ↦ -((D_vF (v τ) b + μ • I_h) (x τ))
  have hx_deriv : ∀ τ : ℝ, s ≤ τ → HasDerivAt x (x' τ) τ := by
    intro τ hτ
    have hop := hΦ.forward_deriv s τ hs hτ
    have hcomp := (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt τ hop
    simpa only [x, x', Function.comp_def, ContinuousLinearMap.apply_apply,
      FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply] using hcomp
  have hx_cont : ContinuousOn x (Ici s) :=
    fun τ hτ ↦ (hx_deriv τ hτ).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun τ ↦ ⟪P (x τ), x τ⟫
  set g' : ℝ → ℝ := fun τ ↦ 2 * ⟪P (x' τ), x τ⟫
  have hg_deriv : ∀ τ : ℝ, s ≤ τ → HasDerivAt g (g' τ) τ := fun τ hτ ↦
    hasDerivAt_inner_selfAdjoint_apply_self hdiss.selfAdjoint_P (hx_deriv τ hτ)
  have hg_cont : ContinuousOn g (Ici s) :=
    continuous_inner.comp_continuousOn ((P.continuous.comp_continuousOn hx_cont).prodMk hx_cont)
  set r : ℝ := α / lamMax
  have hr_pos : 0 < r := div_pos hdiss.alpha_pos hlamMax_pos
  have hg_ineq : ∀ τ : ℝ, s ≤ τ → g' τ ≤ -r * g τ + 0 := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := hs.trans hτ
    have hd := hdiss.dissipative μ hμ (v τ) (hv_mem τ hτ_nn) b hb (x τ)
    have hup : g τ ≤ lamMax * ‖x τ‖ ^ 2 := hdiss.upper_bound_P (x τ)
    have hrg : r * g τ ≤ α * ‖x τ‖ ^ 2 := by
      calc
        r * g τ ≤ r * (lamMax * ‖x τ‖ ^ 2) := by gcongr
        _ = α * ‖x τ‖ ^ 2 := by
            dsimp [r]
            have hne : lamMax ≠ 0 := hlamMax_pos.ne'
            field_simp
    have hg'_eq : g' τ = -2 * ⟪P ((D_vF (v τ) b + μ • I_h) (x τ)), x τ⟫ := by
      dsimp [g', x']
      rw [map_neg, inner_neg_left]
      ring
    linarith
  have hgron := gronwall_decay_of_deriv_le hr_pos hg_cont hg_deriv hg_ineq hst
  simp only [zero_div, zero_mul, add_zero] at hgron
  have hxs : x s = x₀ := by simp [x, hΦ.diag_eq_id s hs]
  have hgs : g s ≤ lamMax * ‖x₀‖ ^ 2 := by
    simpa [g, hxs] using hdiss.upper_bound_P x₀
  have hgt : lamMin * ‖x t‖ ^ 2 ≤ g t := hdiss.lower_bound_P (x t)
  have hexp_r_nn : 0 ≤ Real.exp (-r * (t - s)) := (Real.exp_pos _).le
  have hnorm_sq : ‖Φ t s x₀‖ ^ 2 ≤
      (lamMax / lamMin) * Real.exp (-r * (t - s)) * ‖x₀‖ ^ 2 := by
    have h1 : lamMin * ‖x t‖ ^ 2 ≤ lamMax * ‖x₀‖ ^ 2 * Real.exp (-r * (t - s)) :=
      hgt.trans (hgron.trans (mul_le_mul_of_nonneg_right hgs hexp_r_nn))
    have h2 : ‖x t‖ ^ 2 ≤ (lamMax * ‖x₀‖ ^ 2 * Real.exp (-r * (t - s))) / lamMin :=
      (le_div_iff₀ hdiss.lamMin_pos).2 (by linarith)
    convert h2 using 1
    ring
  have hsqrt_exp : Real.sqrt (Real.exp (-r * (t - s))) =
      Real.exp (-(α / (2 * lamMax)) * (t - s)) := by
    rw [← Real.exp_half]
    congr 1
    dsimp [r]
    ring
  calc
    ‖Φ t s x₀‖ = Real.sqrt (‖Φ t s x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((lamMax / lamMin) * Real.exp (-r * (t - s)) * ‖x₀‖ ^ 2) :=
        Real.sqrt_le_sqrt hnorm_sq
    _ = Real.sqrt (lamMax / lamMin) * Real.sqrt (Real.exp (-r * (t - s))) *
          Real.sqrt (‖x₀‖ ^ 2) := by
        rw [Real.sqrt_mul (by positivity [hdiss.lamMin_pos.le]),
          Real.sqrt_mul (div_nonneg hlamMax_pos.le hdiss.lamMin_pos.le)]
    _ = Real.sqrt (lamMax / lamMin) * Real.exp (-(α / (2 * lamMax)) * (t - s)) * ‖x₀‖ := by
        rw [hsqrt_exp, Real.sqrt_sq (norm_nonneg x₀)]

end TransitionOperator

end Papers.arxiv_2610_02686
