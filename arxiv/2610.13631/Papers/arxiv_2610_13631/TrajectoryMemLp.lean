module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2610_13631.TrajectoryMoments

/-!
# Trajectory `MemLp 2` and Objective Integrability under Gaussian Noise

Proves inductive square-integrability (`MemLp 2`) of all DP-Fed DRO iterates (with matrix
coordinates represented via `(matrixFrobeniusEquiv K P).symm`) along the canonical `T`-round
Gaussian trajectory (`memLp_two_dpFedDROTrace`).

## Main declarations

- `Papers.arxiv_2610_13631.memLp_two_dpFedDROTrace`.

## Source correspondence

- `main.tex`, Theorem 3 (lines 600–624) and Appendix A.7 (lines 3013–3200).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_13631

section TrajectoryMemLp

private lemma norm_dpClientUpdateM_le {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    let cM := |ρ + η_g⁻¹|⁻¹
    let L_loss := ∑ n : Fin N_g, Real.sqrt 2 * ‖WithLp.toLp 2 (e (samples n).1)‖
    let Cφ := dualNormEquivConst e
    ‖dpClientUpdateM e κ γ ρ η_g samples M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev‖ ≤
      cM * ((N_g : ℝ)⁻¹ * L_loss +
        Cφ * (|tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev|) +
        |ρ| * (‖M_prev‖ + ‖mu_prev‖) + |η_g⁻¹| * ‖M_tilde_prev‖) := by
  intro cM L_loss Cφ
  have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  rw [dpClientUpdateM_def, norm_smul, Real.norm_eq_abs]
  have hgM : ‖subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev‖ ≤
      (N_g : ℝ)⁻¹ * L_loss +
        Cφ * (|tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev|) := by
    have hdef : subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev =
        (N_g : ℝ)⁻¹ • (∑ n : Fin N_g,
          subgradRobustLossM e κ M_tilde_prev (samples n).1 (samples n).2 lam_tilde_prev) +
        subgradBertsekasM e γ tau_prev M_tilde_prev lam_tilde_prev := rfl
    rw [hdef]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_g))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N_g))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
        norm_subgradRobustLossM_le e κ M_tilde_prev (samples n).1 (samples n).2 lam_tilde_prev)
    · have hdefB : subgradBertsekasM e γ tau_prev M_tilde_prev lam_tilde_prev =
          max 0 (tau_prev + γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)) •
            subgradDualNormPenalty e M_tilde_prev := rfl
      rw [hdefB, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      have hmax : max 0 (tau_prev + γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)) ≤
          |tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by
        refine max_le (by positivity) ?_
        have h1 : tau_prev ≤ |tau_prev| := le_abs_self _
        have h2 : γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev) ≤
            |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by
          calc
            γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)
                ≤ |γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)| := le_abs_self _
            _ = |γ| * |dualNormPenalty e M_tilde_prev - lam_tilde_prev| := abs_mul _ _
            _ ≤ |γ| * (|dualNormPenalty e M_tilde_prev| + |lam_tilde_prev|) :=
                  mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
            _ ≤ |γ| * (Cφ * ‖M_tilde_prev‖ + |lam_tilde_prev|) := by
                  rw [abs_of_nonneg (dualNormPenalty_nonneg e M_tilde_prev)]
                  gcongr
                  exact dualNormPenalty_le e M_tilde_prev
            _ = |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by ring
        linarith
      rw [mul_comm Cφ]
      exact mul_le_mul hmax (norm_subgradDualNormPenalty_le e M_tilde_prev) (norm_nonneg _)
        (by positivity)
  have h1 : ‖-subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
      ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev‖ ≤
      ‖subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev‖ +
        |ρ| * (‖M_prev‖ + ‖mu_prev‖) + |η_g⁻¹| * ‖M_tilde_prev‖ := by
    let gM := subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev
    have htri1 := norm_add_le (-gM + ρ • (M_prev - mu_prev)) (η_g⁻¹ • M_tilde_prev)
    have htri2 := norm_add_le (-gM) (ρ • (M_prev - mu_prev))
    have hneg : ‖-gM‖ = ‖gM‖ := norm_neg _
    have hsm1 : ‖ρ • (M_prev - mu_prev)‖ ≤ |ρ| * (‖M_prev‖ + ‖mu_prev‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le M_prev mu_prev) (abs_nonneg _)
    have hsm2 : ‖η_g⁻¹ • M_tilde_prev‖ = |η_g⁻¹| * ‖M_tilde_prev‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    linarith
  have hsum : ‖-subgradNonsmoothM e κ γ samples tau_prev M_tilde_prev lam_tilde_prev +
      ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev‖ ≤
      (N_g : ℝ)⁻¹ * L_loss +
        Cφ * (|tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev|) +
        |ρ| * (‖M_prev‖ + ‖mu_prev‖) + |η_g⁻¹| * ‖M_tilde_prev‖ := by
    linarith
  dsimp [cM]
  rw [abs_inv]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (abs_nonneg _))

private lemma abs_dpClientUpdateLam_le {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    let Cφ := dualNormEquivConst e
    |dpClientUpdateLam e r_g κ γ ν_g samples M_tilde_prev lam_tilde_prev tau_prev| ≤
      |lam_tilde_prev| + |ν_g| * (|r_g| + (N_g : ℝ)⁻¹ * ((N_g : ℝ) * |κ|) +
        |tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev|) := by
  intro Cφ
  have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  rw [dpClientUpdateLam_def]
  have hsub_abs : |lam_tilde_prev -
      ν_g * (r_g + subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev)| ≤
      |lam_tilde_prev| +
        |ν_g| * |r_g + subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev| := by
    rw [← abs_mul]
    exact abs_sub _ _
  have h1 : |(N_g : ℝ)⁻¹ * ∑ n : Fin N_g, subgradRobustLossLam e κ M_tilde_prev
      (samples n).1 (samples n).2 lam_tilde_prev| ≤ (N_g : ℝ)⁻¹ * ((N_g : ℝ) * |κ|) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_g))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N_g))
    calc
      |∑ n : Fin N_g, subgradRobustLossLam e κ M_tilde_prev
          (samples n).1 (samples n).2 lam_tilde_prev|
          ≤ ∑ n : Fin N_g, |subgradRobustLossLam e κ M_tilde_prev
              (samples n).1 (samples n).2 lam_tilde_prev| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin N_g, |κ| := Finset.sum_le_sum fun n _ ↦ by
            have hdefL : subgradRobustLossLam e κ M_tilde_prev
                (samples n).1 (samples n).2 lam_tilde_prev =
                if oneHotLabel (robustLossActivePair e κ M_tilde_prev
                  (samples n).1 (samples n).2 lam_tilde_prev).1 =
                  (samples n).2 then 0 else -κ := rfl
            rw [hdefL]
            split_ifs <;> simp
      _ = (N_g : ℝ) * |κ| := by simp
  have h2 : |subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev| ≤
      |tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by
    have hdefBL : subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev =
        -max 0 (tau_prev + γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)) := rfl
    rw [hdefBL, abs_neg, abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ?_
    have ha : tau_prev ≤ |tau_prev| := le_abs_self _
    have hb : γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev) ≤
        |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by
      calc
        γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)
            ≤ |γ * (dualNormPenalty e M_tilde_prev - lam_tilde_prev)| := le_abs_self _
        _ = |γ| * |dualNormPenalty e M_tilde_prev - lam_tilde_prev| := abs_mul _ _
        _ ≤ |γ| * (|dualNormPenalty e M_tilde_prev| + |lam_tilde_prev|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |γ| * (Cφ * ‖M_tilde_prev‖ + |lam_tilde_prev|) := by
              rw [abs_of_nonneg (dualNormPenalty_nonneg e M_tilde_prev)]
              gcongr
              exact dualNormPenalty_le e M_tilde_prev
        _ = |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev| := by ring
    linarith
  have htri : |r_g + subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev| ≤
      |r_g| + ((N_g : ℝ)⁻¹ * ((N_g : ℝ) * |κ|) +
        (|tau_prev| + |γ| * (Cφ * ‖M_tilde_prev‖) + |γ| * |lam_tilde_prev|)) := by
    have hdefNL : subgradNonsmoothLam e κ γ samples tau_prev M_tilde_prev lam_tilde_prev =
        (N_g : ℝ)⁻¹ * (∑ n : Fin N_g,
          subgradRobustLossLam e κ M_tilde_prev (samples n).1 (samples n).2 lam_tilde_prev) +
        subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev := rfl
    rw [hdefNL]
    have htri1 := abs_add_le r_g
      ((N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        subgradRobustLossLam e κ M_tilde_prev (samples n).1 (samples n).2 lam_tilde_prev +
      subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev)
    have htri2 := abs_add_le
      ((N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        subgradRobustLossLam e κ M_tilde_prev (samples n).1 (samples n).2 lam_tilde_prev)
      (subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev)
    linarith
  have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg ν_g)
  linarith

/-- Square-integrability (`MemLp 2`) of all iterates (with matrix coordinates represented via
`(matrixFrobeniusEquiv K P).symm`) along the canonical `T`-round Gaussian trajectory
`dpFedDROTrace` under `traceMeasure`. -/
theorem memLp_two_dpFedDROTrace {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0)
    (hσlam : κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) :
    ∀ k : ℕ, k ≤ T →
      MemLp
        (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).M)
        2 (traceMeasure G K P T σ_M σ_lam) ∧
      (∀ g : Fin G,
        MemLp
          (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g))
          2 (traceMeasure G K P T σ_M σ_lam) ∧
        MemLp
          (fun ω : ConvergenceTraceSpace G K P T ↦
            (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).lamTilde g)
          2 (traceMeasure G K P T σ_M σ_lam) ∧
        MemLp
          (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).mu g))
          2 (traceMeasure G K P T σ_M σ_lam) ∧
        MemLp
          (fun ω : ConvergenceTraceSpace G K P T ↦
            (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).tau g)
          2 (traceMeasure G K P T σ_M σ_lam)) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  intro k hk
  have hae := aestronglyMeasurable_dpFedDROTrace (T := T) e r κ γ ρ η ν α N samples hσM hσlam
  induction k with
  | zero =>
    simp only [dpFedDROTrace_zero]
    refine ⟨memLp_const _, fun g ↦ ⟨memLp_const _, memLp_const _, memLp_const _, memLp_const _⟩⟩
  | succ k ih =>
    obtain ⟨ih_M, ih_g⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hm_M, hm_g⟩ := hae (k + 1) hk
    let k_fin : Fin T := ⟨k, hk⟩
    let st := fun ω : ConvergenceTraceSpace G K P T ↦
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
    let st_next := fun ω : ConvergenceTraceSpace G K P T ↦
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)
    let S_prev : ConvergenceTraceSpace G K P T → ℝ := fun ω ↦
      ‖(st ω).M‖ + ∑ g : Fin G,
        (‖(st ω).MTilde g‖ + |(st ω).lamTilde g| + ‖(st ω).mu g‖ + |(st ω).tau g|)
    have hnorm_eq : ∀ (f : ConvergenceTraceSpace G K P T → Matrix (Fin K) (Fin P) ℝ),
        (fun ω ↦ ‖(matrixFrobeniusEquiv K P).symm (f ω)‖) = fun ω ↦ ‖f ω‖ := fun f ↦ by
      ext ω
      exact (matrixFrobeniusEquiv K P).symm.norm_map (f ω)
    have hS_prev_memLp : MemLp S_prev 2 P_tr := by
      have hM_norm : MemLp (fun ω ↦ ‖(st ω).M‖) 2 P_tr := by
        rw [← hnorm_eq (fun ω ↦ (st ω).M)]
        exact ih_M.norm
      refine hM_norm.add ?_
      exact Finset.induction_on Finset.univ (by simp)
        fun g s hg ihs ↦ by
          simp_rw [Finset.sum_insert hg]
          have hMt_norm : MemLp (fun ω ↦ ‖(st ω).MTilde g‖) 2 P_tr := by
            rw [← hnorm_eq (fun ω ↦ (st ω).MTilde g)]
            exact (ih_g g).1.norm
          have hmu_norm : MemLp (fun ω ↦ ‖(st ω).mu g‖) 2 P_tr := by
            rw [← hnorm_eq (fun ω ↦ (st ω).mu g)]
            exact (ih_g g).2.2.1.norm
          exact (((hMt_norm.add (ih_g g).2.1.norm).add hmu_norm).add
            (ih_g g).2.2.2.norm).add ihs
    have hM_le : ∀ ω, ‖(st ω).M‖ ≤ S_prev ω := fun ω ↦
      le_add_of_nonneg_right (Finset.sum_nonneg fun g _ ↦ by positivity)
    have h_client_le : ∀ g ω,
        ‖(st ω).MTilde g‖ + |(st ω).lamTilde g| + ‖(st ω).mu g‖ + |(st ω).tau g| ≤ S_prev ω :=
      fun g ω ↦
        (Finset.single_le_sum
          (f := fun g' : Fin G ↦
            ‖(st ω).MTilde g'‖ + |(st ω).lamTilde g'| + ‖(st ω).mu g'‖ + |(st ω).tau g'|)
          (fun g' _ ↦ by positivity) (Finset.mem_univ g)).trans
          (le_add_of_nonneg_left (norm_nonneg (st ω).M))
    let Cφ := dualNormEquivConst e
    have hM_tilde_next : ∀ g : Fin G,
        MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g)) 2 P_tr :=
      fun g ↦ by
        let cM := |ρ + (η g)⁻¹|⁻¹
        let L_loss := ∑ n : Fin (N g), Real.sqrt 2 * ‖WithLp.toLp 2 (e (samples g n).1)‖
        let K_M : ℝ := cM * (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |ρ| + |ρ| + |(η g)⁻¹|)
        let B_M : ℝ := cM * ((N g : ℝ)⁻¹ * L_loss)
        have hbd : ∀ ω, ‖(matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g)‖ ≤
            B_M + (K_M * S_prev ω + ‖(matrixFrobeniusEquiv K P).symm (traceXi ω k g)‖) :=
          fun ω ↦ by
            have hstep : (st_next ω).MTilde g = dpClientUpdateM e κ γ ρ (η g) (samples g)
                (st ω).M ((st ω).MTilde g) ((st ω).lamTilde g) ((st ω).mu g) ((st ω).tau g) +
                traceXi ω k g :=
              dpFedDROStep_M_tilde e r κ γ ρ η ν α N samples
                (st ω) (traceXi ω k) (traceZeta ω k) g
            rw [(matrixFrobeniusEquiv K P).symm.norm_map, (matrixFrobeniusEquiv K P).symm.norm_map,
              hstep]
            have htri := norm_add_le
              (dpClientUpdateM e κ γ ρ (η g) (samples g) (st ω).M ((st ω).MTilde g)
                ((st ω).lamTilde g) ((st ω).mu g) ((st ω).tau g))
              (traceXi ω k g)
            have hupd := norm_dpClientUpdateM_le e κ γ ρ (η g) (samples g)
              (st ω).M ((st ω).MTilde g) ((st ω).lamTilde g) ((st ω).mu g) ((st ω).tau g)
            have hS1 := hM_le ω
            have hSg := h_client_le g ω
            have hMt : ‖(st ω).MTilde g‖ ≤ S_prev ω := by
              linarith [abs_nonneg ((st ω).lamTilde g), norm_nonneg ((st ω).mu g),
                abs_nonneg ((st ω).tau g)]
            have hlt : |(st ω).lamTilde g| ≤ S_prev ω := by
              linarith [norm_nonneg ((st ω).MTilde g), norm_nonneg ((st ω).mu g),
                abs_nonneg ((st ω).tau g)]
            have hmu : ‖(st ω).mu g‖ ≤ S_prev ω := by
              linarith [norm_nonneg ((st ω).MTilde g), abs_nonneg ((st ω).lamTilde g),
                abs_nonneg ((st ω).tau g)]
            have htau : |(st ω).tau g| ≤ S_prev ω := by
              linarith [norm_nonneg ((st ω).MTilde g), abs_nonneg ((st ω).lamTilde g),
                norm_nonneg ((st ω).mu g)]
            have hinner : Cφ * (|(st ω).tau g| + |γ| * (Cφ * ‖(st ω).MTilde g‖) +
                |γ| * |(st ω).lamTilde g|) + |ρ| * (‖(st ω).M‖ + ‖(st ω).mu g‖) +
                |(η g)⁻¹| * ‖(st ω).MTilde g‖ ≤
                (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |ρ| + |ρ| + |(η g)⁻¹|) * S_prev ω := by
              have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
              have h1 : Cφ * |(st ω).tau g| ≤ Cφ * S_prev ω :=
                mul_le_mul_of_nonneg_left htau hCφ
              have h2 : |γ| * Cφ ^ 2 * ‖(st ω).MTilde g‖ ≤ |γ| * Cφ ^ 2 * S_prev ω :=
                mul_le_mul_of_nonneg_left hMt (by positivity)
              have h3 : |γ| * Cφ * |(st ω).lamTilde g| ≤ |γ| * Cφ * S_prev ω :=
                mul_le_mul_of_nonneg_left hlt (by positivity)
              have h4 : |ρ| * ‖(st ω).M‖ ≤ |ρ| * S_prev ω :=
                mul_le_mul_of_nonneg_left hS1 (abs_nonneg _)
              have h5 : |ρ| * ‖(st ω).mu g‖ ≤ |ρ| * S_prev ω :=
                mul_le_mul_of_nonneg_left hmu (abs_nonneg _)
              have h6 : |(η g)⁻¹| * ‖(st ω).MTilde g‖ ≤ |(η g)⁻¹| * S_prev ω :=
                mul_le_mul_of_nonneg_left hMt (abs_nonneg _)
              calc
                Cφ * (|(st ω).tau g| + |γ| * (Cφ * ‖(st ω).MTilde g‖) +
                    |γ| * |(st ω).lamTilde g|) + |ρ| * (‖(st ω).M‖ + ‖(st ω).mu g‖) +
                    |(η g)⁻¹| * ‖(st ω).MTilde g‖
                    = Cφ * |(st ω).tau g| + |γ| * Cφ ^ 2 * ‖(st ω).MTilde g‖ +
                      |γ| * Cφ * |(st ω).lamTilde g| + |ρ| * ‖(st ω).M‖ +
                      |ρ| * ‖(st ω).mu g‖ + |(η g)⁻¹| * ‖(st ω).MTilde g‖ := by ring
                _ ≤ Cφ * S_prev ω + |γ| * Cφ ^ 2 * S_prev ω + |γ| * Cφ * S_prev ω +
                      |ρ| * S_prev ω + |ρ| * S_prev ω + |(η g)⁻¹| * S_prev ω := by linarith
                _ = (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |ρ| + |ρ| + |(η g)⁻¹|) * S_prev ω := by ring
            have hmul := mul_le_mul_of_nonneg_left
              (add_le_add_left hinner ((N g : ℝ)⁻¹ * L_loss)) (by positivity : 0 ≤ cM)
            dsimp [B_M, K_M]
            linarith
        exact ((memLp_const B_M).add ((hS_prev_memLp.const_mul K_M).add
          (memLp_two_traceXi_euclid σ_M σ_lam k_fin g).norm)).mono'
          (hm_g g).1 (ae_of_all P_tr hbd)
    have hlam_tilde_next : ∀ g : Fin G, MemLp (fun ω ↦ (st_next ω).lamTilde g) 2 P_tr :=
      fun g ↦ by
        let K_lam : ℝ := 1 + |ν g| * (1 + |γ| * Cφ + |γ|)
        let B_lam : ℝ := |ν g| * (|r g| + (N g : ℝ)⁻¹ * ((N g : ℝ) * |κ|))
        have hbd : ∀ ω,
            ‖(st_next ω).lamTilde g‖ ≤ B_lam + (K_lam * S_prev ω + ‖traceZeta ω k g‖) :=
          fun ω ↦ by
            have hstep : (st_next ω).lamTilde g = dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
                ((st ω).MTilde g) ((st ω).lamTilde g) ((st ω).tau g) + traceZeta ω k g :=
              dpFedDROStep_lam_tilde e r κ γ ρ η ν α N samples
                (st ω) (traceXi ω k) (traceZeta ω k) g
            rw [hstep, Real.norm_eq_abs, Real.norm_eq_abs]
            have htri := abs_add_le
              (dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
                ((st ω).MTilde g) ((st ω).lamTilde g) ((st ω).tau g))
              (traceZeta ω k g)
            have hupd := abs_dpClientUpdateLam_le e (r g) κ γ (ν g) (samples g)
              ((st ω).MTilde g) ((st ω).lamTilde g) ((st ω).tau g)
            have hSg := h_client_le g ω
            have hMt : ‖(st ω).MTilde g‖ ≤ S_prev ω := by
              linarith [abs_nonneg ((st ω).lamTilde g), norm_nonneg ((st ω).mu g),
                abs_nonneg ((st ω).tau g)]
            have hlt : |(st ω).lamTilde g| ≤ S_prev ω := by
              linarith [norm_nonneg ((st ω).MTilde g), norm_nonneg ((st ω).mu g),
                abs_nonneg ((st ω).tau g)]
            have htau : |(st ω).tau g| ≤ S_prev ω := by
              linarith [norm_nonneg ((st ω).MTilde g), abs_nonneg ((st ω).lamTilde g),
                norm_nonneg ((st ω).mu g)]
            have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
            have ha : |γ| * Cφ * ‖(st ω).MTilde g‖ ≤ |γ| * Cφ * S_prev ω :=
              mul_le_mul_of_nonneg_left hMt (by positivity)
            have hb : |γ| * |(st ω).lamTilde g| ≤ |γ| * S_prev ω :=
              mul_le_mul_of_nonneg_left hlt (abs_nonneg _)
            have h1 : |(st ω).tau g| + |γ| * (Cφ * ‖(st ω).MTilde g‖) +
                |γ| * |(st ω).lamTilde g| ≤ (1 + |γ| * Cφ + |γ|) * S_prev ω := by
              calc
                |(st ω).tau g| + |γ| * (Cφ * ‖(st ω).MTilde g‖) + |γ| * |(st ω).lamTilde g|
                    = |(st ω).tau g| + |γ| * Cφ * ‖(st ω).MTilde g‖ +
                      |γ| * |(st ω).lamTilde g| := by ring
                _ ≤ S_prev ω + |γ| * Cφ * S_prev ω + |γ| * S_prev ω := by linarith
                _ = (1 + |γ| * Cφ + |γ|) * S_prev ω := by ring
            have h2 : |ν g| * (|(st ω).tau g| + |γ| * (Cφ * ‖(st ω).MTilde g‖) +
                |γ| * |(st ω).lamTilde g|) ≤ |ν g| * ((1 + |γ| * Cφ + |γ|) * S_prev ω) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            dsimp [B_lam, K_lam]
            linarith
        exact ((memLp_const B_lam).add ((hS_prev_memLp.const_mul K_lam).add
          (memLp_two_traceZeta σ_M σ_lam k_fin g).norm)).mono' (hm_g g).2.1 (ae_of_all P_tr hbd)
    have hM_next : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st_next ω).M)) 2 P_tr := by
      have heq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st_next ω).M)) =
          fun ω ↦ ∑ g : Fin G, α g • ((matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g) +
            (matrixFrobeniusEquiv K P).symm ((st ω).mu g)) := by
        ext ω p
        simp [st_next, st, dpFedDROTrace_succ, dpFedDROStep_M]
      rw [heq]
      exact Finset.induction_on Finset.univ (by simp)
        fun g s hg ihs ↦ by
          simp_rw [Finset.sum_insert hg]
          exact (((hM_tilde_next g).add (ih_g g).2.2.1).const_smul (α g)).add ihs
    have hmu_next : ∀ g : Fin G,
        MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st_next ω).mu g)) 2 P_tr := fun g ↦ by
      have heq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st_next ω).mu g)) =
          fun ω ↦ (matrixFrobeniusEquiv K P).symm ((st ω).mu g) +
            (matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g) -
            (matrixFrobeniusEquiv K P).symm ((st_next ω).M) := by
        ext ω p
        simp [st_next, st, dpFedDROTrace_succ, dpFedDROStep_mu]
      rw [heq]
      exact ((ih_g g).2.2.1.add (hM_tilde_next g)).sub hM_next
    have htau_next : ∀ g : Fin G, MemLp (fun ω ↦ (st_next ω).tau g) 2 P_tr := fun g ↦ by
      have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
      have hbd : ∀ ω, ‖(st_next ω).tau g‖ ≤
          |(st ω).tau g| + |γ| * (Cφ * ‖(matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g)‖ +
            |(st_next ω).lamTilde g|) :=
        fun ω ↦ by
          have htau_eq : (st_next ω).tau g =
              max 0 ((st ω).tau g + γ * (dualNormPenalty e ((st_next ω).MTilde g) -
                (st_next ω).lamTilde g)) :=
            dpFedDROStep_tau e r κ γ ρ η ν α N samples (st ω) (traceXi ω k) (traceZeta ω k) g
          rw [(matrixFrobeniusEquiv K P).symm.norm_map, htau_eq, Real.norm_eq_abs,
            abs_of_nonneg (le_max_left _ _)]
          refine max_le (by positivity) ?_
          have h1 : (st ω).tau g ≤ |(st ω).tau g| := le_abs_self _
          have h2 : γ * (dualNormPenalty e ((st_next ω).MTilde g) - (st_next ω).lamTilde g) ≤
              |γ| * (Cφ * ‖(st_next ω).MTilde g‖ + |(st_next ω).lamTilde g|) := by
            calc
              γ * (dualNormPenalty e ((st_next ω).MTilde g) - (st_next ω).lamTilde g)
                  ≤ |γ * (dualNormPenalty e ((st_next ω).MTilde g) - (st_next ω).lamTilde g)| :=
                    le_abs_self _
              _ = |γ| * |dualNormPenalty e ((st_next ω).MTilde g) - (st_next ω).lamTilde g| :=
                    abs_mul _ _
              _ ≤ |γ| * (|dualNormPenalty e ((st_next ω).MTilde g)| +
                    |(st_next ω).lamTilde g|) :=
                    mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
              _ ≤ |γ| * (Cφ * ‖(st_next ω).MTilde g‖ + |(st_next ω).lamTilde g|) := by
                    rw [abs_of_nonneg (dualNormPenalty_nonneg e ((st_next ω).MTilde g))]
                    gcongr
                    exact dualNormPenalty_le e ((st_next ω).MTilde g)
          linarith
      exact ((ih_g g).2.2.2.norm.add (((hM_tilde_next g).norm.const_mul Cφ).add
        (hlam_tilde_next g).norm |>.const_mul |γ|)).mono' (hm_g g).2.2.2 (ae_of_all P_tr hbd)
    exact ⟨hM_next, fun g ↦ ⟨hM_tilde_next g, hlam_tilde_next g, hmu_next g, htau_next g⟩⟩

/-- Square-integrability (`MemLp 2`) of `subgradBertsekasM` (in Euclidean coordinates) and
`subgradBertsekasLam` along `dpFedDROTrace` under `traceMeasure`. -/
theorem memLp_two_subgradBertsekas_trace {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0)
    (hσlam : κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) (k : ℕ) (hk : k ≤ T) (g : Fin G) :
    let st := fun ω : ConvergenceTraceSpace G K P T ↦
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
    MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm
      (subgradBertsekasM e γ ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g))) 2
      (traceMeasure G K P T σ_M σ_lam) ∧
    MemLp (fun ω ↦ subgradBertsekasLam e γ
      ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g)) 2
      (traceMeasure G K P T σ_M σ_lam) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  let st := fun ω : ConvergenceTraceSpace G K P T ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
  let Cφ := dualNormEquivConst e
  have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  obtain ⟨hmeasM, hmeasLam⟩ :=
    aestronglyMeasurable_subgradBertsekas_trace e r κ γ ρ η ν α N samples hσM hσlam k hk g
  obtain ⟨_, hmem_g⟩ := (memLp_two_dpFedDROTrace e r κ γ ρ η ν α N samples hσM hσlam k hk)
  obtain ⟨hm_Mt, hm_lt, _, hm_tau⟩ := hmem_g g
  let env : ConvergenceTraceSpace G K P T → ℝ := fun ω ↦
    |(st ω).tau g| + |γ| * (Cφ * ‖(matrixFrobeniusEquiv K P).symm ((st ω).MTilde g)‖ +
      |(st ω).lamTilde g|)
  have henv_memLp : MemLp env 2 P_tr :=
    hm_tau.norm.add (((hm_Mt.norm.const_mul Cφ).add hm_lt.norm).const_mul |γ|)
  have hlam_bd : ∀ ω, ‖subgradBertsekasLam e γ ((st ω).tau g) ((st ω).MTilde g)
      ((st ω).lamTilde g)‖ ≤ env ω := fun ω ↦ by
    have hdef : subgradBertsekasLam e γ ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g) =
        -max 0 ((st ω).tau g + γ * (dualNormPenalty e ((st ω).MTilde g) -
          (st ω).lamTilde g)) := rfl
    rw [hdef, Real.norm_eq_abs, abs_neg, abs_of_nonneg (le_max_left _ _)]
    dsimp [env]
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    refine max_le (by positivity) ?_
    have h1 : (st ω).tau g ≤ |(st ω).tau g| := le_abs_self _
    have h2 : γ * (dualNormPenalty e ((st ω).MTilde g) - (st ω).lamTilde g) ≤
        |γ| * (Cφ * ‖(st ω).MTilde g‖ + |(st ω).lamTilde g|) := by
      calc
        γ * (dualNormPenalty e ((st ω).MTilde g) - (st ω).lamTilde g)
            ≤ |γ * (dualNormPenalty e ((st ω).MTilde g) - (st ω).lamTilde g)| := le_abs_self _
        _ = |γ| * |dualNormPenalty e ((st ω).MTilde g) - (st ω).lamTilde g| := abs_mul _ _
        _ ≤ |γ| * (|dualNormPenalty e ((st ω).MTilde g)| + |(st ω).lamTilde g|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |γ| * (Cφ * ‖(st ω).MTilde g‖ + |(st ω).lamTilde g|) := by
              rw [abs_of_nonneg (dualNormPenalty_nonneg e ((st ω).MTilde g))]
              gcongr
              exact dualNormPenalty_le e ((st ω).MTilde g)
    linarith
  have hM_bd : ∀ ω, ‖(matrixFrobeniusEquiv K P).symm
      (subgradBertsekasM e γ ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g))‖ ≤
      Cφ * env ω := fun ω ↦ by
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    have hdefM : subgradBertsekasM e γ ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g) =
        max 0 ((st ω).tau g + γ * (dualNormPenalty e ((st ω).MTilde g) -
          (st ω).lamTilde g)) • subgradDualNormPenalty e ((st ω).MTilde g) := rfl
    have hdefL : ‖subgradBertsekasLam e γ ((st ω).tau g) ((st ω).MTilde g)
        ((st ω).lamTilde g)‖ =
        max 0 ((st ω).tau g + γ * (dualNormPenalty e ((st ω).MTilde g) -
          (st ω).lamTilde g)) := by
      change |-max 0 _| = _
      rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
    rw [hdefM, norm_smul, Real.norm_of_nonneg (le_max_left _ _), ← hdefL, mul_comm Cφ]
    exact mul_le_mul (hlam_bd ω) (norm_subgradDualNormPenalty_le e ((st ω).MTilde g))
      (norm_nonneg _) (by dsimp [env]; positivity)
  exact ⟨(henv_memLp.const_mul Cφ).mono' hmeasM (ae_of_all P_tr hM_bd),
    henv_memLp.mono' hmeasLam (ae_of_all P_tr hlam_bd)⟩

end TrajectoryMemLp

end Papers.arxiv_2610_13631
